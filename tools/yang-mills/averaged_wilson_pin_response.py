#!/usr/bin/env python3
"""Signed classical determinant response to the actual two-star Wilson source.

There are three width-four soft steps on sides 24, 12, 6 and 3. Retention
is identity and the unit-angle pin is a current cotree link. The two active
layers use the exact classical stationary Schur solves. The sampled quantity
is the mixed square trace for the remaining older layer. Contact traces
use the full covariance. Reported standard errors describe the probes.
"""
import argparse
from itertools import product
import json

import numpy as np
from scipy import fft
from scipy.sparse import coo_matrix

from averaged_haar_importance import (
    Tangent,
    embed,
    free,
    bits,
    index,
    nonlin,
    qmul,
    star,
)
from averaged_wilson_logdet_response import History, add, scale, Stencil, E, CORNERS


ALPHA = 4
AXES = (0, 1, 2, 3)
PIN = ((1, 1, 0, 0), 0)


def fwd(v):
    return fft.fftn(v, axes=AXES, norm="ortho", workers=1)


def inv(v):
    return fft.ifftn(v, axes=AXES, norm="ortho", workers=1)


def mv(mat, vect):
    return np.einsum("...ij,...j->...i", mat, vect, optimize=True)


def adjoint(mat):
    return mat.conj().swapaxes(-2, -1)


def rooted_pullback(field):
    return np.stack(
        [
            field[tuple(slice(int(b), None, 2) for b in bits[e // 4]) + (e % 4,)]
            for e in free
        ],
        axis=-1,
    )


class Active:
    def __init__(self, tangent):
        self.data = [tangent.levels[k] for k in (1, 2, 3)]
        self.sides = tuple(level["L"] for level in self.data)
        self.shapes = tuple((s,) * 4 + (49,) for s in self.sides[:2])
        self.sizes = tuple(np.prod(shape) for shape in self.shapes)
        self.free_slots = {e: i for i, e in enumerate(free)}
        self.size = sum(self.sizes)
        self.pin = self.root(0, *PIN)
        assert self.pin is not None

    def root(self, layer, point, mu):
        side = self.sides[layer]
        parent = tuple((p // 2) % side for p in point)
        cell = tuple(p % 2 for p in point)
        slot = self.free_slots.get(4 * index[cell] + mu)
        if slot is None:
            return None
        offset = self.sizes[0] if layer else 0
        return offset + np.ravel_multi_index((*parent, slot), self.shapes[layer])

    def join(self, a, b):
        return np.concatenate((a.ravel(), b.ravel()))

    def split(self, v):
        l = self.sizes[0]
        return v[:l].reshape(self.shapes[0]), v[l:].reshape(self.shapes[1])

    def source_rows(self, x):
        def star_rows(site):
            for mu, unit in enumerate(E):
                for sign in (-1, 1):
                    far = add(site, scale(sign, unit))
                    base = site if sign == 1 else far
                    current = self.root(0, base, mu)
                    rows = []
                    for cell in CORNERS:
                        first = add(scale(2, base), cell)
                        second = add(first, unit)
                        row = [
                            (current, -sign),
                            (self.root(1, first, mu), sign),
                            (self.root(1, second, mu), sign),
                        ]
                        rows.append([(slot, w) for slot, w in row if slot is not None])
                    yield rows, far

        values, rows, cols = [], [], []
        next_row = 0
        for path_rows, y in star_rows(x):
            for second_rows, _ in star_rows(y):
                for first, second in product(path_rows, second_rows):
                    rows.extend([next_row] * (len(first) + len(second)))
                    for slot, weight in first + second:
                        cols.append(slot)
                        values.append(weight)
                    next_row += 1
        assert next_row == 16384
        return coo_matrix((values, (rows, cols)), shape=(next_row, self.size)).tocsr()

    def inverse(self, load):
        """Adjoint substitution through two successive stationary extensions."""
        u, x = self.split(load)
        v, w, _ = self.data
        fx = fwd(x)
        extension_pullback = inv(mv(adjoint(w["R"]), fx))
        fu = fwd(u + rooted_pullback(extension_pullback))
        cu = mv(v["W"], mv(adjoint(v["W"]), fu))
        active_u = inv(cu)
        cx = mv(w["W"], mv(adjoint(w["W"]), fx))
        stationary_x = mv(w["R"], fwd(embed(active_u, v["L"])))
        active_x = inv(cx + stationary_x)
        assert max(abs(active_u.imag).max(), abs(active_x.imag).max()) < 1e-10
        return self.join(active_u.real, active_x.real)

    def precision(self, vectors):
        """Independent action of the quadratic cost via its two mismatch rows."""
        u, x = self.split(vectors)
        first, second, older = self.data
        fu, fx = fwd(u), fwd(x)
        pu, px = embed(u, first["L"]), embed(x, second["L"])
        deficit = mv(second["Q"], fx) - fwd(pu)
        first_contact = ALPHA * mv(adjoint(first["Q"]), mv(first["Q"], fu))
        first_force = inv(first_contact) - ALPHA * rooted_pullback(inv(deficit))
        old_prior = rooted_pullback(inv(mv(older["K"], fwd(px))))
        second_force = ALPHA * inv(mv(adjoint(second["Q"]), deficit)) + old_prior
        assert max(abs(first_force.imag).max(), abs(second_force.imag).max()) < 1e-10
        return self.join(first_force.real, second_force.real)

    def fields(self, vectors):
        return tuple(
            embed(roots, data["L"])
            for roots, data in zip(self.split(vectors), self.data)
        )

    def solve(self, source_site):
        unit = np.zeros(self.size)
        unit[self.pin] = 1
        root = self.inverse(unit)
        u = root / root[self.pin]
        rows = self.source_rows(source_site)
        raw = rows @ u
        source = rows.T @ (raw - raw.mean()) / 2048
        v = self.inverse(source)
        d = v - v[self.pin] * u
        unsourced_res = self.precision(u) - unit / root[self.pin]
        forcing = self.precision(d) - source
        forcing[self.pin] = 0
        assert abs(d[self.pin]) <= 1e-14
        assert max(np.linalg.norm(unsourced_res), np.linalg.norm(forcing)) < 2e-10
        record = dict(
            source_site=source_site,
            physical_pin=PIN,
            words=rows.shape[0],
            active_coordinates=int(self.size),
            classical_pin_hessian=1 / root[self.pin],
            source_hessian=u @ source,
            unsourced_residual=np.linalg.norm(unsourced_res),
            tilt_tangent_residual=np.linalg.norm(forcing),
            tilt_tangent_energy=d @ self.precision(d),
            source_maximum_word_angle=abs(raw).max(),
        )
        return u, d, record


def curl_energy(field):
    return sum(
        np.sum(
            (
                field[..., mu]
                + np.roll(field[..., nu], -1, axis=mu)
                - np.roll(field[..., mu], -1, axis=nu)
                - field[..., nu]
            )
            ** 2
        )
        for mu, nu in ((a, b) for a in range(4) for b in range(a + 1, 4))
    )


def transverse(field):
    """Remove an exact periodic gradient, retaining all constant holonomies."""
    side = field.shape[0]
    symbol = np.exp(2j * np.pi * np.indices((side,) * 4) / side) - 1
    symbol = np.moveaxis(symbol, 0, -1)
    mag = (symbol.real**2 + symbol.imag**2).sum(axis=-1)
    mag[(0,) * 4] = 1.0
    hf = fwd(field)
    scalar = np.einsum("...i,...i->...", symbol.conj(), hf) / mag
    tf = hf - symbol * scalar[..., None]
    assert abs(np.einsum("...i,...i->...", symbol.conj(), tf)).max() < 1e-12
    tf_real = inv(tf)
    assert abs(tf_real.imag).max() < 1e-12
    return tf_real.real


def su2(field, eps):
    theta = eps * field
    return np.stack(
        (np.cos(theta), np.sin(theta), np.zeros_like(theta), np.zeros_like(theta)),
        axis=-1,
    )


def direct_source_hessian(fields, source_site):
    """Direct quaternion definition of the two-star source, independent of its sparse rows."""
    u, x = fields
    side = u.shape[0]

    def angle_deficit(eps):
        coarse, fine = su2(u, eps), su2(x, eps)
        mean = nonlin.quaternion_paths(fine, 4)
        one = np.array([1.0, 0.0, 0.0, 0.0])

        def incident(y):
            for mu, unit in enumerate(E):
                for sign in (-1, 1):
                    far = tuple(k % side for k in add(y, scale(sign, unit)))
                    base = y if sign == 1 else far
                    yield base, mu, sign, far

        def outer(base, mu, sign, mark):
            m, link = mean[(*base, mu)], coarse[(*base, mu)]
            mo, end = (m, star(link)) if sign == 1 else (star(m), link)
            return qmul(qmul(mo, mark), end)

        def center(y):
            return sum(outer(base, mu, sign, one) for base, mu, sign, _ in incident(y))

        q = sum(
            outer(base, mu, sign, center(far) / 8.0)
            for base, mu, sign, far in incident(source_site)
        )
        return 8.0 - np.linalg.norm(q)

    first = 2 * angle_deficit(0.01) / 0.01**2
    second = 2 * angle_deficit(0.005) / 0.005**2
    return (4 * second - first) / 3


class OlderJet:
    """The signed mixed trace for two Cartan old-retention tangents."""

    def __init__(self, level, left, right):
        self.side = level["L"]
        self.grid = (self.side,) * 4
        self.ncell = self.side**4
        self.points = np.indices(self.grid, dtype=np.int32).reshape(4, -1)
        self.maps = {}
        self.history = History(1)
        self.amplitude = []
        for field in (left, right):
            lifted = inv(mv(level["R"], fwd(field)))
            assert abs(lifted.imag).max() < 1e-10
            self.amplitude.append(
                np.column_stack((field.reshape(-1, 4), lifted.real.reshape(-1, 49)))
            )
        self.amplitude = np.stack(self.amplitude, axis=-1)
        self.n = self.ncell * 49
        self.channels = {}
        self.contacts = []
        self.green, self.inverse_upper, self.inverse_residual = self.build_inverse(
            level
        )

    def translate(self, delta):
        if delta not in self.maps:
            idx = np.ravel_multi_index(
                self.points + np.array(delta)[:, None], self.grid, mode="wrap"
            )
            self.maps[delta] = idx
        return self.maps[delta]

    def build_inverse(self, level):
        chol_inverse = level["W"]
        g = np.empty_like(chol_inverse)
        bound = 0.0
        for k in range(self.side):
            r = chol_inverse[k]
            part = r @ adjoint(r)
            g[k] = part
            bound = max(bound, abs(part).sum(axis=-1).max())
        half = slice(0, self.side // 2 + 1)
        self.half_sqrt = np.ascontiguousarray(chol_inverse[:, :, :, half])
        self.half_inverse = np.ascontiguousarray(g[:, :, :, half])
        pos = np.zeros(4)
        flat = Stencil(len(self.history.indices), self.history.flat_entries())
        [h] = flat.at(pos, pos, 0)
        residual = np.linalg.norm(h[4:, 4:] @ g[(0,) * 4] - np.eye(49))
        assert residual < 1e-10
        gt = fft.ifftn(g, axes=AXES, workers=2, overwrite_x=True)
        assert abs(gt.imag).max() < 1e-10
        return gt.reshape(-1, 49, 49).real.copy(), float(bound), float(residual)

    def word(self, word):
        phase = np.zeros((self.ncell, 2))
        occurrences = []
        for a, delta, sign in word:
            if a < 0:
                continue
            angle = sign * self.amplitude[self.translate(delta), a]
            if sign < 0:
                phase = phase + angle
            if a >= 4:
                occurrences.append((a - 4, delta, sign, phase))
            if sign > 0:
                phase = phase + angle
        return phase, occurrences

    def coefficient(self, m, n, first):
        i, di = m[:2]
        j, dj = n[:2]
        shift = tuple(y - x for x, y in zip(di, dj))
        key = (i, j, shift)
        reverse = (j, i, tuple(-x for x in shift))
        if key == reverse:
            return
        if key < reverse:
            value = first[self.translate(tuple(-x for x in di))]
        else:
            key = reverse
            value = -first[self.translate(tuple(-x for x in dj))]
        if key in self.channels:
            self.channels[key] += value
        else:
            self.channels[key] = value

    @staticmethod
    def pair(x):
        return np.einsum("i,i->", x[:, 0], x[:, 1])

    def green_entry(self, m, n):
        i, di = m[:2]
        j, dj = n[:2]
        delta = tuple((a - b) % self.side for a, b in zip(di, dj))
        return self.green[np.ravel_multi_index(delta, self.grid), i, j]

    def word_contact(self, phase, terms, weight):
        neutral = self.pair(phase)
        for i, m in enumerate(terms):
            self.contacts.append(-3 * weight * self.green_entry(m, m) * neutral)
            for n in terms[i + 1 :]:
                w = weight * m[2] * n[2]
                charged = phase + 2 * (m[3] - n[3])
                self.coefficient(m, n, -w * charged)
                self.contacts.append(
                    -2 * w * self.green_entry(m, n) * (neutral + 2 * self.pair(charged))
                )

    def assemble(self):
        for word in self.history.plaquettes:
            self.word_contact(*self.word(word), 1.0)

        for paths, retained in self.history.kernels:
            words = [self.word(word) for word in paths]
            mean = np.mean([theta for theta, _ in words], axis=0)
            radial = sum(self.pair(theta - mean) for theta, _ in words) / len(words)
            word_weight = ALPHA / len(paths)
            derivatives = []
            for path, (theta, terms) in zip(paths, words):
                self.word_contact(*self.word((*path, retained)), word_weight)
                self.word_contact(theta - mean, terms, -word_weight)
                derivatives.extend(
                    (term, self.pair(theta - mean), 2 * term[3] - theta)
                    for term in terms
                )
            for i, (m, neutral_m, charge_m) in enumerate(derivatives):
                for j in range(i, len(derivatives)):
                    n, neutral_n, charge_n = derivatives[j]
                    w = word_weight * m[2] * n[2] / len(paths)
                    difference = charge_n - charge_m
                    if i != j:
                        self.coefficient(m, n, w * difference)
                    doubled = 1 if i == j else 2
                    self.contacts.append(
                        doubled
                        * w
                        * self.green_entry(m, n)
                        * (
                            3 * radial
                            - neutral_m
                            - neutral_n
                            - 2 * self.pair(difference)
                        )
                    )

    def derivative_matrix(self, which):
        rows, cols, values = [], [], []
        for (i, j, shift), array in self.channels.items():
            coefficient = array[:, which]
            cells = np.flatnonzero(coefficient)
            rows.append(49 * cells + i)
            cols.append(49 * self.translate(shift)[cells] + j)
            values.append(coefficient[cells])
        row, col, value = (np.concatenate(parts) for parts in (rows, cols, values))
        entries = (np.r_[value, -value], (np.r_[row, col], np.r_[col, row]))
        return coo_matrix(entries, shape=(self.n, self.n)).tocsr()

    def probes(self, count, seed):
        # Each Rademacher draw has covariance I. Cholesky and Fourier
        # transformation map it to a real vector h of covariance G.
        # The mixed square trace is twice E[(B_l h)^T G (B_r h)].
        self.assemble()
        contact = float(sum(self.contacts))
        left, right = (self.derivative_matrix(which) for which in (0, 1))
        rng = np.random.default_rng(seed)
        values = []
        shape = self.grid + (49,)

        def operator(matrix, vector):
            frequency = fft.rfftn(vector.reshape(shape), axes=AXES, norm="ortho")
            moved = mv(matrix, frequency)
            return fft.irfftn(moved, s=self.grid, axes=AXES, norm="ortho").ravel()

        for _ in range(count):
            signs = 2 * rng.integers(2, size=self.n, dtype=np.int8) - 1
            h = operator(self.half_sqrt, signs.astype(float))
            transformed_right = operator(self.half_inverse, right @ h)
            values.append(2 * float((left @ h) @ transformed_right))
        mean = float(np.mean(values))
        sd = float(np.std(values, ddof=1) / np.sqrt(count))
        result = dict(
            inverse_upper=self.inverse_upper,
            inverse_residual=self.inverse_residual,
            seed=seed,
            probing_count=count,
            full_contact=contact,
            square_trace_mean=mean,
            square_trace_standard_error=sd,
            mixed_signed_hessian=contact - mean,
            old_ratio_pin2_source_a_derivative=-0.5 * (contact - mean),
            probes=values,
        )
        return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source", type=int, nargs=4, default=(1, 1, 0, 0))
    parser.add_argument("--probes", type=int, default=96)
    parser.add_argument("--seed", type=int, default=19237)
    args = parser.parse_args()
    if args.probes < 2 or any(not 0 <= x < 6 for x in args.source):
        parser.error(
            "Use at least two probes and source coordinates on the side-six current lattice."
        )
    source_site = tuple(args.source)

    tangent = Tangent(3, 3, np.zeros(4), ALPHA)
    active = Active(tangent)
    unsourced, shift, record = active.solve(source_site)
    initial_fields = active.fields(unsourced)
    shift_fields = active.fields(shift)
    direct = direct_source_hessian(initial_fields, source_site)
    assert abs(direct - record["source_hessian"]) < 1e-7
    record.update(
        direct_quaternion_source_hessian=direct,
        finest_side=24,
        coarsest_side=3,
        older_retained_side=12,
        older_retained_initial_curl_energy=curl_energy(initial_fields[1]),
        older_retained_tilt_curl_energy=curl_energy(shift_fields[1]),
    )
    left, right = (transverse(field) for field in (initial_fields[1], shift_fields[1]))
    for raw, physical in zip((initial_fields[1], shift_fields[1]), (left, right)):
        assert abs(curl_energy(raw) - curl_energy(physical)) < 1e-10
    jet = OlderJet(tangent.levels[3], left, right)
    record["older_signed"] = jet.probes(args.probes, args.seed)
    print(json.dumps(record, indent=2))


if __name__ == "__main__":
    main()
