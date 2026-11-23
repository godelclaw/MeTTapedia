#!/usr/bin/env python3
"""Signed classical log-determinant jet of the 4D averaged Wilson history.

The retained field is exp(I*epsilon*cos(2*pi*x[0]/L)) in one direction.
All finer fields minimize the classical cost with the retained field fixed.
In each rooted cell the exact connector links are identity. Paired charged
colours are represented as one complex Hermitian matrix. The Fourier
calculation follows the quadratic jet at the true moving minimum, using
the coupled stationarity equations for its first derivative. The complete
order-one free-energy coefficient also includes the radial normalizers
of the sixteen-path Haar kernels.

Run with SciPy and NumPy for the signed traces and Schur split. The
optional --certify mode uses python-flint to enclose the side-three
one-step answer. All calculations concern the classical limiting Hessian.
"""
import argparse
from collections import defaultdict
from itertools import combinations, islice, product
import json
import math
from pathlib import Path

import numpy as np
from scipy.linalg import cho_solve, cholesky, solve_triangular


DIM = 4
ALPHA = 4
E = tuple(tuple(int(j == mu) for j in range(DIM)) for mu in range(DIM))
CORNERS = tuple(product((0, 1), repeat=DIM))


def add(*points):
    return tuple(sum(values) for values in zip(*points))


def scale(a, point):
    return tuple(a * x for x in point)


def sites(side):
    return product(range(side), repeat=DIM)


def is_tree_edge(point, direction):
    return all(x % 2 == 0 for x in point[direction:])


class History:
    def __init__(self, depth):
        self.depth = depth
        self.indices = {}
        for level in range(depth + 1):
            for x in sites(2**level):
                for mu in range(DIM):
                    if level == 0 or not is_tree_edge(x, mu):
                        self.indices[level, x, mu] = len(self.indices)

        self.plaquettes = [
            (self.edge(depth, x, mu), self.edge(depth, add(x, E[mu]), nu),
             self.edge(depth, add(x, E[nu]), mu, -1), self.edge(depth, x, nu, -1))
            for x in sites(2**depth)
            for mu, nu in combinations(range(DIM), 2)
        ]
        self.kernels = []
        for level in range(1, depth + 1):
            for x in sites(2**(level - 1)):
                for mu in range(DIM):
                    paths = []
                    for corner in CORNERS:
                        y = add(scale(2, x), corner)
                        paths.append((self.edge(level, y, mu),
                                      self.edge(level, add(y, E[mu]), mu)))
                    retained = self.edge(level - 1, x, mu, -1)
                    self.kernels.append((paths, retained))

    def edge(self, level, x, mu, sign=1):
        cell, offset = zip(*(divmod(a, 2**level) for a in x))
        return self.indices.get((level, offset, mu), -1), cell, sign

    def flat_entries(self):
        def outer(word, weight):
            for a, da, sa in word:
                for b, db, sb in word:
                    if a >= 0 and b >= 0:
                        stencil[a, b, da, db] += weight * sa * sb

        stencil = defaultdict(float)
        for word in self.plaquettes:
            outer(word, 1)
        for paths, retained in self.kernels:
            row = [
                (a, delta, sign / len(paths))
                for path in paths
                for a, delta, sign in path
            ]
            outer([*row, retained], ALPHA)
        return {key: [value] for key, value in stencil.items()}

    def path_variance_by_level(self, amplitude, phase_at, side):
        """Hessian of minus log path lengths along a real Fourier ray."""
        def path_variance(paths):
            phases = [
                sum(sign * amplitude[i] * phase_at(shift[0])
                    for i, shift, sign in path if i >= 0)
                for path in paths
            ]
            mean = sum(phases) / len(phases)
            deviations = [value - mean for value in phases]
            return sum((value * value.conjugate()).real for value in deviations) / len(phases)

        kernels = iter(self.kernels)
        by_level = []
        for level in range(self.depth):
            count = DIM * (2**level)**DIM
            variance = sum(path_variance(paths) for paths, _ in islice(kernels, count))
            by_level.append(variance * side**DIM / 2)
        assert next(kernels, None) is None
        return by_level

    def jet_entries(self, amplitude, phase_at):
        """Store K(0), the zero harmonics of K'', and the +q harmonic of K'."""
        def word_data(word):
            phase = 0
            occurrences = []
            for a, delta, sign in word:
                if a < 0:
                    continue
                angle = sign * amplitude[a] * phase_at(delta[0])
                # A negative link varies after its inverse.
                if sign < 0:
                    phase += angle
                if a >= DIM:
                    occurrences.append((a - DIM, delta, sign, phase))
                if sign > 0:
                    phase += angle
            return phase, occurrences

        def contact(occurrences, total, weight):
            for n, (a, da, sa, pa) in enumerate(occurrences):
                common = -weight * square_abs(total) / 2
                enter((a, a, da, da), weight, common, common, 0)
                for b, db, sb, pb in occurrences[n + 1:]:
                    charged = total + 2 * (pa - pb)
                    sign_weight = weight * sa * sb
                    n2 = -sign_weight * square_abs(total) / 2
                    c2 = -sign_weight * square_abs(charged) / 2
                    first = -0.5j * sign_weight * charged
                    enter((a, b, da, db), sign_weight, n2, c2, first)
                    enter((b, a, db, da), sign_weight, n2, c2, -first)

        def enter(key, flat, neutral, charged, first):
            entry = stencil[key]
            entry[0] += flat
            entry[1] += neutral
            entry[2] += charged
            entry[3] += first

        def square_abs(z):
            return z.real * z.real + z.imag * z.imag

        stencil = defaultdict(lambda: [0, 0, 0, 0])
        for word in self.plaquettes:
            theta, occurrences = word_data(word)
            contact(occurrences, theta, 1)
        for paths, retained in self.kernels:
            word_phases = [word_data(path) for path in paths]
            term_weight = ALPHA / len(paths)
            mean_theta = sum(theta for theta, _ in word_phases) / len(paths)
            variance_half = sum(square_abs(theta - mean_theta)
                                for theta, _ in word_phases) / (2 * len(paths))
            derivatives = []
            for path, (theta, occurrences) in zip(paths, word_phases):
                cross_theta, cross_occurrences = word_data((*path, retained))
                contact(cross_occurrences, cross_theta, term_weight)
                contact(occurrences, theta - mean_theta, -term_weight)
                derivatives.extend((a, da, sa, theta - mean_theta, 2 * pa - theta)
                                   for a, da, sa, pa in occurrences)
            # Hessian of the radial part of |M| = norm(mean(paths)).
            # The projected first derivatives are paired with weight 4/|M|.
            gram_weight = term_weight / len(paths)
            for a, da, sa, neutral_a, charge_a in derivatives:
                for b, db, sb, neutral_b, charge_b in derivatives:
                    w = gram_weight * sa * sb
                    difference = charge_b - charge_a
                    n2 = w * (variance_half - 0.5 * (square_abs(neutral_a) + square_abs(neutral_b)))
                    c2 = w * (variance_half - 0.5 * square_abs(difference))
                    enter((a, b, da, db), w, n2, c2, 0.5j * w * difference)
        return stencil


class Stencil:
    def __init__(self, dim, entries):
        row, col, dx, dy = zip(*entries)
        self.dimension = dim
        self.row, self.col = np.array(row), np.array(col)
        self.dx, self.dy = np.array(dx), np.array(dy)
        self.coefficient = np.array(list(entries.values()))

    def at(self, p_row, p_col, *coefficients):
        phase = np.exp(1j * ((self.dy * p_col).sum(axis=1) - (self.dx * p_row).sum(axis=1)))
        matrices = []
        for coefficient in coefficients:
            mat = np.zeros((self.dimension, self.dimension), dtype=complex)
            np.add.at(mat, (self.row, self.col), phase * self.coefficient[:, coefficient])
            matrices.append(mat)
        return matrices


def analyze(side, depth):
    if side < 3:
        raise ValueError("Need distinct Fourier modes +/-q")
    h = History(depth)
    flat = Stencil(len(h.indices), h.flat_entries())
    if flat.dimension - DIM != 49 * sum(16**j for j in range(depth)):
        raise ArithmeticError("Unexpected count of gauge-fixed link variables")
    frequency = 2 * np.pi / side
    q = np.array([frequency, 0, 0, 0])
    [flat_q] = flat.at(q, q, 0)
    pol = {"longitudinal_gauge": 0, "transverse_curvature": 1}
    stencils = {}
    records = {}
    for label, mu in pol.items():
        coefficients = np.eye(DIM)[:, mu]
        forcing = flat_q[DIM:, :DIM] @ coefficients
        k = flat_q[DIM:, DIM:]
        stationary = cho_solve((cholesky(k, lower=True), True), -forcing)
        amplitude = np.r_[coefficients, stationary]
        def phase_at(offset):
            return np.exp(1j * frequency * offset)

        entries = h.jet_entries(amplitude, phase_at)
        stencils[label] = Stencil(flat.dimension - DIM, entries)
        records[label] = {
            "stationarity_relative_residual": float(np.linalg.norm(k @ stationary + forcing)
                                                    / (1 + np.linalg.norm(forcing))),
            "stationary_root_counting_mass": float(np.vdot(stationary, stationary).real * side**DIM / 2),
            "coarse_classical_hessian": float(
                (flat_q[mu, mu] + np.vdot(forcing, stationary)).real * side**DIM / 2),
            "kernel_path_variance_by_level": h.path_variance_by_level(amplitude, phase_at, side),
            "neutral_contacts": [],
            "charged_contacts_one_complex_copy": [],
            "charged_bubbles_plus_harmonic_one_complex_copy": [],
        }

    def contracted_contact(inverse, second):
        return float(np.einsum("ij,ji", inverse, second).real)

    def contracted_square(output_lower, first, input_lower):
        normalized = solve_triangular(output_lower, first, lower=True, check_finite=False)
        normalized = solve_triangular(input_lower, normalized.conj().T, lower=True,
                                      check_finite=False).conj().T
        return float(np.vdot(normalized, normalized).real)

    errors = dict(flat_reconstruction=0.0, flat_hermitian=0.0, second_hermitian=0.0,
                  cholesky_relative_residual=0.0, minimum_cholesky_diagonal=math.inf)
    root_count = flat.dimension - DIM
    identity = np.eye(root_count)
    # The simultaneous Hessian at depth two consists of 49 nearest roots
    # and 16*49 older roots in each site of the retained lattice.
    n_active = 4 * len(CORNERS) - (len(CORNERS) - 1)
    active = slice(0, n_active)
    older = slice(n_active, root_count)
    split_traces = {label: defaultdict(list) for label in pol}
    for p_other in product(range(side), repeat=DIM - 1):
        momenta = [frequency * np.array((p0, *p_other)) for p0 in range(side)]
        lowers = []
        splits = []
        for p in momenta:
            [k] = flat.at(p, p, 0)
            k = k[DIM:, DIM:]
            errors["flat_hermitian"] = max(errors["flat_hermitian"], float(abs(k - k.conj().T).max()))
            lower = cholesky(k, lower=True)
            errors["minimum_cholesky_diagonal"] = min(errors["minimum_cholesky_diagonal"],
                                                       float(lower.diagonal().real.min()))
            if p_other == (0, 0, 0):
                errors["cholesky_relative_residual"] = max(
                    errors["cholesky_relative_residual"],
                    float(np.linalg.norm(lower @ lower.conj().T - k) / np.linalg.norm(k)))
            lowers.append(lower)
            inverse = cho_solve((lower, True), identity, check_finite=False)
            if depth == 2:
                old_lower = cholesky(k[older, older], lower=True)
                old_inverse = cho_solve((old_lower, True), identity[older, older], check_finite=False)
                # P maps an active vector to its stationary older extension.
                lift = np.vstack((identity[active, active], -old_inverse @ k[older, active]))
                schur_lower = cholesky(k[active, :] @ lift, lower=True)
                schur_inverse = cho_solve((schur_lower, True), identity[active, active], check_finite=False)
                splits.append((old_lower, old_inverse, lift, schur_lower, schur_inverse))
            for label, stencil in stencils.items():
                k0, neutral, charged = stencil.at(p, p, 0, 1, 2)
                errors["flat_reconstruction"] = max(
                    errors["flat_reconstruction"], float(abs(k0 - k).max()))
                errors["second_hermitian"] = max(errors["second_hermitian"],
                    float(abs(neutral - neutral.conj().T).max()),
                    float(abs(charged - charged.conj().T).max()))
                records[label]["neutral_contacts"].append(contracted_contact(inverse, neutral))
                records[label]["charged_contacts_one_complex_copy"].append(
                    contracted_contact(inverse, charged))
                if depth == 2:
                    contact = neutral + 2 * charged
                    split_traces[label]["older_contact"].append(
                        contracted_contact(old_inverse, contact[older, older]))
                    split_traces[label]["active_contact"].append(
                        contracted_contact(schur_inverse, lift.conj().T @ contact @ lift))

        for col, p_col in enumerate(momenta):
            row = (col + 1) % side
            for label, stencil in stencils.items():
                [first] = stencil.at(momenta[row], p_col, 3)
                records[label]["charged_bubbles_plus_harmonic_one_complex_copy"].append(
                    contracted_square(lowers[row], first, lowers[col]))
                if depth == 2:
                    old_row, _, lift_row, schur_row, _ = splits[row]
                    old_col, _, lift_col, schur_col, _ = splits[col]
                    split_traces[label]["older_bubble"].append(
                        4 * contracted_square(old_row, first[older, older], old_col))
                    first_lift = first @ lift_col
                    adjoint_lift = first.conj().T @ lift_row
                    active_first = lift_row.conj().T @ first_lift
                    split_traces[label]["active_bubble"].append(
                        4 * contracted_square(schur_row, active_first, schur_col))
                    # S'' includes -2*(H'P)_old^* K_old^-1 (H'P)_old.
                    # Each ordered edge contributes the contact at both ends.
                    split_traces[label]["active_motion"].append(4 * (
                        contracted_square(old_row, first_lift[older, :], schur_col)
                        + contracted_square(old_col, adjoint_lift[older, :], schur_row)))

    for label, record in records.items():
        neutral = math.fsum(record.pop("neutral_contacts"))
        charged = math.fsum(record.pop("charged_contacts_one_complex_copy"))
        plus = math.fsum(record.pop("charged_bubbles_plus_harmonic_one_complex_copy"))
        contact = neutral + 2 * charged  # Two real charged colours.
        bubble = 4 * plus  # Two conjugate harmonics and two real charged colours.
        signed = contact - bubble
        radial = 1.5 * math.fsum(record["kernel_path_variance_by_level"])
        record.update(neutral_contact=neutral, two_colour_contact=2 * charged,
                      contact=contact, bubble=bubble, signed_hessian=signed,
                      kernel_normalizer_hessian=radial,
                      free_energy_order_one_hessian=signed / 2 + radial)
        if depth == 2:
            split = {key: math.fsum(value) for key, value in split_traces[label].items()}
            old_signed = split["older_contact"] - split["older_bubble"]
            active_signed = split["active_contact"] - split["active_motion"] - split["active_bubble"]
            reconstruction = abs(signed - old_signed - active_signed)
            assert reconstruction < 1e-7, reconstruction
            record.update(schur_split=split, older_signed=old_signed,
                          active_schur_signed=active_signed, schur_trace_residual=reconstruction)
        if label == "transverse_curvature":
            maxwell = side**DIM * (1 - math.cos(frequency))
            record.update(retained_maxwell_mass=maxwell, signed_per_maxwell_mass=signed / maxwell,
                          kernel_normalizer_per_maxwell_mass=radial / maxwell,
                          free_energy_order_one_per_maxwell_mass=(signed / 2 + radial) / maxwell)
    assert errors["flat_reconstruction"] < 1e-10, errors
    assert errors["second_hermitian"] < 1e-10, errors
    assert max(r["stationarity_relative_residual"] for r in records.values()) < 1e-10, records
    assert abs(records["longitudinal_gauge"]["signed_hessian"]) < 1e-7, records
    assert records["longitudinal_gauge"]["kernel_normalizer_hessian"] < 1e-18, records
    return dict(depth=depth, side=side, finest_side=side * 2**depth,
                free_roots_per_retained_cell=flat.dimension - DIM, records=records, checks=errors)


def certify_first_depth_side_three():
    """Enclose the signs using complex balls and exact third roots of unity."""
    from flint import acb, acb_mat, arb, ctx

    ctx.prec = 128
    omega = (-1 + acb(0, 1) * arb(3).sqrt()) / 2
    powers = (acb(1), omega, omega.conjugate())
    h = History(1)
    flat = h.flat_entries()
    dim = len(h.indices) - DIM
    q = (1, 0, 0, 0)
    momenta = list(sites(3))

    def kernel(entries, p_row, p_col, column, size, skip=0):
        out = acb_mat(size, size)
        for (i, j, dx, dy), values in entries.items():
            if i < skip or j < skip:
                continue
            exponent = sum(c * y - r * x for c, y, r, x in zip(p_col, dy, p_row, dx))
            out[i - skip, j - skip] += values[column] * powers[exponent % 3]
        return out

    def certificate_value(value):
        if not value.is_finite():
            raise ArithmeticError("Ball computation did not enclose a finite value")
        return value.str(24)

    inverses = {p: kernel(flat, p, p, 0, dim, skip=DIM).inv() for p in momenta}
    full = kernel(flat, q, q, 0, dim + DIM)
    records = {}
    for label, mu in (("longitudinal_gauge", 0), ("transverse_curvature", 1)):
        unit = [int(j == mu) for j in range(DIM)]
        forcing = acb_mat(dim, 1, [-full[i + DIM, mu] for i in range(dim)])
        displacement = (inverses[q] * forcing).entries()
        def phase_at(offset):
            return powers[offset % 3]

        amplitude = unit + displacement
        jets = h.jet_entries(amplitude, phase_at)
        neutral = arb(0)
        twice_charge = arb(0)
        bubble = arb(0)
        for p in momenta:
            kinv = inverses[p]
            neutral += (kinv * kernel(jets, p, p, 1, dim)).trace().real
            twice_charge += 2 * (kinv * kernel(jets, p, p, 2, dim)).trace().real
            shifted = tuple(x % 3 for x in add(p, q))
            first = kernel(jets, shifted, p, 3, dim)
            bubble += 4 * (inverses[shifted] * first * kinv * first.conjugate().transpose()).trace().real
        signed = neutral + twice_charge - bubble
        radial = 3 * sum(h.path_variance_by_level(amplitude, phase_at, 3)) / 2
        complete = signed / 2 + radial
        if label == "longitudinal_gauge":
            assert signed.contains(0) and abs(signed) < arb("1e-20"), signed
            assert complete.contains(0) and abs(complete) < arb("1e-20"), complete
        else:
            assert arb("-222.118") < signed < arb("-222.117"), signed
            assert complete < 0, complete
        record = dict(neutral_contact=certificate_value(neutral),
                      two_colour_contact=certificate_value(twice_charge),
                      bubble=certificate_value(bubble),
                      signed_hessian=certificate_value(signed),
                      kernel_normalizer_hessian=certificate_value(radial),
                      free_energy_order_one_hessian=certificate_value(complete))
        if label == "transverse_curvature":
            record["signed_per_maxwell_mass"] = certificate_value(2 * signed / 243)
            record["free_energy_order_one_per_maxwell_mass"] = certificate_value(2 * complete / 243)
        records[label] = record
    return dict(precision_bits=ctx.prec, side=3, depth=1, records=records)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--side", type=int, default=3)
    parser.add_argument("--depth", type=int, choices=(1, 2), nargs="+", default=(1, 2))
    parser.add_argument("--output", type=Path)
    parser.add_argument("--certify", action="store_true", help="Enclose the side-three depth-one signs with python-flint")
    args = parser.parse_args()
    if args.certify:
        report = certify_first_depth_side_three()
    else:
        report = [analyze(args.side, depth) for depth in args.depth]
    print(json.dumps(report, indent=2), flush=True)
    if args.output is not None:
        args.output.write_text(json.dumps(report, indent=2) + "\n")


if __name__ == "__main__":
    main()
