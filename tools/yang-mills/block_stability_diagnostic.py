#!/usr/bin/env python3
"""Generated Maxwell forms for repeated four-dimensional lattice blocks.

All spectral values are numerical diagnostics.  The momentum minimum is a
minimum over the reported sample, never a uniform spectral certificate.
Fine gradients are removed before inversion; zero-momentum harmonic fields
are separate from gauge gradients and have no coarse Maxwell ratio.

The Fourier convention uses link angles, the unnormalized lattice energy
sum |curl A|^2, and covariance normalization L^(-4) for L=b^J.  The Wilson
quadratic action is beta/2 times that energy, for each Lie-algebra color.

Examples:
  python3 block_stability_diagnostic.py --models anchored2,pivot4,cell2 --depths 1 2 3
  python3 block_stability_diagnostic.py --self-check
"""

import argparse
from collections import defaultdict
from fractions import Fraction
import itertools
import json
import math
import platform
import time

import numpy as np
import scipy
from scipy.integrate import quad_vec
from scipy.linalg import null_space
from scipy.stats import qmc

D = 4
MODELS = {
    "anchored2": (2, "anchored"),
    "anchored3": (3, "anchored"),
    "pivot4": (2, "four-rest"),
    "pivot3": (3, "pivot-transverse"),
    "transverse2": (2, "transverse"),
    "transverse3": (3, "transverse"),
    "cell2": (2, "cell"),
    "cell3": (3, "cell"),
}


def difference(k):
    return np.expm1(1j * np.asarray(k))


def path_sum(q, length):
    """Sum exp(i r q), 0 <= r < length, stable at multiples of 2 pi."""
    q = (np.asarray(q) + np.pi) % (2 * np.pi) - np.pi
    return (length * np.exp(.5j * (length - 1) * q)
            * np.sinc(length * q / (2 * np.pi)) / np.sinc(q / (2 * np.pi)))


def walk(steps):
    position = np.zeros(D, dtype=int)
    links = []
    for nu, sign in steps:
        if sign < 0:
            position[nu] -= 1
        links.append((tuple(position), nu, sign))
        if sign > 0:
            position[nu] += 1
    return links, tuple(position)


def connector(t):
    return [(nu, 1 if t[nu] > 0 else -1)
            for nu in range(D) for _ in range(abs(t[nu]))]


def stencil(model):
    """Exact rational stencil of the anchored-endpoint path average."""
    b, kind = MODELS[model]
    result = defaultdict(Fraction)
    for mu in range(D):
        tr = [nu for nu in range(D) if nu != mu]
        if kind == "anchored":
            paths = [[(mu, 1)] * b]
        elif kind == "four-rest":
            paths = [[(mu, 1), (mu, 1)]] + [
                [(mu, 1), (nu, -1), (mu, 1), (nu, 1)] for nu in tr]
        else:
            if kind == "pivot-transverse":
                offsets = range(0, -b, -1)
            elif b == 3:
                offsets = range(-1, 2)
            else:
                offsets = range(b)
            dimensions = list(range(D)) if kind == "cell" else tr
            paths = []
            for choices in itertools.product(offsets, repeat=len(dimensions)):
                t = np.zeros(D, dtype=int)
                t[dimensions] = choices
                c = connector(t)
                reverse = [(nu, -sign) for nu, sign in reversed(c)]
                if kind == "pivot-transverse":
                    paths.append([(mu, 1)] + c + [(mu, 1)] * (b - 1) + reverse)
                else:
                    paths.append(c + [(mu, 1)] * b + reverse)
        weight = Fraction(1, len(paths))
        for steps in paths:
            links, end = walk(steps)
            assert end == tuple(b * int(nu == mu) for nu in range(D))
            if kind == "pivot-transverse":
                assert all(any(v % b for v in base) for base, _, _ in links[1:])
            for base, nu, sign in links:
                result[mu, nu, base] += sign * weight
    return {key: value for key, value in result.items() if value}


def stencil_symbol(model, q):
    q = np.asarray(q)
    out = np.zeros(q.shape[:-1] + (D, D), complex)
    for (mu, nu, offset), coefficient in stencil(model).items():
        out[..., mu, nu] += float(coefficient) * np.exp(1j * (q @ offset))
    return out


def symbol(model, q, quotient=False):
    """Fast symbol; cell quotient omits a pure coarse-gradient correction."""
    q = np.asarray(q)
    b, kind = MODELS[model]
    z = np.exp(1j * q)
    out = np.zeros(q.shape[:-1] + (D, D), complex)
    if kind == "anchored":
        diagonal = path_sum(q, b)
        for mu in range(D):
            out[..., mu, mu] = diagonal[..., mu]
        return out
    if kind == "four-rest":
        w = z.conj()
        out = .25 * (z * (z - 1))[..., :, None] * w[..., None, :]
        for mu in range(D):
            out[..., mu, mu] += 1 + .25 * z[..., mu] * w.sum(axis=-1)
        return out
    if kind == "pivot-transverse":
        offsets = list(range(0, -b, -1))
    elif b == 3:
        offsets = [-1, 0, 1]
    else:
        offsets = list(range(b))
    mean_phase = sum(z ** t for t in offsets) / len(offsets)
    # A path to a negative coordinate is a sum of negatively oriented links.
    mean_connector = np.zeros_like(z)
    for t in offsets:
        if t >= 0:
            mean_connector += sum((z ** r for r in range(t)), np.zeros_like(z))
        else:
            mean_connector -= sum((z ** r for r in range(t, 0)), np.zeros_like(z))
    mean_connector /= len(offsets)
    for mu in range(D):
        dimensions = list(range(D)) if kind == "cell" else [nu for nu in range(D) if nu != mu]
        h = np.prod(mean_phase[..., dimensions], axis=-1)
        c = np.zeros_like(z)
        prefix = np.ones(q.shape[:-1], complex)
        for nu in dimensions:
            c[..., nu] = prefix * mean_connector[..., nu]
            prefix *= mean_phase[..., nu]
        if kind == "pivot-transverse":
            out[..., mu, :] = -z[..., mu, None] * difference((b - 1) * q[..., mu, None]) * c
            out[..., mu, mu] += 1 + z[..., mu] * h * path_sum(q[..., mu], b - 1)
        else:
            if not (kind == "cell" and quotient):
                out[..., mu, :] = -difference(b * q[..., mu, None]) * c
            out[..., mu, mu] += h * path_sum(q[..., mu], b)
    return out


def transverse_basis(k):
    d = difference(k)
    if np.linalg.norm(d) < 1.e-14:
        raise ValueError("Zero momentum has harmonic modes, not a transverse Maxwell ratio")
    return null_space(d.conj()[None, :]), float(np.vdot(d, d).real)


def projected_block(model, q, depth, basis):
    b, _ = MODELS[model]
    h = np.broadcast_to(basis.conj().T, q.shape[:-1] + (D - 1, D)).copy()
    for level in reversed(range(depth)):
        h = h @ symbol(model, b ** level * q, quotient=True)
    return h


def alias_values(model, k, depth, aliases, basis):
    length = MODELS[model][0] ** depth
    q = (np.asarray(k)[None, :] + 2 * np.pi * aliases) / length
    h = projected_block(model, q, depth, basis)
    lam = np.sum(np.abs(difference(q)) ** 2, axis=-1)
    return (h @ h.conj().swapaxes(-1, -2)) / lam[..., None, None]


def cube_aliases(side, first=0, count=None):
    count = side ** D - first if count is None else count
    flat = np.arange(first, first + count, dtype=np.int64)
    a = np.stack([(flat // side ** j) % side for j in range(D)], axis=-1)
    return a - side // 2


def exact_covariance(model, k, depth, chunk=65536):
    basis, _ = transverse_basis(k)
    length = MODELS[model][0] ** depth
    total = np.zeros((D - 1, D - 1), complex)
    for first in range(0, length ** D, chunk):
        m = cube_aliases(length, first, min(chunk, length ** D - first))
        total += alias_values(model, k, depth, m, basis).sum(axis=0)
    return total / length ** D


def diagonal_covariance(model, k, depth, tolerance=2.e-10):
    """All aliases via a separable Laplace integral for anchored/cell blocks.

    Quadrature error is estimated by QUADPACK; the exponential tail bound is
    explicit arithmetic, but neither is a formally verified interval bound.
    """
    b, kind = MODELS[model]
    assert kind in ("anchored", "cell")
    length = b ** depth
    m = np.arange(length) - length // 2
    q = (np.asarray(k)[:, None] + 2 * np.pi * m[None, :]) / length
    lam = np.abs(difference(q)) ** 2
    s2 = np.abs(path_sum(q, length)) ** 2
    base = np.ones_like(s2) if kind == "anchored" else s2 / length ** 2
    special = base * s2
    minimum = float(lam.min(axis=1).sum())

    def integrand(t):
        exponential = np.exp(-t * lam)
        ordinary = np.sum(base * exponential, axis=1) / length
        marked = np.sum(special * exponential, axis=1) / length
        return np.array([marked[mu] * np.prod(np.delete(ordinary, mu)) for mu in range(D)])

    weight = float(np.max(integrand(0)))
    endpoint = max(1., math.log(max(math.e, weight / (minimum * tolerance * .01))) / minimum)
    upper = math.log1p(endpoint)
    diagonal, error = quad_vec(lambda t: integrand(math.expm1(t)) * math.exp(t),
                               0., upper, epsabs=tolerance, epsrel=tolerance,
                               points=np.arange(1., upper), limit=1000)
    tail = weight * math.exp(-minimum * endpoint) / minimum
    basis, _ = transverse_basis(k)
    return basis.conj().T @ np.diag(diagonal) @ basis, float(error), float(tail)


def stratified_covariance(model, k, depth, samples_log2=14, replicas=4, seed=1902026):
    """Scrambled Sobol estimates, resolving the low-alias cube exactly.

    Independent replicates measure integration variation; they are not a
    rigorous error bar. Large factor-three depths have too many aliases for
    direct enumeration. Each shell uses its exact finite counting weight.
    """
    b, _ = MODELS[model]
    length = b ** depth
    basis, _ = transverse_basis(k)
    sizes = [b ** j for j in range(depth + 1)]
    exact_side = max(s for s in sizes if s ** D <= 65536)
    exact = alias_values(model, k, depth, cube_aliases(exact_side), basis).sum(axis=0)
    estimates = []
    for replicate in range(replicas):
        total = exact.copy()
        previous = exact_side
        for side in sizes:
            if side <= exact_side:
                continue
            points = qmc.Sobol(D, scramble=True, seed=seed + 101 * replicate + side).random_base2(samples_log2)
            m = np.floor(side * points).astype(np.int64) - side // 2
            inside = np.all((m >= -(previous // 2)) & (m < previous - previous // 2), axis=1)
            values = alias_values(model, k, depth, m[~inside], basis)
            total += (side ** D / len(points)) * values.sum(axis=0)
            previous = side
        estimates.append(total / length ** D)
    return np.asarray(estimates)


def ratios_from_covariance(covariance, k):
    _, lam = transverse_basis(k)
    eigenvalues = np.linalg.eigvalsh((covariance + covariance.conj().T) / 2)
    if np.min(eigenvalues) <= 0:
        raise ArithmeticError("The sampled transverse covariance is not positive definite")
    return np.sort(1 / (lam * eigenvalues))


def inspect(model, k, depth, exact_alias_limit=1048576, samples_log2=14, replicas=4):
    started = time.monotonic()
    b, kind = MODELS[model]
    row = {"model": model, "factor": b, "depth": depth, "k": list(map(float, k)),
           "alias_count": b ** (D * depth)}
    if kind in ("anchored", "cell"):
        covariance, error, tail = diagonal_covariance(model, k, depth)
        row.update(method="complete alias sum via separable Laplace quadrature",
                   covariance_quadrature_error_estimate=error, covariance_tail_upper_bound=tail)
    elif row["alias_count"] <= exact_alias_limit:
        covariance = exact_covariance(model, k, depth)
        row.update(method="complete finite alias enumeration in floating point")
    else:
        estimates = stratified_covariance(model, k, depth, samples_log2, replicas)
        covariance = estimates.mean(axis=0)
        minima = [float(ratios_from_covariance(c, k)[0]) for c in estimates]
        row.update(method="stratified finite-alias scrambled Sobol estimate",
                   samples_log2_per_shell=samples_log2, replicas=replicas,
                   replicate_minimum_ratios=minima,
                   replicate_ratio_spread=max(minima) - min(minima),
                   covariance_replicate_deviation=float(np.max(np.linalg.norm(estimates - covariance, axis=(1, 2)))))
    row["ratios"] = ratios_from_covariance(covariance, k).tolist()
    row["hermitian_residual"] = float(np.max(np.abs(covariance - covariance.conj().T)))
    row["seconds"] = time.monotonic() - started
    return row


def exact_four_rest_gram():
    terms = stencil("pivot4")
    gram = defaultdict(Fraction)
    for (mu, lam, a), x in terms.items():
        for (nu, lam2, b), y in terms.items():
            if lam != lam2:
                continue
            offset = tuple(p - q for p, q in zip(a, b))
            if all(t % 2 == 0 for t in offset):
                gram[mu, nu, tuple(t // 2 for t in offset)] += x * y
    gram = {key: value for key, value in gram.items() if value}
    expected = defaultdict(Fraction)
    for mu, nu in itertools.product(range(D), repeat=2):
        expected[mu, nu, tuple(int(i == mu) - int(i == nu) for i in range(D))] += Fraction(1, 8)
        if mu == nu:
            expected[mu, nu, (0,) * D] += Fraction(3, 2)
    assert gram == expected
    return {"arithmetic": "exact Python Fraction coefficient comparison",
            "identity": "Q Q* = (3/2) I + (1/8) T T*, (T phi)_mu(x)=phi(x+e_mu)",
            "stencil_terms": len(terms), "gram_terms": len(gram), "lean_verified": False}


def dense_cell_check(model, k):
    """Independent real-cell Bloch matrix and constrained Gaussian inverse."""
    b, kind = MODELS[model]
    sites = list(itertools.product(range(b), repeat=D))
    index = {x: j for j, x in enumerate(sites)}
    size = len(sites)
    shifts = []
    for nu in range(D):
        t = np.zeros((size, size), complex)
        for j, x in enumerate(sites):
            y = list(x)
            y[nu] = (y[nu] + 1) % b
            t[j, index[tuple(y)]] = np.exp(1j * k[nu]) if x[nu] == b - 1 else 1
        shifts.append(t - np.eye(size))
    grad = np.stack(shifts, axis=1).reshape(size * D, size)
    pairs = list(itertools.combinations(range(D), 2))
    curl = np.zeros((size * len(pairs), size * D), complex)
    for j in range(size):
        for a, (mu, nu) in enumerate(pairs):
            curl[j * len(pairs) + a, nu::D] += shifts[mu][j]
            curl[j * len(pairs) + a, mu::D] -= shifts[nu][j]
    block = np.zeros((D, size * D), complex)
    for (mu, nu, offset), coefficient in stencil(model).items():
        cell, parity = zip(*(divmod(x, b) for x in offset))
        block[mu, D * index[parity] + nu] += float(coefficient) * np.exp(1j * np.dot(k, cell))
    physical = null_space(grad.conj().T)
    c = curl @ physical
    precision = c.conj().T @ c
    image = block @ physical
    basis, coarse_lam = transverse_basis(k)
    restricted = basis.conj().T @ image
    solution = np.linalg.solve(precision, restricted.conj().T)
    covariance = restricted @ solution
    alias = exact_covariance(model, k, 1)
    item = {"alias_vs_cell_covariance": float(np.max(np.abs(covariance - alias))),
            "fine_gauge_orthogonality": float(np.max(np.abs(grad.conj().T @ physical))),
            "curl_gradient_residual": float(np.max(np.abs(curl @ grad))),
            "inverse_residual": float(np.max(np.abs(precision @ solution - restricted.conj().T)))}
    if kind == "cell":
        # The gauge-invariant coarse quadratic form, in the link-angle convention.
        dc = difference(k)
        hc = coarse_lam * np.eye(D) - np.outer(dc, dc.conj())
        comparison = block.conj().T @ hc @ block - curl.conj().T @ curl
        item["curl_energy_comparison_max_eigenvalue"] = float(np.linalg.eigvalsh(comparison)[-1])
    return item


def self_check():
    rng = np.random.default_rng(1902026)
    q = rng.uniform(-np.pi, np.pi, (11, D))
    k = np.array([.4, 1.2, -.9, 2.])
    rows = []
    for model, (b, _) in MODELS.items():
        fast = symbol(model, q)
        direct = stencil_symbol(model, q)
        gauge = np.einsum("nij,nj->ni", fast, difference(q)) - difference(b * q)
        normalization = symbol(model, np.zeros((1, D)))[0] - b * np.eye(D)
        item = {"model": model, "stencil_residual": float(np.max(np.abs(fast - direct))),
                "gauge_residual": float(np.max(np.abs(gauge))),
                "constant_field_residual": float(np.max(np.abs(normalization)))}
        item.update(dense_cell_check(model, k))
        if MODELS[model][1] in ("anchored", "cell"):
            a = exact_covariance(model, k, 2)
            c, err, tail = diagonal_covariance(model, k, 2)
            item.update(laplace_vs_enumeration=float(np.max(np.abs(a - c))),
                        quadrature_error=err, tail_bound=tail)
        assert max(item[x] for x in item if x.endswith("residual")) < 1.e-11, item
        if "laplace_vs_enumeration" in item:
            assert item["laplace_vs_enumeration"] < 1.e-8, item
        assert item["alias_vs_cell_covariance"] < 1.e-10, item
        if "curl_energy_comparison_max_eigenvalue" in item:
            assert item["curl_energy_comparison_max_eigenvalue"] < 1.e-10, item
        rows.append(item)
    return {"checks": rows, "four_rest_gram": exact_four_rest_gram()}


def momenta(grid, random):
    points = {}
    if grid:
        for n in itertools.product(range(grid), repeat=D):
            if any(n):
                k = ((2 * np.pi * np.asarray(n) / grid + np.pi) % (2 * np.pi)) - np.pi
                points[tuple(k)] = "complete coarse Fourier grid, side " + str(grid)
    for k in ([np.pi] * D, [np.pi, 0, 0, 0], [np.pi / 8, 0, 0, 0],
              [1.e-4, 0, 0, 0], [.4, 1.2, -.9, 2.]):
        points[tuple(k)] = "specified momentum probe"
    rng = np.random.default_rng(1902026)
    for k in rng.uniform(-np.pi, np.pi, (random, D)):
        points[tuple(k)] = "seeded continuous momentum sample"
    return points


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--models", default="anchored2,pivot4,pivot3,transverse2,transverse3,cell2,cell3")
    parser.add_argument("--depths", type=int, nargs="+", default=[1, 2, 3])
    parser.add_argument("--grid", type=int, default=0)
    parser.add_argument("--random", type=int, default=0)
    parser.add_argument("--samples-log2", type=int, default=14)
    parser.add_argument("--replicas", type=int, default=4)
    parser.add_argument("--exact-alias-limit", type=int, default=1048576)
    parser.add_argument("--self-check", action="store_true")
    parser.add_argument("--output")
    args = parser.parse_args()
    if args.self_check:
        result = self_check()
    else:
        models = args.models.split(",")
        if any(model not in MODELS for model in models) or min(args.depths) < 1 or args.replicas < 2:
            parser.error("Select known models, positive depths and at least two replicates")
        result = {"normalization": "L^-4 alias covariance; unnormalized sum of squared curls; link-angle fields",
                  "scope": "sampled momenta and numerical integration; no uniform spectral claim",
                  "harmonic_modes": "k=0 is excluded from ratios because the coarse Maxwell form vanishes; these are not gauge modes",
                  "versions": {"python": platform.python_version(), "numpy": np.__version__, "scipy": scipy.__version__},
                  "rows": []}
        last_save = time.monotonic()
        for model in models:
            for depth in args.depths:
                for k, source in momenta(args.grid, args.random).items():
                    row = inspect(model, k, depth, args.exact_alias_limit, args.samples_log2, args.replicas)
                    row["momentum_source"] = source
                    result["rows"].append(row)
                    if args.output and time.monotonic() - last_save >= 15:
                        with open(args.output, "w") as f:
                            json.dump(result, f, indent=2)
                            f.write("\n")
                        last_save = time.monotonic()
                    print(json.dumps(row), flush=True)
    if args.output:
        with open(args.output, "w") as f:
            json.dump(result, f, indent=2)
            f.write("\n")
    else:
        print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
