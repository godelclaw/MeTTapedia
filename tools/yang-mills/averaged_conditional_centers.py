#!/usr/bin/env python3
"""Conditional curvature centers for the complete averaged Gaussian reference.

The prior is the depth-j Maxwell marginal with its full alias sum and all
previous soft penalties. The next conditional uses the actual ordered-path
block derivative in the 49 non-tree coordinates of each cell. These are
quadratic reference calculations, not generated nonlinear Haar estimates.

A linear programme maximizes one fine conditional-mean plaquette subject to
unit bounds on every coarse plaquette. Gauge and harmonic freedoms are removed
by a rooted spanning tree and four wrapping edges, or by Coulomb gauge and
zero mean. Feasible witnesses, residuals and solver duality errors are recorded.
Floating-point optimization does not certify a uniform bound or a counterexample
in Lean. In particular, a lower prior combined with a stronger current penalty
must not be identified with the Gaussian chain that retains its full precision.

Requires numpy, scipy and the dependencies of averaged_haar_importance.py.
"""
import argparse
import hashlib
import itertools
import json
import platform
import time
from pathlib import Path

import numpy as np
import scipy
from scipy.optimize import linprog
from scipy.sparse import lil_matrix, vstack

import averaged_haar_importance as haar


def generated_variances(p, depth, prior_alpha):
    """Diagonal propagator representative at a nonzero momentum."""
    if depth == 0:
        return np.full(4, 1 / (4 * np.sin(p / 2)**2).sum())
    scale = 2**depth
    aliases = np.array(list(itertools.product(range(-scale // 2, scale // 2), repeat=4)))
    shifted = p + 2 * np.pi * aliases
    weights = (np.sinc(shifted / (2 * np.pi)) /
               np.sinc(shifted / (2 * np.pi * scale)))**2
    fine_lam = (4 * np.sin(shifted / (2 * scale))**2).sum(axis=1)
    bare = ((weights.prod(axis=1) / fine_lam)[:, None] * weights).sum(axis=0) / scale**2
    noise = (4 * (2 + np.cos(p)) / 9 * (1 - 4.**(-depth)) +
             16 * (1 - np.cos(p)) / 45 * (1 - 16.**(-depth))) / prior_alpha
    return bare + noise


def precision_from_variances(p, variances):
    d = np.expm1(1j * p)
    w = 1 / variances
    wd = w * d
    return np.diag(w) - np.outer(wd, wd.conj()) / np.sum(w * abs(d)**2)


def generated_precision(p, depth, prior_alpha):
    """Closed full-alias propagator, including accumulated Gaussian noise."""
    if np.vdot(np.expm1(1j * p), np.expm1(1j * p)).real < 1e-24:
        return np.zeros((4, 4), complex)  # harmonic mode
    return precision_from_variances(p, generated_variances(p, depth, prior_alpha))


def precision_grid(side, depth, prior_alpha):
    """Cache reflections/permutations of the even diagonal variances."""
    cache = {}
    result = np.empty((side,) * 4 + (4, 4), complex)
    for x in itertools.product(range(side), repeat=4):
        if not any(x):
            result[x] = 0
            continue
        folded = [min(i, side - i) for i in x]
        order = np.argsort(folded)
        key = tuple(folded[i] for i in order)
        if key not in cache:
            cache[key] = generated_variances(2 * np.pi * np.array(key) / side, depth, prior_alpha)
        variances = np.empty(4)
        variances[order] = cache[key]
        result[x] = precision_from_variances(2 * np.pi * np.array(x) / side, variances)
    return result


def alias_matrix(p, matrices):
    phase = (np.exp(1j * haar.bits @ (p / 2))[:, None] *
             (-1.)**(haar.bits @ haar.bits.T) / 4)
    return np.einsum('ea,amn,fa->emfn', phase, matrices, phase.conj(),
                     optimize=True).reshape(64, 64)


def direct_schur(p, depth, alpha):
    """Independent recursive elimination using the actual cell matrices."""
    m, q = haar.cell_operators(p, [0.] * 4)
    q = q[:, haar.free]
    if depth > 1:
        m = alias_matrix(p, np.array([
            direct_schur(p / 2 + np.pi * e, depth - 1, alpha) for e in haar.bits]))
    m = m[np.ix_(haar.free, haar.free)]
    h = m + alpha * q.conj().T @ q
    return alpha * np.eye(4) - alpha**2 * q @ np.linalg.solve(h, q.conj().T)


def coarse_constraints(side):
    sites = list(itertools.product(range(side), repeat=4))
    index = {x: i for i, x in enumerate(sites)}
    count = side**4
    curl = lil_matrix((6 * count, 4 * count))
    divergence = lil_matrix((count + 4, 4 * count))
    fixed = set()
    for i, x in enumerate(sites):
        for k, (mu, nu) in enumerate(itertools.combinations(range(4), 2)):
            xm, xn = list(x), list(x)
            xm[mu] = (xm[mu] + 1) % side
            xn[nu] = (xn[nu] + 1) % side
            curl[6 * i + k, 4 * i + mu] += 1
            curl[6 * i + k, 4 * index[tuple(xm)] + nu] += 1
            curl[6 * i + k, 4 * index[tuple(xn)] + mu] -= 1
            curl[6 * i + k, 4 * i + nu] -= 1
        for mu in range(4):
            xm = list(x)
            xm[mu] = (xm[mu] - 1) % side
            divergence[i, 4 * i + mu] += 1
            divergence[i, 4 * index[tuple(xm)] + mu] -= 1
            divergence[count + mu, 4 * i + mu] = 1
        if any(x):
            mu = max(k for k in range(4) if x[k])
            parent = list(x)
            parent[mu] -= 1
            fixed.add(4 * index[tuple(parent)] + mu)
    for mu in range(4):
        endpoint = [0] * 4
        endpoint[mu] = side - 1
        fixed.add(4 * index[tuple(endpoint)] + mu)
    assert len(fixed) == count + 3
    return sites, curl.tocsr(), divergence.tocsr(), sorted(fixed)


def covariant_coarse_operators(side, phase):
    """Curl and gradient for two charged colors about a constant flat field.

    ``phase`` is the adjoint phase per coarse link. Complex modulus is the
    Euclidean norm of the two real color components. In particular, charged
    wrapping modes are not removed as if they were neutral harmonic modes.
    """
    sites = list(itertools.product(range(side), repeat=4))
    index = {x: i for i, x in enumerate(sites)}
    count = side**4
    curl = lil_matrix((6 * count, 4 * count), dtype=complex)
    gradient = lil_matrix((4 * count, count), dtype=complex)
    for i, x in enumerate(sites):
        for mu in range(4):
            y = list(x)
            y[mu] = (y[mu] + 1) % side
            gradient[4 * i + mu, index[tuple(y)]] += np.exp(1j * phase[mu])
            gradient[4 * i + mu, i] -= 1
        for k, (mu, nu) in enumerate(itertools.combinations(range(4), 2)):
            y, z = list(x), list(x)
            y[mu], z[nu] = (y[mu] + 1) % side, (z[nu] + 1) % side
            curl[6 * i + k, 4 * i + mu] += 1
            curl[6 * i + k, 4 * index[tuple(z)] + mu] -= np.exp(1j * phase[nu])
            curl[6 * i + k, 4 * index[tuple(y)] + nu] += np.exp(1j * phase[mu])
            curl[6 * i + k, 4 * i + nu] -= 1
    return curl.tocsr(), gradient.tocsr()


def fine_curl_row(p, parity):
    """The positively oriented (0,1) plaquette at the indicated cell corner."""
    e = haar.bits[parity]
    row = np.zeros(64, complex)
    row[4 * parity] += 1
    row[4 * parity + 1] -= 1
    for mu, direction, sign in [(0, 1, 1), (1, 0, -1)]:
        nxt = e.copy()
        nxt[mu] = 1 - nxt[mu]
        row[4 * haar.index[tuple(nxt)] + direction] += sign * (np.exp(1j * p[mu]) if e[mu] else 1)
    return row[haar.free]


def calculate(side, depth, alpha, prior_alpha, parity, gauge, witness=None):
    started = time.monotonic()
    sites, curl, divergence, fixed = coarse_constraints(side)
    count = side**4
    prior = precision_grid(2 * side, depth, prior_alpha)
    ward = 0.
    for x in itertools.product(range(2 * side), repeat=4):
        p = 2 * np.pi * np.array(x) / (2 * side)
        ward = max(ward, float(np.linalg.norm(prior[x] @ np.expm1(1j * p))))
    response = np.empty((side,) * 4 + (49, 4), complex)
    symbol = np.empty((side,) * 4 + (4,), complex)
    solve_error = baseline_error = response_ward = 0.
    minimum_eigenvalue = float('inf')
    for x in sites:
        p = 2 * np.pi * np.array(x) / side
        bare, q = haar.cell_operators(p, [0.] * 4)
        q = q[:, haar.free]
        m = alias_matrix(p, np.array([prior[tuple(np.array(x) + side * e)] for e in haar.bits]))
        if depth == 0:
            baseline_error = max(baseline_error, float(abs(m - bare).max()))
        m = m[np.ix_(haar.free, haar.free)]
        h = m + alpha * q.conj().T @ q
        r = np.linalg.solve(h, alpha * q.conj().T)
        response[x] = r
        symbol[x] = fine_curl_row(p, parity) @ r
        response_ward = max(response_ward, float(abs(symbol[x] @ np.expm1(1j * p))))
        solve_error = max(solve_error, float(abs(h @ r - alpha * q.conj().T).max()))
        minimum_eigenvalue = min(minimum_eigenvalue, float(np.linalg.eigvalsh(h).min()))
    kernel = np.fft.fftn(symbol, axes=(0, 1, 2, 3)) / count
    row = kernel.real.reshape(-1)
    active = np.array([i for i in range(4 * count) if gauge != 'axial' or i not in fixed])
    inequalities = vstack([curl[:, active], -curl[:, active]]).tocsr()
    eq = {} if gauge == 'axial' else dict(A_eq=divergence, b_eq=np.zeros(count + 4))
    print(json.dumps(dict(event='optimize', side=side, depth=depth, alpha=alpha,
                          prior_alpha=prior_alpha, gauge=gauge)), flush=True)
    opt = linprog(-row[active], A_ub=inequalities, b_ub=np.ones(12 * count),
                  bounds=[(None, None)] * len(active), method='highs',
                  options=dict(primal_feasibility_tolerance=1e-9,
                               dual_feasibility_tolerance=1e-9), **eq)
    if not opt.success:
        raise RuntimeError(opt.message)
    a = np.zeros(4 * count)
    a[active] = opt.x
    coarse = curl @ a
    # Check the FFT convention independently, using actual fine-link differences.
    af = np.fft.fftn(a.reshape((side,) * 4 + (4,)), axes=(0, 1, 2, 3))
    rf = np.einsum('...ij,...j->...i', response, af)
    root = np.fft.ifftn(rf, axes=(0, 1, 2, 3))
    fine = haar.embed(root, side)
    c01 = fine[..., 0] + np.roll(fine[..., 1], -1, axis=0) - np.roll(fine[..., 0], -1, axis=1) - fine[..., 1]
    physical = c01[tuple(haar.bits[parity])]
    value = float(row @ a)
    dual = float(np.sum(opt.ineqlin.marginals))
    stationarity = -row[active] - inequalities.T @ opt.ineqlin.marginals
    if gauge == 'coulomb':
        stationarity -= divergence.T @ opt.eqlin.marginals
    result = dict(side=side, reference_depth=depth, prior_alpha=prior_alpha,
                  alpha=alpha, parity=haar.bits[parity].tolist(), gauge=gauge,
                  fine_mean=value, coarse_curvature_max=float(abs(coarse).max()),
                  quotient_dimension=len(active) if gauge == 'axial' else 3 * count - 3,
                  gauge_residual=float(abs(a[fixed]).max()) if gauge == 'axial' else float(abs(divergence @ a).max()),
                  primal_dual_gap=float(abs(opt.fun - dual)),
                  dual_stationarity=float(abs(stationarity).max()),
                  solve_residual=solve_error, ward=ward, response_ward=response_ward,
                  imaginary_kernel=float(abs(kernel.imag).max()),
                  imaginary_mean=float(abs(root.imag).max()),
                  physical_curl_error=float(abs(physical - value)),
                  baseline_error=baseline_error,
                  sampled_conditional_eigenvalue_min=minimum_eigenvalue,
                  seconds=time.monotonic() - started)
    if witness:
        np.savez_compressed(witness, coarse_field=a, side=side, reference_depth=depth,
                            alpha=alpha, prior_alpha=prior_alpha, parity=parity)
        result['witness_sha256'] = hashlib.sha256(Path(witness).read_bytes()).hexdigest()
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--side', type=int, default=3)
    parser.add_argument('--depth', type=int, default=3)
    parser.add_argument('--alpha', type=float, default=4)
    parser.add_argument('--prior-alpha', type=float, default=4)
    parser.add_argument('--parity', type=int, default=4)
    parser.add_argument('--gauge', choices=['axial', 'coulomb'], default='axial')
    parser.add_argument('--output', type=Path)
    parser.add_argument('--witness', type=Path)
    parser.add_argument('--check-schur', action='store_true')
    args = parser.parse_args()
    if args.side < 3 or args.depth < 0 or args.alpha <= 0 or args.prior_alpha <= 0 or not 0 <= args.parity < 16:
        parser.error('side >= 3, depth >= 0, positive penalties and parity in [0,16) are required')
    checks = []
    if args.check_schur:
        for j in range(1, min(args.depth, 3) + 1):
            for p in [np.array([.21, .63, 1.12, -.82]), np.array([0., 0., 1., 2.]),
                      np.array([1e-4, -2e-4, 0., 0.]), np.array([np.pi] * 4)]:
                checks.append(dict(depth=j, momentum=p.tolist(), max_error=float(abs(
                    generated_precision(p, j, args.prior_alpha) -
                    direct_schur(p, j, args.prior_alpha)).max())))
    result = dict(scope='finite Gaussian reference; floating-point diagnostic',
                  numpy=np.__version__, scipy=scipy.__version__, python=platform.python_version(),
                  script_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
                  schur_checks=checks,
                  calculation=calculate(args.side, args.depth, args.alpha, args.prior_alpha,
                                        args.parity, args.gauge, args.witness))
    if args.output:
        args.output.write_text(json.dumps(result, indent=2) + '\n')
    print(json.dumps(result, indent=2), flush=True)


if __name__ == '__main__':
    main()
