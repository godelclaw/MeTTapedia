#!/usr/bin/env python3
"""Classical soft-block search in an exact Cartan subfamily of SU(2).

The arrays may depend on two or four coordinates. Two-coordinate arrays are
embedded in the four-dimensional torus; transverse multiplicities are kept.
The objective is the leading large-beta action, not a numerical integral of
the finite-beta generated law. Optimizer minima are upper bounds only.

Requires numpy, scipy and autograd. Run --self-check before an optimization.
"""

import argparse
import hashlib
import itertools
import json
import platform
import time
from pathlib import Path

import autograd.numpy as anp
import numpy as np
from autograd import value_and_grad
from scipy.optimize import minimize
import scipy


def shifted(a, displacement):
    for axis, amount in enumerate(displacement):
        if amount:
            a = anp.roll(a, -amount, axis=axis)
    return a


def path_mean(a, dim):
    """All full-cell paths, with one coordinate-ordered connector per site."""
    result = []
    stride = (slice(None, None, 2),) * dim
    bits = list(itertools.product((0, 1), repeat=dim))
    for mu in range(dim):
        mean = 0.0j
        for eps in bits:
            connector = anp.zeros_like(a[..., 0])
            prefix = [0] * dim
            for nu in range(dim):
                if eps[nu]:
                    connector = connector + shifted(a[..., nu], prefix)
                    prefix[nu] += 1
            second = list(eps)
            second[mu] += 1
            endpoint = [0] * dim
            endpoint[mu] = 2
            phase = (connector + shifted(a[..., mu], eps)
                     + shifted(a[..., mu], second) - shifted(connector, endpoint))
            mean = mean + anp.exp(1j * phase[stride]) / len(bits)
        result.append(mean)
    return anp.stack(result, axis=-1)


def action(a, dim):
    total = 0.0
    for mu in range(dim):
        for nu in range(mu + 1, dim):
            emu, enu = [0] * dim, [0] * dim
            emu[mu], enu[nu] = 1, 1
            curl = a[..., mu] + shifted(a[..., nu], emu) - shifted(a[..., mu], enu) - a[..., nu]
            total = total + anp.sum(1.0 - anp.cos(curl))
    return a.shape[0] ** (4 - dim) * total


def target(side, dim, angle):
    x = np.indices((side,) * dim)
    profile = (x[1] == 1).astype(float) - (x[1] == side - 1).astype(float)
    return np.stack([angle * profile] + [np.zeros_like(profile)] * (dim - 1), axis=-1)


def unpack(z, coarse, depth, dim):
    fields, offset = [], 0
    for j in range(depth):
        side = coarse * 2 ** (depth - j)
        size = side ** dim * dim
        fields.append(anp.reshape(z[offset:offset + size], (side,) * dim + (dim,)))
        offset += size
    return fields


def classical(z, fixed, depth, dim, alpha, smoothing):
    fields = unpack(z, fixed.shape[0], depth, dim) + [fixed]
    cost = action(fields[0], dim)
    for fine, coarse in zip(fields[:-1], fields[1:]):
        mean = path_mean(fine, dim)
        magnitude = anp.sqrt(anp.real(mean) ** 2 + anp.imag(mean) ** 2 + smoothing ** 2) - smoothing
        penalty = magnitude - anp.real(anp.exp(-1j * coarse) * mean)
        cost = cost + alpha * coarse.shape[0] ** (4 - dim) * anp.sum(penalty)
    return cost


def self_check():
    rng = np.random.RandomState(1902026)
    dim, side = 2, 6
    a = 0.3 * rng.randn(side, side, dim)
    phi = 0.2 * rng.randn(side, side)
    transformed = []
    for mu in range(dim):
        step = [0] * dim
        step[mu] = 1
        transformed.append(a[..., mu] + phi - shifted(phi, step))
    transformed = np.stack(transformed, axis=-1)
    coarse_phi = phi[::2, ::2]
    expected = []
    for mu in range(dim):
        step = [0] * dim
        step[mu] = 1
        expected.append(path_mean(a, dim)[..., mu] * np.exp(1j * (coarse_phi - shifted(coarse_phi, step))))
    gauge_residual = float(np.max(np.abs(path_mean(transformed, dim) - np.stack(expected, axis=-1))))
    fixed = target(3, dim, 0.3)
    z, direction = a.reshape(-1), rng.randn(a.size)
    direction /= np.linalg.norm(direction)
    fun = lambda v: classical(v, fixed, 1, dim, 64.0 / 3.0, 1e-9)
    value, derivative = value_and_grad(fun)(z)
    step = 1e-5
    finite = (fun(z + step * direction) - fun(z - step * direction)) / (2 * step)
    gradient_residual = float(abs(finite - np.dot(derivative, direction)))
    constant = np.zeros_like(a) + 0.17
    constant_residual = float(np.max(np.abs(path_mean(constant, dim) - np.exp(2j * 0.17))))
    assert gauge_residual < 1e-12, gauge_residual
    assert gradient_residual < 1e-6, gradient_residual
    assert constant_residual < 1e-12, constant_residual
    return dict(gauge_residual=gauge_residual, directional_gradient_residual=gradient_residual,
                constant_path_residual=constant_residual, objective=float(value))


def run(args):
    rows = []
    for depth, angle, initial in itertools.product(args.depths, args.angles, args.initial):
        fixed = target(args.side, args.dim, angle)
        shapes = [(args.side * 2 ** (depth - j),) * args.dim + (args.dim,) for j in range(depth)]
        rng = np.random.RandomState(args.seed + 100 * depth + int(1000 * angle))
        fields = []
        for j, shape in enumerate(shapes):
            if initial == 'zero':
                a = np.zeros(shape)
            elif initial == 'random':
                a = rng.uniform(-np.pi, np.pi, size=shape)
            else:
                scale = 2 ** (depth - j)
                indices = np.indices(shape[:-1]) // scale
                a = fixed[tuple(indices)] / scale
            fields.append(a)
        z = np.concatenate([a.reshape(-1) for a in fields])
        fun = lambda v: classical(v, fixed, depth, args.dim, args.alpha, args.smoothing)
        started = time.monotonic()
        result = minimize(value_and_grad(fun), z, method='L-BFGS-B', jac=True,
                          options=dict(maxiter=args.iterations, ftol=1e-12, gtol=1e-8, maxls=30))
        states = unpack(result.x, args.side, depth, args.dim)
        exact = float(classical(result.x, fixed, depth, args.dim, args.alpha, 0.0))
        means = [np.asarray(path_mean(a, args.dim)) for a in states]
        coarse_action = float(action(fixed, args.dim))
        links = sum(args.dim * shape[0] ** 4 for shape in shapes[1:]) + args.dim * args.side ** 4
        error_budget = args.alpha * args.smoothing * links
        row = dict(depth=depth, angle=angle, initial=initial, coarse_side=args.side,
                   dependent_coordinates=args.dim, embedded_dimension=4, alpha=args.alpha,
                   coarse_action=coarse_action, exact_classical_cost=exact,
                   ratio=exact/coarse_action if coarse_action else None,
                   smoothed_cost=float(result.fun), smoothing_error_bound=error_budget,
                   minimum_mean_norm=[float(np.min(np.abs(m))) for m in means],
                   gradient_infinity_norm=float(np.max(np.abs(result.jac))),
                   iterations=int(result.nit), optimizer_success=bool(result.success),
                   optimizer_message=str(result.message), elapsed_seconds=time.monotonic()-started)
        assert -1e-8 <= exact - result.fun <= error_budget + 1e-7
        rows.append(row)
        print(json.dumps(row), flush=True)
    return rows


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--self-check', action='store_true')
    parser.add_argument('--dim', type=int, choices=[2, 4], default=2)
    parser.add_argument('--side', type=int, default=3)
    parser.add_argument('--depths', type=int, nargs='+', default=[1, 2, 3])
    parser.add_argument('--angles', type=float, nargs='+', default=[0.1, 0.5, 2.5])
    parser.add_argument('--initial', nargs='+', choices=['zero', 'smooth', 'random'], default=['smooth'])
    parser.add_argument('--alpha', type=float, default=64.0/3.0)
    parser.add_argument('--smoothing', type=float, default=1e-9)
    parser.add_argument('--iterations', type=int, default=100)
    parser.add_argument('--seed', type=int, default=1902026)
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    data = dict(scope='Exact Cartan SU(2) subfamily; two-coordinate runs retain four-dimensional multiplicities. Classical leading large-beta action; no finite-beta integration or certified global minimization.',
                source_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
                versions=dict(python=platform.python_version(), numpy=np.__version__, scipy=scipy.__version__),
                arguments={k:str(v) if isinstance(v,Path) else v for k,v in vars(args).items()})
    if args.self_check:
        data['checks'] = self_check()
        print(json.dumps(data['checks']), flush=True)
    else:
        data['rows'] = run(args)
    if args.output:
        args.output.write_text(json.dumps(data, indent=2)+'\n')


if __name__ == '__main__':
    main()
