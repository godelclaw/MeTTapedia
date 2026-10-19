#!/usr/bin/env python3
"""Classical soft-block searches in Cartan and full SU(2) fields.

The arrays may depend on two or four coordinates. Full SU(2) runs use smooth
stereographic quaternion coordinates and preserve ordered products. Two-coordinate arrays are
embedded in the four-dimensional torus; transverse multiplicities are kept.
The objective is the leading large-beta action, not a numerical integral of
the finite-beta generated law. Optimizer trial costs give upper bounds on the infimum only.

Requires numpy, scipy and autograd. Run --self-check before an optimization.
"""

import argparse
import hashlib
import itertools
import importlib.metadata
import json
import platform
import time
from pathlib import Path

import autograd.numpy as anp
import numpy as np
from autograd import value_and_grad
from scipy.optimize import minimize
import scipy
from scipy.special import ive, roots_jacobi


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


def target(side, dim, angle, profile='slab'):
    x = np.indices((side,) * dim)
    field = (x[1] == 1).astype(float) - (x[1] == side - 1).astype(float)
    if profile == 'point':
        field = np.all(x == 0, axis=0).astype(float)
    return np.stack([angle * field] + [np.zeros_like(field)] * (dim - 1), axis=-1)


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
        fixed = target(args.side, args.dim, angle, args.profile)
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
                if initial == 'perturbed':
                    a += .05*rng.randn(*shape)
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
        row = dict(depth=depth, angle=angle, initial=initial, coarse_side=args.side, profile=args.profile,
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



def quaternion_mul(q, r):
    a, u, b, v = q[..., :1], q[..., 1:], r[..., :1], r[..., 1:]
    cross = anp.stack((u[..., 1]*v[..., 2]-u[..., 2]*v[..., 1],
                       u[..., 2]*v[..., 0]-u[..., 0]*v[..., 2],
                       u[..., 0]*v[..., 1]-u[..., 1]*v[..., 0]), axis=-1)
    return anp.concatenate((a*b-anp.sum(u*v, axis=-1, keepdims=True), a*v+b*u+cross), axis=-1)


def quaternion_star(q):
    return q*anp.array([1.0, -1.0, -1.0, -1.0])


def quaternion_chart(z):
    """Smooth stereographic chart; its missing point is approached at infinity."""
    squared = anp.sum(z*z, axis=-1, keepdims=True)
    return anp.concatenate(((1-squared)/(1+squared), 2*z/(1+squared)), axis=-1)


def quaternion_cartan(a):
    return np.stack((np.cos(a), np.sin(a), np.zeros_like(a), np.zeros_like(a)), axis=-1)


def sample_cell(a, displacement):
    """Sample a translated full cell before doing quaternion products."""
    out = a[tuple(slice(int(v) % 2, None, 2) for v in displacement)]
    for axis, amount in enumerate(displacement):
        if amount // 2:
            out = anp.roll(out, -int(amount // 2), axis=axis)
    return out


def quaternion_paths(q, dim):
    result = []
    bits = list(itertools.product((0, 1), repeat=dim))
    one = anp.zeros(tuple(x // 2 for x in q.shape[:dim]) + (4,)) + anp.array([1., 0., 0., 0.])
    for mu in range(dim):
        mean = 0.0 * one
        endpoint = [0] * dim
        endpoint[mu] = 2
        for eps in bits:
            connector, end_connector, prefix = one, one, [0] * dim
            for nu in range(dim):
                if eps[nu]:
                    connector = quaternion_mul(connector, sample_cell(q[..., nu, :], prefix))
                    translated = [x + y for x, y in zip(prefix, endpoint)]
                    end_connector = quaternion_mul(end_connector, sample_cell(q[..., nu, :], translated))
                    prefix[nu] += 1
            second = list(eps)
            second[mu] += 1
            path = quaternion_mul(quaternion_mul(quaternion_mul(connector,
                sample_cell(q[..., mu, :], eps)), sample_cell(q[..., mu, :], second)),
                quaternion_star(end_connector))
            mean = mean + path / len(bits)
        result.append(mean)
    return anp.stack(result, axis=-2)


def quaternion_action(q, dim):
    total = 0.0
    for mu in range(dim):
        for nu in range(mu+1, dim):
            emu, enu = [0]*dim, [0]*dim
            emu[mu], enu[nu] = 1, 1
            holonomy = quaternion_mul(quaternion_mul(quaternion_mul(q[..., mu, :],
                shifted(q[..., nu, :], emu)), quaternion_star(shifted(q[..., mu, :], enu))),
                quaternion_star(q[..., nu, :]))
            total += anp.sum(1-holonomy[..., 0])
    return q.shape[0]**(4-dim)*total


def unpack_quaternion(z, coarse, depth, dim):
    fields, offset = [], 0
    for j in range(depth):
        side = coarse*2**(depth-j)
        size = side**dim*dim*3
        field = anp.reshape(z[offset:offset+size], (side,)*dim+(dim, 3))
        fields.append(quaternion_chart(field))
        offset += size
    return fields


def quaternion_classical(z, fixed, depth, dim, alpha, smoothing):
    fields = unpack_quaternion(z, fixed.shape[0], depth, dim)+[fixed]
    cost = quaternion_action(fields[0], dim)
    for fine, coarse in zip(fields[:-1], fields[1:]):
        mean = quaternion_paths(fine, dim)
        magnitude = anp.sqrt(anp.sum(mean*mean, axis=-1)+smoothing**2)-smoothing
        penalty = magnitude-anp.sum(coarse*mean, axis=-1)
        cost += alpha*coarse.shape[0]**(4-dim)*anp.sum(penalty)
    return cost



def kernel_check():
    """Independent radial Bessel and Haar-quadrature evaluation."""
    def log_z(t):
        return 0.0 if t == 0 else np.log(2.0)+np.log(ive(1, abs(t)))+abs(t)-np.log(abs(t))
    errors = []
    comparisons = []
    for s, r in itertools.product([0.0, 1.0, 16.0, 128.0], [0.0, .1, .5, 1.0]):
        values = []
        for order in [128, 256]:
            x, weights = roots_jacobi(order, .5, .5)
            values.append(float(2/np.pi*np.sum(weights*np.exp(s*r*x-log_z(s*r)))))
        errors.extend([abs(values[1]-1), abs(values[0]-values[1])])
        comparisons.append(float(log_z(s*r)-log_z(s)+s*(1-r)))
    assert max(errors) < 1e-10, errors
    assert min(comparisons) >= -1e-12, comparisons
    return dict(haar_normalization_and_quadrature_error=max(errors),
                minimum_relative_cost_minus_classical_penalty=min(comparisons))

def quaternion_self_check(dim=2):
    rng = np.random.RandomState(1902026)
    side = 6
    a = .3*rng.randn(*((side,)*dim+(dim,)))
    q = quaternion_cartan(a)
    cartan_paths = path_mean(a, dim)
    cartan_residual = float(np.max(np.abs(quaternion_paths(q, dim)[..., :2]
        -np.stack((np.real(cartan_paths), np.imag(cartan_paths)), axis=-1))))
    action_residual = float(abs(quaternion_action(q, dim)-action(a, dim)))
    q = quaternion_chart(.3*rng.randn(*((side,)*dim+(dim,3))))
    g = quaternion_chart(.3*rng.randn(*((side,)*dim+(3,))))
    transformed, expected = [], []
    gc = g[(slice(None,None,2),)*dim]
    for mu in range(dim):
        step = [0]*dim
        step[mu] = 1
        transformed.append(quaternion_mul(quaternion_mul(g, q[..., mu, :]),
                                         quaternion_star(shifted(g, step))))
        expected.append(quaternion_mul(quaternion_mul(gc, quaternion_paths(q, dim)[..., mu, :]),
                                      quaternion_star(shifted(gc, step))))
    gauge_paths = float(np.max(np.abs(quaternion_paths(anp.stack(transformed, axis=-2), dim)
                                     -anp.stack(expected, axis=-2))))
    gauge_action = float(abs(quaternion_action(anp.stack(transformed, axis=-2), dim)
                            -quaternion_action(q, dim)))
    fixed = quaternion_cartan(target(3, dim, .3))
    z = .1*rng.randn(side**dim*dim*3)
    direction = rng.randn(z.size)
    direction /= np.linalg.norm(direction)
    fun = lambda v: quaternion_classical(v, fixed, 1, dim, 64/3, 1e-9)
    value, derivative = value_and_grad(fun)(z)
    step = 1e-5
    finite = (fun(z+step*direction)-fun(z-step*direction))/(2*step)
    gradient_residual = float(abs(finite-np.dot(derivative, direction)))
    assert max(cartan_residual, action_residual, gauge_paths, gauge_action) < 1e-10
    assert gradient_residual < 1e-5
    return dict(kernel=kernel_check(), cartan_path_residual=cartan_residual, cartan_action_residual=action_residual,
                gauge_path_residual=gauge_paths, gauge_action_residual=gauge_action,
                directional_gradient_residual=gradient_residual, objective=float(value))


def quaternion_run(args):
    rows = []
    for depth, angle, initial in itertools.product(args.depths, args.angles, args.initial):
        fixed = quaternion_cartan(target(args.side, args.dim, angle, args.profile))
        shapes = [(args.side*2**(depth-j),)*args.dim+(args.dim, 3) for j in range(depth)]
        rng = np.random.RandomState(args.seed+100*depth+int(1000*angle))
        fields = []
        for j, shape in enumerate(shapes):
            if initial == 'zero':
                z = np.zeros(shape)
            elif initial == 'random':
                z = .5*rng.randn(*shape)
            else:
                scale = 2**(depth-j)
                indices = np.indices(shape[:-2])//scale
                angles = target(args.side, args.dim, angle, args.profile)[tuple(indices)]/scale
                z = np.stack((np.tan(angles/2), np.zeros_like(angles), np.zeros_like(angles)), axis=-1)
                if initial == 'perturbed':
                    z += .05*rng.randn(*shape)
            fields.append(z)
        start = np.concatenate([z.reshape(-1) for z in fields])
        fun = lambda z: quaternion_classical(z, fixed, depth, args.dim, args.alpha, args.smoothing)
        started = time.monotonic()
        result = minimize(value_and_grad(fun), start, method='L-BFGS-B', jac=True,
                          options=dict(maxiter=args.iterations, ftol=1e-12, gtol=1e-8, maxls=30))
        states = unpack_quaternion(result.x, args.side, depth, args.dim)
        exact = float(quaternion_classical(result.x, fixed, depth, args.dim, args.alpha, 0.0))
        means = [np.asarray(quaternion_paths(q, args.dim)) for q in states]
        coarse_action = float(quaternion_action(fixed, args.dim))
        links = sum(args.dim*shape[0]**4 for shape in shapes[1:])+args.dim*args.side**4
        error_budget = args.alpha*args.smoothing*links
        offset, physical_gradient, chart_norm = 0, 0.0, 0.0
        for shape in shapes:
            size = int(np.prod(shape))
            coordinates = result.x[offset:offset+size].reshape(shape)
            gradient = result.jac[offset:offset+size].reshape(shape)
            squared = np.sum(coordinates*coordinates, axis=-1)
            physical_gradient = max(physical_gradient, float(np.max((1+squared)/2*np.linalg.norm(gradient, axis=-1))))
            chart_norm = max(chart_norm, float(np.max(np.sqrt(squared))))
            offset += size
        row = dict(group='SU2', depth=depth, angle=angle, initial=initial, coarse_side=args.side, profile=args.profile,
                   dependent_coordinates=args.dim, embedded_dimension=4, alpha=args.alpha,
                   coarse_action=coarse_action, exact_classical_cost=exact,
                   ratio=exact/coarse_action if coarse_action else None,
                   smoothed_cost=float(result.fun), smoothing_error_bound=error_budget,
                   minimum_mean_norm=[float(np.min(np.linalg.norm(m, axis=-1))) for m in means],
                   gradient_infinity_norm=float(np.max(np.abs(result.jac))),
                   physical_gradient_max=physical_gradient, maximum_chart_norm=chart_norm,
                   unitarity_residual=max(float(np.max(np.abs(np.sum(q*q, axis=-1)-1))) for q in states),
                   iterations=int(result.nit), optimizer_success=bool(result.success),
                   optimizer_message=str(result.message), elapsed_seconds=time.monotonic()-started)
        assert -1e-7 <= exact-result.fun <= error_budget+1e-6
        rows.append(row)
        print(json.dumps(row), flush=True)
    return rows

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--self-check', action='store_true')
    parser.add_argument('--group', choices=['cartan', 'su2'], default='cartan')
    parser.add_argument('--dim', type=int, choices=[2, 4], default=2)
    parser.add_argument('--side', type=int, default=3)
    parser.add_argument('--profile', choices=['slab', 'point'], default='slab')
    parser.add_argument('--depths', type=int, nargs='+', default=[1, 2, 3])
    parser.add_argument('--angles', type=float, nargs='+', default=[0.1, 0.5, 2.5])
    parser.add_argument('--initial', nargs='+', choices=['zero', 'smooth', 'perturbed', 'random'], default=['smooth'])
    parser.add_argument('--alpha', type=float, default=64.0/3.0)
    parser.add_argument('--smoothing', type=float, default=1e-9)
    parser.add_argument('--iterations', type=int, default=100)
    parser.add_argument('--seed', type=int, default=1902026)
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    data = dict(scope='Cartan or full SU(2), as specified by group; two-coordinate runs retain four-dimensional multiplicities. Classical leading large-beta action; no finite-beta integration or certified global minimization.',
                source_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
                versions=dict(python=platform.python_version(), numpy=np.__version__, scipy=scipy.__version__,
                              autograd=importlib.metadata.version('autograd')),
                arguments={k:str(v) if isinstance(v,Path) else v for k,v in vars(args).items()})
    if args.self_check:
        data['checks'] = quaternion_self_check(args.dim) if args.group == 'su2' else self_check()
        print(json.dumps(data['checks']), flush=True)
    else:
        data['rows'] = quaternion_run(args) if args.group == 'su2' else run(args)
    if args.output:
        args.output.write_text(json.dumps(data, indent=2)+'\n')


if __name__ == '__main__':
    main()
