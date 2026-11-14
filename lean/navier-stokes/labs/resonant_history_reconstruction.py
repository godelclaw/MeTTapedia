#!/usr/bin/env python3
"""Exact viscous resonance obstructs an instantaneous NS reconstruction.

Every Fourier output and the canonical pressure are retained. The C2
coordinate-change obstruction, actual solution variation and continuum
signed-energy identity are analytic in README.md, not Lean certificates.
The retarded block below represents a solution coefficient, not a closed
nonlinear fluid or an arbitrary-data continuation bound.
"""

import json
import sympy as s
import pressure_history_source as f


def require(ok, label):
    if not bool(ok):
        raise ArithmeticError(label)


def zero(value, label):
    require(s.simplify(value) == 0, label)


def add(v, w):
    return [f.add(a, b) for a, b in zip(v, w)]


def scale(c, v):
    return [f.scale(c, a) for a in v]


def cosine(k, pol):
    negative = tuple(-a for a in k)
    return [f.clean({k: f.QQ_I.convert(a)/2, negative: f.QQ_I.convert(a)/2}) for a in pol]


def nonlinear(u):
    pressure = f.tensor_pressure(f.tensor(u, u))
    return [f.scale(-1, f.add(f.adv(u, row), f.diff(pressure, j)))
            for j, row in enumerate(u)], pressure


def linearized(u, v):
    nsum, _ = nonlinear(add(u, v))
    nu, _ = nonlinear(u)
    nv, _ = nonlinear(v)
    return add(nsum, scale(-1, add(nu, nv)))


def mean(field):
    value = field.get(f.ORIGIN, f.ZERO)
    require(value.y == 0, 'real full Fourier pairing')
    return value.x


def dilate(v, n):
    return [{tuple(n*a for a in k): value for k, value in row.items()} for row in v]


def main():
    p, q, h = (1, 0, 1), (-2, 1, 2), (0, 0, 1)
    a, b, c = (0, 1, 0), (1, 2, 0), (s.Rational(1, 2), 0, 0)
    k = tuple(x+y for x, y in zip(p, q))
    zero(s.Matrix(p).dot(s.Matrix(q)), 'the two input heat rates are resonant')
    require(s.Matrix([p, q, h]).det() != 0, 'the complete datum has three-dimensional frequency rank')
    for wave, pol in [(p, a), (q, b), (h, c)]:
        zero(s.Matrix(wave).dot(s.Matrix(pol)), 'every actual input is transverse')
    u = add(add(cosine(p, a), cosine(q, b)), cosine(h, c))
    require(not u[2], 'the entire initial third velocity component is zero')
    f.equal(f.trace(f.jac(u)), {}, 'full initial incompressibility')
    n, pressure = nonlinear(u)
    f.equal(f.trace(f.jac(n)), {}, 'full actual projected source is solenoidal')
    expected = f.QQ_I(0, 3)/22
    require(n[2].get(k) == expected, 'actual pressure creates the resonant vertical child')
    require(pressure.get(k) == -f.QQ_I(1)/22, 'the complete canonical pressure has the required mode')
    f.equal(n[2], f.scale(-1, f.diff(pressure, 2)), 'the born vertical component comes from pressure')
    zero(s.Rational(mean(f.dot(u, u)))-s.Rational(25, 8), 'full original kinetic energy')
    gradients = f.jac(u)
    enstrophy = mean(f.add(*(f.mul(row, row) for line in gradients for row in line)))
    zero(s.Rational(enstrophy)-s.Rational(189, 8), 'full original viscous energy cost')
    require(mean(f.dot(u, n)) == 0, 'actual nonlinear kinetic cancellation')

    lapu = [f.lap(row) for row in u]
    commutator = add([f.lap(row) for row in n], scale(-1, linearized(u, lapu)))
    require(any(commutator), 'the entire source is not falsely declared heat equivariant')
    f.equal(commutator[2], {}, 'all vertical quadratic output is in the resonant block')
    for nu_value in [f.QQ_I(1), f.QQ_I(2)/7]:
        tangent = add(scale(nu_value, lapu), n)
        f.equal(tangent[2], n[2], 'every positive-viscosity initial vertical tangent is the full source')

    return_field = linearized(u, n)
    source_energy = mean(f.dot(n, n))
    require(source_energy > 0, 'nonzero full child inventory')
    require(mean(f.dot(u, return_field)) == -source_energy,
            'the signed first parent return pays the full child energy')

    nu, t, r, delay = s.symbols('nu t r delay', positive=True)
    coefficient = 3*s.I/22
    born = coefficient*t*s.exp(-11*nu*t)
    zero(s.diff(born, t)+11*nu*born-coefficient*s.exp(-11*nu*t),
         'the actual second solution variation has its retarded resonant response')
    unknown = s.symbols('unknown')
    zero(nu*(11-2-9)*unknown, 'any quadratic state correction has zero viscous contribution in this block')
    require(coefficient != 0, 'the necessary quadratic cancellation equation is inconsistent')
    a0, b0, z0 = s.symbols('a0 b0 z0')
    direct = s.exp(-11*nu*(r+delay))*(z0+coefficient*(r+delay)*a0*b0)
    at_seam = s.exp(-11*nu*r)*(z0+coefficient*r*a0*b0)
    continued = s.exp(-11*nu*delay)*(at_seam+coefficient*delay*a0*b0*s.exp(-11*nu*r))
    zero(direct-continued, 'retarded blocks compose with the same child and shared parent phase')
    reset = s.exp(-11*nu*delay)*coefficient*delay*a0*b0*s.exp(-11*nu*r)
    zero((direct-reset).subs(z0, 0)-coefficient*r*a0*b0*s.exp(-11*nu*(r+delay)),
         'discarding the child at a seam loses a real history contribution')

    rows = []
    for dilation in [1, 2, 3, 7]:
        v = dilate(u, dilation)
        nv, _ = nonlinear(v)
        child = tuple(dilation*a for a in k)
        require(nv[2][child] == dilation*expected, 'one exact law covers all tested lattice dilations')
        rows.append({'dilation': dilation, 'vertical_child_coefficient': str(nv[2][child])})
    return {
        'parent_modes': [p, q], 'child_mode': k,
        'heat_eigenvalues': [2, 9, 11],
        'full_original_energy': '25/8', 'full_original_enstrophy': '189/8',
        'complete_source_mode_count': len(set().union(*(row.keys() for row in n))),
        'complete_pressure_mode_count': len(pressure),
        'vertical_source_coefficient': '3i/22',
        'actual_second_variation': 'A^2*(3i/22)*t*exp(-11nu*t)+O(A^3) at fixed finite t and sufficiently small A',
        'no_go': 'no time-independent C2 near-identity change makes the full NS residual cubic while retaining the same heat generator; no translation symmetry of the change is needed',
        'retained_state': 'the complex child coefficient and the shared product of parent amplitudes',
        'full_source_energy': str(source_energy),
        'signed_parent_return': str(mean(f.dot(u, return_field))),
        'dilations': rows,
        'scope': 'analytic periodic reconstruction obstruction and actual solution coefficients; not a prohibition of scalar reserves, general nonlinear summaries or global regularity',
    }


if __name__ == '__main__':
    print(json.dumps(main(), indent=2, sort_keys=True))
