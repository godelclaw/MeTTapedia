"""Exact obstruction for a fixed instantaneous quartic NS reserve class.

Full Fourier derivatives retain the canonical pressure tangent and viscosity.
The transfer to actual short-time NS histories is analytic, as explained in
README.md; this is not a Lean certificate or a global-regularity obstruction.
"""
import json
from fractions import Fraction as Q

import sympy as s
import pressure_history_source as f
import mixed_parent_action as independent
from reciprocal_pattern_cycles import mean, mode, vector_add, vector_scale


def need(condition, label):
    if not condition:
        raise ArithmeticError(label)


def pair(a, b):
    value = sum((v*b.get(tuple(-j for j in k), f.ZERO)
                 for k, v in a.items()), f.ZERO)
    need(value.y == 0, 'the complete spatial pairing is real')
    return Q(str(value.x))


def divergence(u):
    return f.add(*(f.diff(a, j) for j, a in enumerate(u)))


def physical(u):
    need(not divergence(u), 'every input and full tangent is divergence-free')
    for row in u:
        need(f.ORIGIN not in row, 'each velocity component has zero mean')
        for k, a in row.items():
            need(row.get(tuple(-j for j in k), f.ZERO) == f.QQ_I(a.x, -a.y),
                 'every negative Fourier coefficient is the conjugate')


def pressure(u):
    p = f.tensor_pressure(f.tensor(u, u))
    f.equal(p, f.green(f.trace(f.matmul(f.jac(u), f.jac(u)))),
            'tensor and derivative Poisson sources give the same pressure')
    need(f.ORIGIN not in p, 'pressure uses the fixed mean-zero gauge')
    return p


def source(u, p):
    result = [f.add(f.scale(-1, f.adv(u, row)),
                    f.scale(-1, f.diff(p, j))) for j, row in enumerate(u)]
    physical(result)
    return result


def variation(u, p, e, v):
    dp = f.tensor_pressure([[f.add(f.mul(u[i], v[j]), f.mul(v[i], u[j]))
                            for j in range(3)] for i in range(3)])
    f.equal(dp, f.scale(2, f.green(f.trace(f.matmul(f.jac(u), f.jac(v))))),
            'both differentiated pressure legs and every output are retained')
    de = f.scale(2, f.dot(u, v))
    return (2*pair(e, de), pair(dp, e)+pair(p, de), 2*pair(p, dp))


def cyclic(amps, frequencies):
    a, b, c = amps
    j, k, ell = frequencies
    return [mode((0, j, 0), a, True), mode((0, 0, k), b, True),
            mode((ell, 0, 0), c, True)]


def sympy_field(u):
    return [{k: s.Rational(str(a.x))+s.I*s.Rational(str(a.y))
             for k, a in row.items()} for row in u]


def independent_variation(u):
    """A second, symbolic dictionary engine computes all three Euler rates."""
    m = independent
    u = sympy_field(u)
    N, p = m.source(u)
    e = m.add(*(m.times(a, a) for a in u))
    de = m.scale(2, m.add(*(m.times(a, b) for a, b in zip(u, N))))
    adv = m.vadd(m.adv(u, N), m.adv(N, u))
    dp = {k: a/sum(j*j for j in k) for k, a in m.div(adv).items() if any(k)}

    def inner(a, b):
        return s.expand(sum(v*b.get(tuple(-j for j in k), 0)
                            for k, v in a.items()))

    return (2*inner(e, de), inner(dp, e)+inner(p, de), 2*inner(p, dp))


def check():
    specs = [((1, 1, 1), (1, 1, 1), Q(1, 4)),
             ((1, 2, 3), (1, 2, 1), Q(1, 4)),
             ((1, 1, 1), (1, 1, 1), Q(1, 2))]
    expected_euler = [[Q(-1, 64), Q(9, 2560), Q(47, 192)],
                      [Q(-1213, 256), Q(617, 8704), Q(619105, 82944)],
                      [Q(-1, 8), Q(9, 320), Q(11, 24)]]
    expected_heat = [[Q(-23847, 2048), 0, Q(-577, 3072)],
                     [Q(-2746861, 2048), 0, Q(-8045, 576)],
                     [Q(-1959, 128), 0, Q(-145, 192)]]
    records, matrix = [], []
    for (amps, frequencies, eps), want_N, want_H in zip(
            specs, expected_euler, expected_heat):
        U = cyclic(amps, frequencies)
        pU = pressure(U)
        need(not pU, 'the complete cyclic seed has zero initial pressure')
        u = vector_add(U, vector_scale(eps, source(U, pU)))
        physical(u)
        p, e = pressure(u), f.dot(u, u)
        N, H = source(u, p), [f.lap(a) for a in u]
        physical(H)
        row, heat = variation(u, p, e, N), variation(u, p, e, H)
        need(list(row) == want_N and list(heat) == want_H,
             'the complete Euler and viscous production rows have exact values')
        need(tuple(map(s.Rational, row)) == independent_variation(u),
             'independent Gaussian-rational and symbolic Fourier engines agree')
        for nu in [Q(1, 7), Q(3, 2)]:
            total = variation(u, p, e, vector_add(N, vector_scale(nu, H)))
            need(total == tuple(n+nu*h for n, h in zip(row, heat)),
                 'full positive-viscosity NS production contains both rows')
        E, F, M, V = mean(e), pair(e, e), pair(p, e), pair(p, p)
        need(E > 0 and F > 0 and 0 <= V <= F,
             'original norms are finite and canonical pressure contraction holds')
        need(2*sum(pair(a, b) for a, b in zip(u, N)) == 0,
             'kinetic energy has exactly zero nonlinear production')
        need(sum(pair(a, b) for a, b in zip(u, H)) < 0,
             'the nonzero actual data lose kinetic energy at positive viscosity')
        negative = vector_scale(-1, u)
        pminus = pressure(negative)
        f.equal(pminus, p, 'pressure is even under velocity sign reversal')
        negative_N = source(negative, pminus)
        negative_H = [f.lap(a) for a in negative]
        need(variation(negative, pminus, e, negative_N) == tuple(-q for q in row),
             'the entire Euler production is odd under velocity sign reversal')
        need(variation(negative, pminus, e, negative_H) == heat,
             'the entire viscous production is even under velocity sign reversal')
        # A finite amplitude checks the degree-five/degree-four law directly.
        amplitude, nu = 3, Q(2, 7)
        v = vector_scale(amplitude, u)
        pv, ev = pressure(v), f.dot(v, v)
        vt = vector_add(source(v, pv), vector_scale(nu, [f.lap(a) for a in v]))
        need(variation(v, pv, ev, vt) == tuple(
            amplitude**5*n+nu*amplitude**4*h for n, h in zip(row, heat)),
            'complete physical production has the claimed amplitude scaling')
        matrix.append(list(map(s.Rational, row)))
        records.append(dict(amplitudes=amps, frequencies=frequencies, epsilon=str(eps),
                            Euler=list(map(str, row)), heat=list(map(str, heat)),
                            F=str(F), M=str(M), V=str(V)))
    determinant = s.Matrix(matrix).det()
    need(determinant == -s.Rational(519747, 22282240),
         'three complete physical fixtures rule out every nonzero fixed triple')
    need(s.Matrix(matrix).rank() == 3, 'the full production map has trivial kernel')
    # A familiar coercive member is included; positivity alone does not pay it.
    row = list(map(Q, records[0]['Euler']))
    heat = list(map(Q, records[0]['heat']))
    need(row[0]+3*row[1]+3*row[2] == Q(1867, 2560),
         'the completed-square stock has a strictly positive Euler production')
    need(heat[0]+3*heat[1]+3*heat[2] == -Q(25001, 2048),
         'the coercive stock retains the whole adverse viscous contribution')
    return dict(fixtures=records, determinant=str(determinant),
                class_tested='fixed real coefficients of F=<|u|^4>, M=<p|u|^2>, V=<p^2>',
                physical_conclusion='every nonzero fixed triple increases on some actual short-time positive-viscosity unforced periodic NS history',
                qualification='coefficients are fixed across all initial data and amplitudes; data-dependent coefficients and history allowances are not ruled out',
                certification='exact algebra and analytic local PDE transfer, not a new Lean theorem',
                global_status='arbitrary-data R3 and T3 history payment remains OPEN')


if __name__ == '__main__':
    print(json.dumps(check(), indent=2, sort_keys=True))
