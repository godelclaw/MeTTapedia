"""Pressure-retaining stress reconstruction and a noncoercive compression.

Exact full Fourier algebra retains the harmonic mode, canonical pressure
and actual NS tangents. The concentrated-family limit and local PDE
transfer are analytic in README.md, not Lean certificates. No arbitrary-
data history payment or new continuation criterion is claimed.
"""
import json
from fractions import Fraction as Q
from math import comb

import sympy as s
import quartic_pressure_class as q

f = q.f
ONE = {f.ORIGIN: f.QQ_I.one}


def transpose(M):
    return list(map(list, zip(*M)))


def project(v):
    potential = f.green(q.divergence(v))
    return [f.add(v[j], f.diff(potential, j)) for j in range(3)]


def left_project(M):
    return transpose([project(column) for column in transpose(M)])


def matrix_norm2(M):
    return sum(q.pair(a, a) for row in M for a in row)


def block_identity():
    a, b, c, d, e, h = s.symbols('a b c d e h', real=True)
    S = s.Matrix([[a, b, c], [b, d, e], [c, e, h]])
    P = s.diag(0, 1, 1)
    L, B, pressure = P*S, P*S*P, -a
    q.need(S == L+L.T-B-pressure*(s.eye(3)-P), 'independent symbolic tensor reconstruction')
    square = lambda M: sum(x*x for x in M)
    q.need(s.expand(square(S)-2*square(L)+square(B)-pressure**2) == 0,
           'the norm identity holds for every symmetric block, not only rank-one fixtures')


def summary(v):
    q.physical(v)
    S = f.tensor(v, v)
    L = left_project(S)
    B = transpose(left_project(transpose(L)))
    p = q.pressure(v)
    reconstructed = [[f.add(L[i][j], L[j][i], f.scale(-1, B[i][j]),
                            f.diff(f.diff(f.green(p), i), j))
                      for j in range(3)] for i in range(3)]
    f.same_matrices(S, reconstructed, 'pressure and projected stress reconstruct the entire stress')
    for i in range(3):
        for j in range(3):
            q.need(q.mean(L[i][j]) == q.mean(S[i][j]), 'the complete harmonic stress is retained')
    e = f.dot(v, v)
    E, F = q.mean(e), q.pair(e, e)
    single, double, pressure = matrix_norm2(L), matrix_norm2(B), q.pair(p, p)
    q.need(F == matrix_norm2(S), 'dyadic stress norm is exactly the fourth moment')
    q.need(F == 2*single-double+pressure, 'exact symmetric-tensor Hodge norm identity')
    q.need(F/2 <= single+pressure <= F, 'retaining pressure restores uniform quartic coercivity')
    q.need(single >= double, 'the mixed longitudinal/transverse block has nonnegative norm')
    return E, F, single, double, pressure


def polynomial_profile(n):
    x = s.symbols('x', real=True)
    denominator = sum(Q((-1)**j*comb(n, j), 2*j+1) for j in range(n+1))
    P = sum(s.Rational((-1)**j*comb(n, j), 2*j+1)*x**(2*j+1)
            for j in range(n+1))/s.Rational(denominator)
    q.need(s.factor(s.diff(P, x)-(1-x*x)**n/s.Rational(denominator)) == 0,
           'the flattening polynomial is monotone on [-1,1]')
    q.need(P.subs(x, 1) == 1 and P.subs(x, -1) == -1 and denominator > 0,
           'the odd polynomial has exact normalized endpoints')
    return denominator


def laminate(m, n, N):
    denominator = polynomial_profile(n)
    a = ONE
    base = f.add(ONE, q.mode((1, 0, 0), Q(1)))
    for _ in range(m):
        a = f.mul(a, base)
    sine = q.mode((0, N, 0), Q(1), True)
    square, power = f.mul(sine, sine), sine
    terms = []
    for j in range(n+1):
        terms.append(f.scale(Q((-1)**j*comb(n, j), 2*j+1)/denominator, power))
        power = f.mul(power, square)
    g = f.add(*terms)
    primitive = {k: c/(f.II*k[1]) for k, c in g.items()}
    f.equal(f.diff(primitive, 1), g, 'periodic zero-mean primitive retains every mode')
    v = [f.mul(a, g), f.scale(-1, f.mul(f.diff(a, 0), primitive)), {}]
    E, F, single, double, pressure = summary(v)
    Ea = q.pair(a, a)
    q.need(Ea == Q(comb(4*m, 2*m), 2**(2*m)), 'exact longitudinal concentration second moment')
    a2 = f.mul(a, a)
    q.need(q.pair(a2, a2) == Q(comb(8*m, 4*m), 2**(4*m)),
           'exact longitudinal concentration fourth moment')
    # Dividing every quadratic stress by E is exact normalization to energy1.
    # Display decimals only; all identities and inequalities above are rational.
    return {'m': m, 'n': n, 'N': N, 'velocity_modes': sum(map(len, v)),
            'energy_after_normalization': 1,
            'F_over_E_squared': float(F/E**2),
            'single_projection_over_E_squared': float(single/E**2),
            'double_projection_over_E_squared': float(double/E**2),
            'pressure_over_E_squared': float(pressure/E**2),
            'F_over_single_projection': float(F/single),
            'scope': 'finite exact fixtures; the unbounded sequence is analytic'}


def opposite_histories():
    # Reuse PGA10 at N=1, not a newly discovered physical growth seed.
    v = [q.mode((0, 1, 0), Q(60), True),
         q.mode((1, 0, 0), Q(60), True),
         f.add(q.mode((1, 0, 0), Q(60), True), q.mode((1, 1, 0), Q(60), True))]
    S, p, e = f.tensor(v, v), q.pressure(v), f.dot(v, v)
    minus = q.vector_scale(-1, v)
    f.same_matrices(S, f.tensor(minus, minus), 'opposite velocities have identical full stresses')
    f.equal(q.pressure(minus), p, 'opposite velocities have identical canonical pressures')
    rates = []
    for u, sign in ((v, 1), (minus, -1)):
        tangent = q.vector_add(q.source(u, p), [f.lap(a) for a in u])
        et = f.scale(2, f.dot(u, tangent))
        rate = 2*q.pair(e, et)
        G = 4*q.pair(p, f.adv(u, e))
        X2 = sum(q.pair(e, f.add(*(f.mul(f.diff(a, j), f.diff(a, j)) for a in u)))
                 for j in range(3))
        Y2 = sum(q.pair(a, a) for a in f.grad(e))
        D4 = 4*X2+2*Y2
        q.need(G == sign*Q(60**5, 2) and D4 == Q(59*60**4, 2),
               'the reused pressure work and complete viscous cost agree with PGA10')
        q.need(rate == G-D4 and sign*rate > 0,
               'literal positive-viscosity NS has the stated opposite initial fourth-moment rates')
        rates.append({'sign': sign, 'G': str(G), 'D4': str(D4), 'F_prime': str(rate)})
    summary(v)
    return {'nu': 1, 'same_entire_stress_and_pressure': True, 'rates': rates,
            'scope': 'analytic local full-velocity histories, not a reached high-record original Z'}


if __name__ == '__main__':
    block_identity()
    summary(f.fixture())
    print(json.dumps({'universal_block_identity': 'passed',
                      'three_dimensional_reconstruction_fixture': 'passed',
                      'laminates': [laminate(*row) for row in ((1, 1, 16), (2, 3, 64), (3, 6, 256))],
                      'directed_history': opposite_histories()}, indent=2))
