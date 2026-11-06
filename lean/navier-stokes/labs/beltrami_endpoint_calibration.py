"""Exact low-shell deformation construction and original-resource checks.

Reuses Huang, arXiv:2607.26895v1, Lemma 2.1 and Theorem 2.4, with
attribution. The deeper full-SL(3) realization is not certified here.
Uniform shell estimates, stochastic bounds and the actual-passive cap
are analytic in README.md. No arbitrary-data regularity is claimed.
"""
import itertools
import json
from collections import Counter

import sympy as s

x = s.Matrix(s.symbols('x y z', real=True))
lam = s.sqrt(2)


def zero(expr, label):
    entries = list(expr) if isinstance(expr, s.MatrixBase) else [expr]
    if any(s.simplify(s.expand(e)) != 0 for e in entries):
        raise ArithmeticError(label)


def grad(f):
    return s.Matrix([s.diff(f, z) for z in x])


def curl(v):
    return s.Matrix([s.diff(v[2], x[1])-s.diff(v[1], x[2]),
                     s.diff(v[0], x[2])-s.diff(v[2], x[0]),
                     s.diff(v[1], x[0])-s.diff(v[0], x[1])])


def lap(v):
    return v.applyfunc(lambda f: sum(s.diff(f, z, 2) for z in x))


def explicit_jet():
    ks = [s.Matrix(k) for k in ((1, 1, 0), (1, -1, 0), (1, 0, 1), (1, 0, -1))]
    es = [s.Matrix(e) for e in ((0, 0, 1), (0, 0, 1), (0, 1, 0), (0, 1, 0))]
    fs = [s.Matrix(f)/lam for f in ((1, -1, 0), (-1, -1, 0), (-1, 0, 1), (1, 0, 1))]
    modes, columns = [], []
    origin = dict.fromkeys(x, 0)
    for k, e, f in zip(ks, es, fs):
        zero(k.cross(e)-lam*f, 'positive helicity polarization')
        zero(k.cross(f)+lam*e, 'complete curl polarization')
        zero(e.dot(e)-1, 'unit first polarization')
        zero(f.dot(f)-1, 'unit second polarization')
        zero(e.dot(f), 'orthogonal polarizations')
        for v in (e*s.cos(k.dot(x))-f*s.sin(k.dot(x)),
                  e*s.sin(k.dot(x))+f*s.cos(k.dot(x))):
            zero(curl(v)-lam*v, 'each entire mode is a curl eigenfield')
            zero(sum(s.diff(v[j], x[j]) for j in range(3)), 'each mode is solenoidal')
            zero(lap(v)+2*v, 'each mode has the same physical heat decay')
            D = v.jacobian(x).subs(origin)
            S = (D+D.T)/2
            columns.append(s.Matrix(list(v.subs(origin))+
                                    [S[0, 0], S[1, 1], S[0, 1], S[0, 2], S[1, 2]]))
            modes.append(v)
    M = s.Matrix.hstack(*columns)
    zero(M.det()+lam, 'independent eight-by-eight determinant agrees with the source')
    h1, h2, h3, h4, h5 = h = s.symbols('h1:6', real=True)
    H = s.Matrix([[h1, h3, h4], [h3, h2, h5], [h4, h5, -h1-h2]])
    coefficients = (M.inv()*s.Matrix([0, 0, 0, *h])).applyfunc(s.simplify)
    W = sum((c*v for c, v in zip(coefficients, modes)), s.zeros(3, 1))
    zero(W.subs(origin), 'the actual material point is fixed')
    zero(W.jacobian(x).subs(origin)-H, 'arbitrary symmetric tracefree gradient')
    energy = s.expand(coefficients.dot(coefficients))
    H2 = s.trace(H*H)
    zero(energy-H2/3-((h1+2*h2)**2+7*h3*h3+7*h4*h4+h5*h5)/3,
         'nonnegative lower preparation-cost remainder')
    zero(3*H2/2-energy-(3*h1*h1/2+h2*h2/2+(h1+h2)**2/2+2*h5*h5),
         'nonnegative upper preparation-cost remainder')
    # One universal vector-calculus identity proves the full pressure
    # cancellation once the checked curl eigenrelation is used.
    v = s.Matrix([s.Function('v'+str(j))(*x) for j in range(3)])
    zero(v.jacobian(x)*v-grad(v.dot(v)/2)+v.cross(curl(v)),
         'full nonlinear acceleration, including its pressure gradient')
    return {'curl_eigenvalue': str(lam), 'determinant': str(M.det()),
            'coefficients_in_C1_R1_C2_R2_C3_R3_C4_R4_order': list(map(str, coefficients)),
            'energy_of_W': str(energy),
            'preparation_cost': '||H||F^2/3 <= ||W_H||2^2 <= 3||H||F^2/2',
            'scope': 'explicit SPD endpoints only; no Runge or full-SL3 certification'}


def physical_clock():
    nu, T, t = s.symbols('nu T t', positive=True)
    c = 2*nu/(1-s.exp(-2*nu*T))
    b = c*s.exp(-2*nu*t)
    clock = (1-s.exp(-2*nu*t))/(1-s.exp(-2*nu*T))
    zero(s.diff(b, t)+2*nu*b, 'actual positive-viscosity heat equation')
    zero(s.diff(clock, t)-b, 'exact deformation clock')
    zero(clock.subs(t, 0), 'the original clock is not reset')
    zero(clock.subs(t, T)-1, 'prescribed endpoint is exp(H)')
    return {'velocity': 'u=c exp(-2nu t) W_H',
            'pressure': '-c^2 exp(-4nu t)(|W_H|^2-mean|W_H|^2)/2',
            'material_deformation_at_origin': 'exp(clock(t)*H)',
            'note': 'vorticity is zero at the fixed origin, though the velocity gradient need not vanish'}


def lattice_bound():
    counts = Counter(sum(a*a for a in k) for k in itertools.product(range(-5, 6), repeat=3))
    rows = []
    for m in (1, 2, 3, 5, 9, 25):
        count = counts[m]
        if count > 18*m:
            raise ArithmeticError('shell count bound')
        rows.append({'lambda_squared': m, 'entire_shell_count': count, 'bound': 18*m})
    E0, nu, ell, t = s.symbols('E0 nu ell t', positive=True)
    remaining = 3*s.sqrt(2)*s.sqrt(E0)*s.exp(-nu*ell**2*t)/nu
    zero(s.diff(remaining, t)+3*s.sqrt(2)*ell**2*s.sqrt(E0)*s.exp(-nu*ell**2*t),
         'remaining original energy pays the entire shell derivative bound')
    return {'fixtures': rows,
            'general_argument': 'two coordinates have at most (2floor(lambda)+1)^2 choices; the third has at most two',
            'BKM_all_time': '3sqrt(2)*sqrt(E0)/nu',
            'reserve': 'R(t)=3sqrt(2)*sqrt(E(t))/nu; R_prime+max(||omega||infty,||grad u||infty,op)<=0',
            'forward_and_inverse_noisy_deformation': 'each <= exp(3sqrt(2)*sqrt(E0)/nu), pathwise',
            'endpoint_preparation_cost': 'E0 >= (nu^2/18)*log(max(||F||op,||F^-1||op))^2',
            'scope': 'single signed curl eigenspace on normalized T3; not arbitrary NS or finite-energy R3'}


if __name__ == '__main__':
    print(json.dumps({'explicit_jet': explicit_jet(), 'actual_clock': physical_clock(),
                      'uniform_single_shell': lattice_bound()}, indent=2))
