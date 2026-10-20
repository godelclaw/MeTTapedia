#!/usr/bin/env python3
"""Exact fixtures for pressure histories at a growing global vorticity peak.

The global-max comparison, implicit-function argument, actual PDE intervals
and adjoint concentration are analytic in README.md. These checks retain
all source/pressure modes and verify perturbation and time coefficients.
They do not certify a complete-history payment or NS regularity.
"""

import json

import sympy as s

from green_history_payment import datum
from solenoidal_geometric_cost import (
    f, pm, Q, add, scale, cross, harmonic, projection, eqv,
    velocity_time_jets,
)
from vorticity_direction_payment import zero


def evaluate(field, point):
    value = sum((s.Rational(a.x)+s.I*s.Rational(a.y))
                *s.I**(sum(k[j]*point[j] for j in range(3)) % 4)
                for k, a in field.items())
    value = s.expand_complex(value).expand()
    zero(s.im(value), 'real exact peak evaluation')
    return s.re(value)


def vector_at(fields, point):
    return s.Matrix([evaluate(v, point) for v in fields])


def hessian_at(field, point):
    return s.Matrix([[evaluate(f.diff(f.diff(field, i), j), point)
                      for j in range(3)] for i in range(3)])


def global_max_algebra():
    x, v = s.symbols('x v', real=True)
    h = s.sqrt(1-x*x)
    envelope = (1+x*x)*(1-v*v)+(1+x+h*v)**2
    polynomial = 3*x**3+5*x**2-3*x-1
    square = 2*x*x*(v-(1+x)*h/(2*x*x))**2
    zero(6-envelope-square-(1-x)*polynomial/(2*x*x),
         'global upper bound after completing a square')
    zero(envelope.subs(v, 1)-(1+x+h)**2,
         'small-x maximum is on the boundary')
    zero(polynomial.subs(x, 1/s.sqrt(2))
         -s.Rational(3, 2)*(1-1/s.sqrt(2)),
         'positive polynomial at the large-x endpoint')
    zero(s.diff(polynomial, x)-(9*x*x+10*x-3),
         'positive polynomial derivative on the large-x interval')
    return {
        'base_global_vorticity_squared': 6,
        'equality_points_in_units_pi_over_2':
            [[sx, sy, -sx] for sx in (-1, 1) for sy in (-1, 1)],
        'scope': 'square identities checked; compact-domain extremum proof analytic',
    }


def peak_perturbation():
    U = datum(-1)
    V = [f.scale(-1, harmonic((0, 1, 1))), {}, harmonic((1, 0, 0))]
    if any(pm.mean(p) for p in U+V):
        raise AssertionError('the physical data have zero mean')
    f.equal(pm.divergence(U), {}, 'base incompressibility')
    f.equal(pm.divergence(V), {}, 'perturbation incompressibility')
    B, C = f.jac(U), f.jac(V)
    w, z = f.curl(U), f.curl(V)
    sx, sy, sz = [harmonic(k) for k in ((1, 0, 0), (0, 1, 0), (0, 0, 1))]
    cx, cy = [harmonic(k, 'cos') for k in ((1, 0, 0), (0, 1, 0))]
    eqv(w, [f.mul(sx, sy), f.add(sx, f.mul(cx, cy), f.scale(-1, sz)), sy],
        'global-maximum comparison uses the actual complete vorticity')
    g0, g1 = f.dot(w, w), f.scale(2, f.dot(w, z))
    q0 = f.add(*(f.mul(B[i][j], B[j][i])
                 for i in range(3) for j in range(3)))
    q1 = f.add(*(f.add(f.mul(B[i][j], C[j][i]), f.mul(C[i][j], B[j][i]))
                 for i in range(3) for j in range(3)))
    q2 = f.add(*(f.mul(C[i][j], C[j][i])
                 for i in range(3) for j in range(3)))
    pressures = [f.green(q) for q in (q0, q1, q2)]
    cyz = harmonic((0, 1, 1), 'cos')
    expected_pressures = [
        f.mul(f.add(sx, f.scale(Q(2)/3, f.mul(cx, cy))), sz),
        f.add(f.scale(-1, f.mul(cx, sz)),
              f.scale(Q(2)/3, f.mul(sx, cyz)),
              f.scale(Q(1)/2, f.mul(cx, harmonic((0, 0, 1), 'cos'))),
              f.scale(Q(1)/6, f.mul(cx, harmonic((0, 2, 1), 'cos')))),
        f.scale(-Q(2)/3, f.mul(cx, cyz)),
    ]
    for j, (actual, expected) in enumerate(zip(pressures, expected_pressures)):
        f.equal(actual, expected, ('explicit canonical pressure coefficient', j))
    sources = [projection(cross(U, w)),
               projection(add(cross(U, z), cross(V, w))),
               projection(cross(V, z))]
    for coefficient in (Q(0), Q(1)/7, -Q(2)/5):
        u = add(U, scale(coefficient, V))
        jets, actual_p = velocity_time_jets(u, Q(1), 2)
        expected_p = f.add(*(f.scale(coefficient**j, p)
                             for j, p in enumerate(pressures)))
        f.equal(actual_p[0], expected_p, ('full physical pressure polynomial', coefficient))
        expected_n = add(*(scale(coefficient**j, n)
                           for j, n in enumerate(sources)))
        eqv(projection(cross(u, f.curl(u))), expected_n,
            ('complete generated source polynomial', coefficient))
        eqv(expected_n, add(scale(-1, [f.adv(u, p) for p in u]),
                           scale(-1, f.grad(expected_p))),
            ('canonical pressure is retained in the momentum equation', coefficient))
        omega = f.curl(u)
        source_time = projection(add(cross(jets[1], omega),
                                     cross(u, f.curl(jets[1]))))
        physical_renewal = add(source_time,
                              scale(-1, [f.lap(p) for p in expected_n]))
        nonlinear_renewal = projection(add(cross(expected_n, omega),
                                           cross(u, f.curl(expected_n))))
        heat_commutator = [{}, {}, {}]
        for j in range(3):
            derivative = [f.diff(p, j) for p in u]
            heat_commutator = add(heat_commutator,
                scale(-2, projection(cross(derivative, f.curl(derivative)))))
        eqv(physical_renewal, add(nonlinear_renewal, heat_commutator),
            ('full nonlinear renewal and viscous commutator', coefficient))
        eqv(jets[2], add([f.lap(p) for p in jets[1]], source_time),
            ('actual second PDE derivative retains the renewal', coefficient))
    stretch0 = f.dot(w, f.matvec(B, w))
    stretch1 = f.add(f.dot(z, f.matvec(B, w)),
                     f.dot(w, f.matvec(C, w)), f.dot(w, f.matvec(B, z)))
    points = [(sx, sy, -sx) for sx in (-1, 1) for sy in (-1, 1)]
    for point in points:
        zero(evaluate(g0, point)-6, 'base global maximum attained')
        for residual in vector_at(sources[0], point):
            zero(residual, 'base nonlinear source vanishes at the peak')
        for residual in vector_at(f.grad(pressures[0]), point):
            zero(residual, 'base pressure gradient vanishes at the peak')
        zero(evaluate(stretch0, point), 'base longitudinal stretching vanishes')
        H0 = hessian_at(g0, point)
        if [(-H0)[:j, :j].det() for j in (1, 2, 3)] != [6, 8, 32]:
            raise AssertionError('all four base maxima are strictly nondegenerate')
    peak_splits = [evaluate(g1, point) for point in points]
    if peak_splits != [2, -6, 6, -2]:
        raise AssertionError(('first global-peak splitting', peak_splits))
    point = (1, -1, -1)
    H = hessian_at(g0, point)
    if H != s.Matrix([[-6, -4, 0], [-4, -4, 0], [0, 0, -4]]):
        raise AssertionError('strict negative peak Hessian')
    if [(-H)[:j, :j].det() for j in (1, 2, 3)] != [6, 8, 32]:
        raise AssertionError('positive principal minors of minus the Hessian')
    shift = -H.inv()*vector_at(f.grad(g1), point)
    if shift != s.Matrix([2, -2, 0]):
        raise AssertionError('peak location must move with the perturbed field')
    for residual in vector_at(f.grad(g1), point)+H*shift:
        zero(residual, 'first maximum equation')
    source_jac = s.Matrix([[evaluate(f.diff(sources[0][i], j), point)
                           for j in range(3)] for i in range(3)])
    n1 = vector_at(sources[1], point)+source_jac*shift
    p1 = vector_at(f.grad(pressures[1]), point)+hessian_at(pressures[0], point)*shift
    if n1 != s.Matrix([-s.Rational(2, 3), -s.Rational(4, 3), -2]):
        raise AssertionError('full generated tangent at the moved peak')
    if p1 != s.Matrix([-s.Rational(1, 3), s.Rational(4, 3), 0]):
        raise AssertionError('pressure gradient at the moved peak')
    zero(-n1.dot(p1)-s.Rational(14, 9), 'positive generated pressure return')
    first_stretch = evaluate(stretch1, point)+vector_at(f.grad(stretch0), point).dot(shift)
    zero(first_stretch-1, 'positive longitudinal stretching at the actual peak')
    base_B = s.Matrix([[evaluate(p, point) for p in row] for row in B])
    base_w = vector_at(w, point)
    zero(sum(p*p for p in base_B)/s.sqrt(2)
         -evaluate(stretch0, point)/s.sqrt(1+base_w.dot(base_w))-2*s.sqrt(2),
         'full nonnegative local cost at the base peak')
    return {
        'datum': 'U_-1+epsilon*(-sin(y+z),0,sin(x)), then multiply by a',
        'selected_peak': '(pi/2,-pi/2,-pi/2)+epsilon*(2,-2,0)+O(epsilon^2)',
        'first_squared_peak_values': [str(v) for v in peak_splits],
        'generated_pressure_return': '(14/9)*epsilon^2+O(epsilon^3)>0',
        'stretching': 'epsilon+O(epsilon^2)>0',
        'base_cost_J1': '2sqrt(2)',
        'scope': 'global peak recognition and positive-time implications analytic',
    }


def finite_memory_cap():
    k, L, t = s.symbols('k L t', positive=True)
    integral = s.integrate((k-t)*t, (t, 0, L))
    integral += L*s.integrate(k-t, (t, L, k))
    zero(integral-(L*k*k/2-L*L*k/2+L**3/6),
         'complete finite-lag time triangle for L<=k')
    zero(s.integrate((k-t)*t, (t, 0, k))-k**3/6,
         'unlagged generated history triangle')
    eps = s.symbols('eps', positive=True)
    cap = 8/eps**2
    leading = (s.Rational(14, 9)*eps**2)*cap/(6*s.sqrt(2))
    leading -= (2*s.sqrt(2))/4
    zero(leading-29*s.sqrt(2)/54, 'strict unlagged peak excess coefficient')
    return {
        'physical_prefix': 'nu=1, H=1/a, delta=a^2, S=kappa/a^2, a sufficiently large',
        'unlagged_excess_a2_limit': 'kappa^2*(A_epsilon*kappa/(6sqrt(2))-J_epsilon/4)',
        'unlagged_choice': 'kappa=8/epsilon^2, epsilon sufficiently small',
        'lagged_pressure_a2_limit': 'A_epsilon/sqrt(2)*integral_0^kappa (kappa-theta)*min(theta,L) dtheta',
        'lagged_absorption_condition': 'A_epsilon*L/sqrt(2)<=J_epsilon/2',
        'intrinsic_lag': 'L=1/||U_epsilon||_infty^2<=1/5',
        'decision': 'short intrinsic memory caps this initial peak activation; its later evolving-history payment remains open',
        'exact_unpaid_renewal': '(partial_t-nu*Delta)N=DN[N]-2nu*sum_j N(partial_j u)',
        'scope': 'time coefficients checked; uniform local PDE and actual adjoint asymptotics analytic',
    }


def main():
    print(json.dumps({
        'status': 'all exact checks passed',
        'global_maximum': global_max_algebra(),
        'peak_perturbation': peak_perturbation(),
        'finite_memory': finite_memory_cap(),
        'remaining': 'original-data control of evolving recent pressure and geometry on complete histories',
        'formal_status': 'analytic tests with finite exact checks, no new Lean theorem',
    }, indent=2))


if __name__ == '__main__':
    main()
