#!/usr/bin/env python3
"""Complete joint quartic/vorticity returns of the coupled NS family.

Reuses the existing full Fourier operations and actual NS recurrences.
The coefficient fixed by the original geometry cancels the first exchange,
but every nondegenerate parent ratio has a positive complete next return.
README.md gives the actual positive-viscosity local-history argument.
Neither a complete original-history payment nor blowup is established.
"""
import hashlib
import json
import math
from pathlib import Path
import sys

import sympy as s
import coupled_caloric_return as cc
import convex_parent_return as c
import pressure_history_source as f

require = c.require
RING = f.QQ_I.poly_ring('A', 'B', 'C', 'nu')
GA, GB, GC, GNU = RING.gens
A, B, C, NU = s.symbols('A B C nu', real=True)
VARIABLES = (A, B, C, NU)
TOTAL = A*A+B*B+C*C


def scalar(coefficient):
    return s.expand(RING.to_sympy(RING.convert(coefficient)).subs(
        dict(zip(RING.symbols, VARIABLES))))


def mean(field):
    value = scalar(field.get(f.ORIGIN, f.ZERO))
    require(not value.has(s.I), 'Real complete physical moment polynomial')
    return s.factor(value)


def pair(u, v, gradient=False):
    if gradient:
        return sum(mean(f.dot([f.diff(a, j) for a in u],
                              [f.diff(a, j) for a in v])) for j in range(3))
    return mean(f.dot(u, v))


def zero(expression, label):
    require(s.cancel(expression) == 0, label)


def coefficient_jets(order):
    """Entire time coefficients; there is no spatial support projection."""
    units = [cc.initial(tuple(int(i == j) for i in range(3)), sine=False)
             for j in range(3)]
    result = [c.addv(*(c.scale(a, u) for a, u in zip((GA, GB, GC), units)))]
    for degree in range(order):
        source = c.scale(GNU, [f.lap(a) for a in result[degree]])
        for i in range(degree//2+1):
            j = degree-i
            term = (c.nonlinear(result[i]) if i == j else
                    c.linearized(result[i], result[j]))
            source = c.addv(source, term)
        next_field = c.scale(f.QQ_I(1)/f.QQ_I(degree+1), source)
        f.equal(f.trace(f.jac(next_field)), {}, 'Complete actual jet is incompressible')
        require(all(f.ORIGIN not in row for row in next_field),
                'Complete actual jet preserves zero mean')
        result.append(next_field)
    return result


def moments(jets, order):
    speed = [f.add(*(f.dot(jets[i], jets[n-i]) for i in range(n+1)))
             for n in range(order+1)]
    fourth = [mean(f.add(*(f.mul(speed[i], speed[n-i]) for i in range(n+1))))
              for n in range(order+1)]
    curl = [f.curl(u) for u in jets]
    enstrophy = [s.factor(sum(pair(jets[i], jets[n-i], True) for i in range(n+1)))
                 for n in range(order+1)]
    for n in range(order+1):
        zero(enstrophy[n]-sum(pair(curl[i], curl[n-i]) for i in range(n+1)),
             'Independent literal curl energy equals the complete gradient energy')
    energy = [s.factor(sum(pair(jets[i], jets[n-i]) for i in range(n+1)))
              for n in range(order+1)]
    enstrophy_square = [s.factor(sum(enstrophy[i]*enstrophy[n-i] for i in range(n+1)))
                       for n in range(order+1)]
    numerator = [s.factor(TOTAL*fourth[n]+s.Rational(2, 3)*B*B*enstrophy_square[n])
                 for n in range(order+1)]
    return dict(F=fourth, Z=enstrophy, E=energy,
                Zsquare=enstrophy_square, R_numerator=numerator)


def independent_derivative_jets(polynomial_jets):
    """Compare entire fields with the existing binomial derivative recurrence."""
    cases = [((3, 1, 1), s.Rational(1, 5000)),
             ((1, 1, 1), s.Rational(2, 7)),
             ((1, 2, -3), s.Rational(1, 5)),
             ((2, 0, 3), s.Rational(1, 4)),
             ((-3, -1, -1), s.Rational(1, 5000))]
    reports = []
    for amplitudes, viscosity in cases:
        substitutions = dict(zip(RING.symbols, (*amplitudes, viscosity)))
        exact, pressures = c.velocity_time_jets(
            cc.initial(amplitudes, sine=False), f.QQ_I.from_sympy(viscosity), 4)
        for n, (expected, derivative) in enumerate(zip(polynomial_jets, exact)):
            evaluated = [{k: f.QQ_I.from_sympy(RING.to_sympy(a).subs(substitutions))
                          for k, a in row.items()} for row in expected]
            for a, b in zip(evaluated, c.scale(f.QQ_I(1)/math.factorial(n), derivative)):
                f.equal(a, b, 'Independent full derivative and coefficient recurrences agree')
        reports.append(dict(amplitudes=amplitudes, nu=str(viscosity),
                            derivative_supports=[list(map(len, u)) for u in exact],
                            pressure_supports=list(map(len, pressures)), orders_checked=5))
    return reports


def check():
    jets = coefficient_jets(4)
    actual = moments(jets, 4)
    euler = {k: [s.factor(a.subs(NU, 0)) for a in row] for k, row in actual.items()}
    zero(actual['E'][0]-TOTAL/2, 'Complete initial kinetic energy')
    for n in range(4):
        zero((n+1)*actual['E'][n+1]+2*NU*actual['Z'][n],
             'Complete unforced kinetic dissipation at every computed order')
    zero(euler['F'][2]+A*A*B*B*C*C/6, 'Uniform full first quartic pressure return')
    zero(euler['Z'][2]-A*A*C*C/4, 'Uniform full first vorticity return')
    for n in (1, 2, 3):
        zero(euler['R_numerator'][n], 'The original fixed joint correction cancels the first exchange')
    polynomial = (475*A**4+836*A*A*B*B+1181*A*A*C*C+
                  361*B**4+527*B*B*C*C+166*C**4)
    k4 = A*A*B*B*C*C*polynomial/(12960*TOTAL)
    zero(euler['R_numerator'][4]-TOTAL*k4,
         'Complete next joint return at every parent ratio')
    require(all(a > 0 and all(i % 2 == 0 for i in powers)
                for powers, a in s.Poly(polynomial, A, B, C).terms()),
            'The next-return numerator is positive at every nondegenerate ratio')
    heat = [s.factor(actual['R_numerator'][0]*(-4*NU)**n/s.factorial(n))
            for n in range(5)]
    departure = [s.factor(a-b) for a, b in zip(actual['R_numerator'], heat)]
    for n in (0, 1, 2):
        zero(departure[n], 'Joint first exchange matches its full heat forecast')
    k3 = A*A*C*C*(3*A*A+10*B*B+9*C*C)/36
    k42 = A*A*C*C*(4860*A**4+24660*A*A*B*B+22680*A*A*C*C+
                  19800*B**4+37620*B*B*C*C+17820*C**4)/(12960*TOTAL)
    zero(departure[3]+NU*TOTAL*k3, 'Positive-viscosity complete first departure depletes')
    zero(departure[4]-TOTAL*(k4+NU*NU*k42), 'Complete next viscous departure')
    original = {A: 3, B: 1, C: 1}
    r0 = (actual['R_numerator'][0]/TOTAL).subs(original)
    original_k4 = k4.subs(original)
    require(r0 == s.Rational(1235, 24) and original_k4 == s.Rational(28841, 7920),
            'Exact original benchmark joint stock and next return')
    leading = s.factor(5**4*original_k4-4*5*r0)
    require(leading == s.Rational(1974925, 1584) > 0,
            'The original ratio has a strict positive-viscosity local rebound coefficient')
    fixtures = independent_derivative_jets(jets)
    return dict(
        complete_moments={k: list(map(str, row)) for k, row in actual.items()},
        euler_moments={k: list(map(str, row)) for k, row in euler.items()},
        caloric_departure_numerator=list(map(str, departure)),
        complete_supports=[list(map(len, u)) for u in jets],
        beta='2B^2/[3(A^2+B^2+C^2)], fixed from the original datum',
        joint_fourth_return=str(k4), first_viscous_departure=str(-NU*k3),
        second_viscous_departure=str(k4+NU*NU*k42),
        original_ratio=dict(amplitudes=[3, 1, 1], beta='2/33', R0=str(r0),
                            K4=str(original_k4), k=5, rebound_coefficient=str(leading)),
        independent_fixtures=fixtures, reused_initial_identification=cc.pressure_identity(),
        physical_interpretation={
            'stock': 'R_beta=||u||4^4+beta||curl u||2^4, on the whole actual fluid',
            'first_departure': 'R(t)<R(0)exp(-4nu t) on some actual short interval when AC!=0',
            'later_rebound': 'For each nu>0 and fixed ABC!=0 ratio, sufficiently large finite common amplitude has an actual local prefix with R>R(0)',
            'scaling': 'epsilon=nu/a, tau=a*t; tau=k*epsilon^(1/3), t=k*nu^(1/3)*a^(-4/3)',
            'energy': 'Total kinetic energy still decreases; no force or reserve reset is applied'},
        scope='Exact complete parameter-uniform local jets. Uniform local remainder and positive-viscosity history transfer are analytic, not new Lean certificates. Monotonicity of this fixed stock fails; finite original-data history payment and arbitrary-data regularity remain open.')


if __name__ == '__main__':
    report = check()
    source = Path(__file__).resolve()
    report['source_sha256'] = hashlib.sha256(source.read_bytes()).hexdigest()
    dependencies = {}
    for module in tuple(sys.modules.values()):
        name = getattr(module, '__file__', None)
        if name:
            path = Path(name).resolve()
            if path.parent == source.parent and path != source:
                dependencies[path.name] = hashlib.sha256(path.read_bytes()).hexdigest()
    report['dependencies_sha256'] = dict(sorted(dependencies.items()))
    print(json.dumps(report, indent=2))
