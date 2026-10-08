#!/usr/bin/env python3
"""Complete joint velocity exchange and a carried cumulative pressure clock.

Exact family coefficients retain every generated Fourier mode and canonical
pressure. A symbolic viscosity identity identifies initial depletion on actual
local NS histories. The carried-clock fixture checks the cumulative payment
calculus; it is not an NS solution or the open uniform history estimate.
"""
import argparse
from fractions import Fraction as Q
import hashlib
import json
from pathlib import Path

import sympy as s
import convex_joint_receiver as cj
import direct_joint_pressure_payment as pay

w, f, c = cj.w, cj.f, cj.c
A, B, C = w.A, w.B, w.C
beta = s.symbols('beta', nonnegative=True)


def family_coefficients():
    jets = w.coefficient_jets(4)
    square = [f.add(*(f.dot(jets[i], jets[n-i]) for i in range(n+1)))
              for n in range(5)]
    F = [s.factor(sum(w.mean_product(square[i], square[n-i])
                      for i in range(n+1))) for n in range(5)]
    plus = cj.fourth_coefficients([f.add(u[0], u[2]) for u in jets])
    minus = cj.fourth_coefficients([f.add(u[0], f.scale(-1, u[2])) for u in jets])
    for a, b in zip(plus, minus):
        w.zero(a-b, 'Both complete shared receiver orientations agree')
    R = [s.factor(a+beta*b) for a, b in zip(F, plus)]
    product = A*A*B*B*C*C
    targets = {
        1: 0, 2: -product/6, 3: 0,
        4: product*(475*A*A+121*B*B+166*C*C)/12960,
    }
    for n, target in targets.items():
        w.zero(F[n]-target, 'The full velocity quartic retains its complete exchange')
    w.zero(R[2]+(1+3*beta)*product/6,
           'The first joint exchange depletes at every nondegenerate original ratio')
    w.zero(R[4]-product*((475+1470*beta)*A*A+(121-222*beta)*B*B
                        +(166-177*beta)*C*C)/12960,
           'The complete fourth coefficient retains changing receiver geometry')

    # Check the physical source independently of differentiating its moment.
    pressure = []
    for n in range(4):
        tensor = [[f.add(*(f.mul(jets[i][row], jets[n-i][col])
                           for i in range(n+1)))
                   for col in range(3)] for row in range(3)]
        pressure.append(f.tensor_pressure(tensor))
    cubes = [c.addv(*(w.j.fg.times(square[i], jets[n-i])
                     for i in range(n+1))) for n in range(4)]
    P = [s.factor(-sum(w.pair(cubes[i], f.grad(pressure[n-i]))
                       for i in range(n+1))) for n in range(4)]
    for n, value in enumerate(P):
        w.zero(value-(n+1)*F[n+1]/4,
               'Independent canonical pressure identifies each complete quartic coefficient')
    w.zero(R[4].subs({A: 1, B: 1, C: 1})-(1071*beta+762)/12960,
           'The next equal-parent coefficient is positive at every nonnegative weight')
    return dict(full_F=list(map(str, F)), shared_Fmix=list(map(str, plus)),
                joint_R=list(map(str, R)), full_pressure_work=list(map(str, P)),
                velocity_supports=[list(map(len, v)) for v in jets])


def symbolic_viscosity():
    """Check arbitrary real amplitudes and viscosity in one polynomial ring."""
    ring = f.QQ_I.poly_ring('A', 'B', 'C', 'nu')
    a, b, c0, nu = ring.gens
    symbols = (A, B, C, s.symbols('nu', real=True))
    substitutions = dict(zip(ring.symbols, symbols))
    units = [w.j.fb.fp.ag.cc.initial(tuple(int(i == k) for i in range(3)),
                                   sine=False) for k in range(3)]
    initial = c.addv(*(c.scale(amplitude, u)
                      for amplitude, u in zip((a, b, c0), units)))
    jets = w.j.coefficient_jets(initial, nu, 2)

    def mean_product(left, right):
        value = ring.zero
        for wave, coefficient in left.items():
            value += coefficient*right.get(tuple(-x for x in wave), f.ZERO)
        result = s.expand(ring.to_sympy(value).subs(substitutions))
        cj.require(not result.has(s.I), 'The full symbolic spatial integral is real')
        return s.factor(result)

    def fourth(fields):
        square = [f.add(*(f.mul(fields[i], fields[n-i]) for i in range(n+1)))
                  for n in range(3)]
        return [s.factor(sum(mean_product(square[i], square[n-i])
                             for i in range(n+1))) for n in range(3)]

    square = [f.add(*(f.dot(jets[i], jets[n-i]) for i in range(n+1)))
              for n in range(3)]
    F = [s.factor(sum(mean_product(square[i], square[n-i])
                      for i in range(n+1))) for n in range(3)]
    plus = fourth([f.add(u[0], u[2]) for u in jets])
    minus = fourth([f.add(u[0], f.scale(-1, u[2])) for u in jets])
    for left, right in zip(plus, minus):
        w.zero(left-right, 'The full viscous receiver orientations agree at each order')
    R = [s.factor(x+beta*y) for x, y in zip(F, plus)]
    viscosity = symbols[-1]
    w.zero(R[1]+4*viscosity*R[0], 'Full symbolic viscous first coefficient')
    w.zero(R[2]-8*viscosity**2*R[0]+(1+3*beta)*A*A*B*B*C*C/6,
           'Full symbolic viscosity separates heat decay from nonlinear geometric depletion')
    for u in jets:
        f.equal(f.trace(f.jac(u)), {}, 'Every full symbolic viscous coefficient is solenoidal')
        cj.require(all(f.ORIGIN not in row for row in u),
                   'The full symbolic viscous recurrence preserves zero mean')
    return dict(coefficients=list(map(str, R)),
                heat_relative_second=str(s.factor(R[2]-8*viscosity**2*R[0])),
                scope='Polynomial identity for arbitrary amplitudes and viscosity; actual local transfer is analytic')


def independent_viscous_fields():
    reports = []
    for amps, nu in [((1, 1, 1), Q(1, 500)), ((3, 1, 1), Q(1, 5000)),
                     ((Q(1, 4), 2, 3), Q(2, 7)),
                     ((-1, 2, -3), Q(1, 7)), ((1, 0, 2), Q(1, 3))]:
        initial = w.j.fb.fp.ag.cc.initial(amps, sine=False)
        derivatives, _ = c.velocity_time_jets(initial, cj.sc(nu), 2)
        jets = [derivatives[0], derivatives[1],
                c.scale(cj.sc(Q(1, 2)), derivatives[2])]
        square = [f.add(*(f.dot(jets[i], jets[n-i]) for i in range(n+1)))
                  for n in range(3)]
        F = [s.Rational(str(sum(w.j.fg.mean(f.mul(square[i], square[n-i]))
                                for i in range(n+1)))) for n in range(3)]
        plus = cj.fourth_coefficients([f.add(u[0], u[2]) for u in jets])
        actual = [s.factor(x+beta*y) for x, y in zip(F, plus)]
        a, b, c0 = map(s.Rational, amps)
        r0 = ((3*a**4+12*a*a*b*b+4*a*a*c0*c0+3*b**4+4*b*b*c0*c0+3*c0**4)
              +3*beta*(a**4+4*a*a*b*b+4*a*a*c0*c0+b**4+4*b*b*c0*c0+c0**4))/8
        w.zero(actual[0]-r0, 'Independent original joint moment')
        w.zero(actual[1]+4*nu*r0, 'Independent full viscous first coefficient')
        w.zero(actual[2]-8*nu*nu*r0+(1+3*beta)*a*a*b*b*c0*c0/6,
               'Independent derivative recurrence retains the full viscous second coefficient')
        reports.append(dict(amplitudes=list(map(str, amps)), nu=str(nu),
                            coefficients=list(map(str, actual))))
    return reports


def primitive(coefficients, h):
    """Exact physical integral from the left seam of a centered interval."""
    result = [(Q(0), Q(0)) for _ in range(len(coefficients)+1)]
    for i, interval in enumerate(coefficients):
        value = pay.scale(interval, h/Q(2*(i+1)))
        result[i+1] = pay.plus(result[i+1], value)
        result[0] = pay.plus(result[0], pay.scale(value, -Q(-1)**(i+1)))
    return result


def cumulative(R, D, h, nu, previous_diffusion, original_R):
    integral = primitive(D, h)
    result = []
    for i in range(max(len(R), len(integral))):
        value = R[i] if i < len(R) else (Q(0), Q(0))
        value = pay.plus(value, pay.scale(integral[i] if i < len(integral)
                                         else (Q(0), Q(0)), nu))
        if i == 0:
            offset = nu*previous_diffusion-original_R
            value = pay.plus(value, (offset, offset))
        result.append(pay.compact(value))
    return result


def clock_fixture():
    from pressure_polynomial_enclosure import polynomial_upper

    def exact(*args):
        return [(Q(v), Q(v)) for v in args]

    # R(t)=10-2t+t^2, D=1: a scalar calibration, not an NS flow.
    first = exact(Q(37, 4), Q(-1, 2), Q(1, 4))
    second = exact(Q(145, 16), Q(1, 8), Q(1, 16))
    D = exact(1)
    c1 = cumulative(first, D, Q(1), Q(1, 4), Q(0), Q(10))
    c2 = cumulative(second, D, Q(1, 2), Q(1, 4), Q(1), Q(10))
    reset = cumulative(second, D, Q(1, 2), Q(1, 4), Q(0), Q(9))
    cj.require(c1 == exact(Q(-5, 8), Q(-3, 8), Q(1, 4))
               and c2 == exact(Q(-5, 8), Q(3, 16), Q(1, 16)),
               'Independent original-clock cumulative coefficients')
    cj.require(polynomial_upper(c1) == 0 and polynomial_upper(c2) == Q(-3, 8),
               'Every original prefix retains depletion credit through renewal')
    cj.require(polynomial_upper(reset) == Q(3, 8),
               'Resetting the original clock discards the depletion credit')
    cj.require(pay.evaluate(first, Q(1)) == pay.evaluate(second, Q(-1)),
               'Both intervals share one exact compatible stock seam')
    cj.require(pay.plus(pay.integrate(D, Q(1)), pay.integrate(D, Q(1, 2)))
               == (Q(3, 2), Q(3, 2)), 'The diffusion clock composes additively')
    return dict(carried_upper='-3/8', reset_upper='3/8',
                scope='Independent scalar calibration, not a constructed NS solution')


def checks():
    result = dict(status='Complete joint-family exchange and cumulative-clock checks passed',
                  family=family_coefficients(), symbolic_viscosity=symbolic_viscosity(),
                  independent_viscous_fields=independent_viscous_fields(),
                  carried_clock=clock_fixture(),
                  scope='Exact full-field identities and analytic local NS transfer; uniform transient payment remains open')
    result['source_sha256'] = hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
    result['dependencies_sha256'] = cj.dependencies()
    return result


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--out')
    args = parser.parse_args()
    result = checks()
    if args.out:
        Path(args.out).write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps({key: value for key, value in result.items()
                      if key != 'dependencies_sha256'}, indent=2))
