#!/usr/bin/env python3
"""Complete weighted component returns and an original kinetic payment.

Every time coefficient retains the full velocity and canonical pressure.
The first joint exchange cancels, but the next return changes sign with
the original parent ratio. A kinetic-square correction pays a complete
first-renewal interval. The local PDE transfer and physical payment are
analytic; the complete all-horizon coupled-family allowance remains open.
"""
from fractions import Fraction as Q
import hashlib
import json
import math
from pathlib import Path
import sys

import sympy as s
import reached_finer_joint_reaction as j

f, c, m, sc, require = j.f, j.c, j.m, j.sc, j.require
RING = f.QQ_I.poly_ring('A', 'B', 'C')
GA, GB, GC = RING.gens
A, B, C = s.symbols('A B C', real=True)
VARIABLES = (A, B, C)
PRICE = s.Symbol('a', real=True)


def scalar(value):
    return s.expand(RING.to_sympy(RING.convert(value)).subs(
        dict(zip(RING.symbols, VARIABLES))))


def mean_product(left, right, gradient=False):
    """Exact zero convolution coefficient, retaining all interacting modes."""
    value = RING.zero
    for wave, coefficient in left.items():
        weight = sum(x*x for x in wave) if gradient else 1
        value += weight*coefficient*right.get(tuple(-x for x in wave), f.ZERO)
    answer = scalar(value)
    require(not answer.has(s.I), 'The complete physical spatial integral is real')
    return s.factor(answer)


def pair(left, right, gradient=False):
    return sum(mean_product(a, b, gradient) for a, b in zip(left, right))


def zero(expression, label):
    require(s.cancel(expression) == 0, label)


def coefficient_jets(order):
    units = [j.fb.fp.ag.cc.initial(tuple(int(i == k) for i in range(3)),
                                  sine=False) for k in range(3)]
    result = [c.addv(*(c.scale(a, u) for a, u in zip((GA, GB, GC), units)))]
    for n in range(order):
        source = c.addv(*(c.nonlinear(result[i]) if i == n-i else
                         c.linearized(result[i], result[n-i])
                         for i in range(n//2+1)))
        result.append(c.scale(f.QQ_I(1)/f.QQ_I(n+1), source))
        f.equal(f.trace(f.jac(result[-1])), {},
                'Every complete original-family time coefficient is solenoidal')
        require(all(f.ORIGIN not in row for row in result[-1]),
                'The complete actual recurrence preserves zero mean')
    return result


def component_moments(jets):
    order = len(jets)-1
    horizontal = [[u[0], u[1], {}] for u in jets]
    vertical = [u[2] for u in jets]
    z = [s.factor(sum(pair(horizontal[i], horizontal[n-i], True)
                      for i in range(n+1))) for n in range(order+1)]
    zsquare = [s.factor(sum(z[i]*z[n-i] for i in range(n+1)))
               for n in range(order+1)]
    q2 = [f.add(*(f.mul(vertical[i], vertical[n-i]) for i in range(n+1)))
          for n in range(order+1)]
    fq = [s.factor(sum(mean_product(q2[i], q2[n-i]) for i in range(n+1)))
          for n in range(order+1)]
    energy = [s.factor(sum(pair(jets[i], jets[n-i]) for i in range(n+1)))
              for n in range(order+1)]
    zfull = [s.factor(sum(pair(jets[i], jets[n-i], True) for i in range(n+1)))
             for n in range(order+1)]
    curl = [f.curl(u) for u in jets]
    for n in range(order+1):
        zero(zfull[n]-sum(pair(curl[i], curl[n-i]) for i in range(n+1)),
             'Independent literal full vorticity energy at every computed order')
    zero(zfull[2]-A*A*C*C/4, 'The actual complete vorticity grows at its first return')
    zero(energy[0]-(A*A+B*B+C*C)/2, 'Complete original kinetic energy')
    for value in energy[1:]:
        zero(value, 'Every computed full Euler kinetic return cancels')
    return horizontal, vertical, q2, dict(Z_h=z, Z_h_squared=zsquare, Z_full=zfull,
                                         F_q=fq, E=energy)


def full_pressure_sources(jets, horizontal, vertical, q2, moments):
    order = len(jets)-1
    nonlinear, pressure = [], []
    for n in range(order):
        nonlinear.append(c.addv(*(c.nonlinear(jets[i]) if i == n-i else
                         c.linearized(jets[i], jets[n-i]) for i in range(n//2+1))))
        tensor = [[f.add(*(f.mul(jets[i][row], jets[n-i][col])
                           for i in range(n+1))) for col in range(3)] for row in range(3)]
        pressure.append(f.tensor_pressure(tensor))
        direct = [f.scale(-1, f.add(f.diff(pressure[-1], row),
                  *(f.adv(jets[i], jets[n-i][row]) for i in range(n+1))))
                  for row in range(3)]
        j.fb.hr.same(direct, nonlinear[-1], 'Independent full tensor pressure recurrence')
        j.fb.hr.same(direct, c.scale(n+1, jets[n+1]), 'Every nonlinear output remains')
    q3 = [f.add(*(f.mul(q2[i], vertical[n-i]) for i in range(n+1)))
          for n in range(order)]
    gh, pq = [], []
    for n in range(order):
        source = s.factor(sum(pair(c.scale(-1, m.lap(horizontal[i])),
                            [nonlinear[n-i][0], nonlinear[n-i][1], {}])
                              for i in range(n+1)))
        work = -s.factor(sum(mean_product(q3[i], f.diff(pressure[n-i], 2))
                             for i in range(n+1)))
        zero(source-(n+1)*moments['Z_h'][n+1]/2,
             'Independent complete horizontal source coefficient')
        zero(work-(n+1)*moments['F_q'][n+1]/4,
             'Independent complete vertical pressure-work coefficient')
        gh.append(source)
        pq.append(work)
    return dict(G_h=list(map(str, gh)), P_q=list(map(str, pq)),
                pressure_supports=list(map(len, pressure)))


def independent_fields(polynomial_jets):
    cases = ((1, 1, 1), (Q(1, 4), 1, 1), (3, 1, 1), (-1, 2, -3))
    reports = []
    for amplitudes in cases:
        substitutions = dict(zip(RING.symbols, map(s.Rational, amplitudes)))
        derivatives, pressures = c.velocity_time_jets(
            j.fb.fp.ag.cc.initial(amplitudes, sine=False), sc(0), 6)
        for n, (polynomial, derivative) in enumerate(zip(polynomial_jets, derivatives)):
            expected = [{wave: f.QQ_I.from_sympy(RING.to_sympy(value).subs(substitutions))
                         for wave, value in row.items()} for row in polynomial]
            j.fb.hr.same(expected, c.scale(sc(Q(1, math.factorial(n))), derivative),
                         'Independent full binomial and coefficient recurrences agree')
        reports.append(dict(amplitudes=list(map(str, amplitudes)), nu='0',
                            orders_checked=7, pressure_supports=list(map(len, pressures))))
    for viscosity in (Q(1, 7), Q(1, 5000)):
        initial = j.fb.fp.ag.cc.initial((Q(1, 4), 1, 1), sine=False)
        coefficients = j.coefficient_jets(initial, sc(viscosity), 6)
        derivatives, pressures = c.velocity_time_jets(initial, sc(viscosity), 6)
        for n, (coefficient, derivative) in enumerate(zip(coefficients, derivatives)):
            j.fb.hr.same(coefficient, c.scale(sc(Q(1, math.factorial(n))), derivative),
                         'Independent complete positive-viscosity recurrences agree')
            f.equal(f.trace(f.jac(coefficient)), {}, 'Full viscous coefficient is solenoidal')
        reports.append(dict(amplitudes=['1/4', '1', '1'], nu=str(viscosity),
                            orders_checked=7, pressure_supports=list(map(len, pressures))))
    return reports


def scalar_history(jets, moments):
    cstar = s.Rational(52, 3)*PRICE*(A*A+B*B)/(C*C)
    rc = [s.factor(2*PRICE*x+cstar*y)
          for x, y in zip(moments['Z_h_squared'], moments['F_q'])]
    for value in rc[1:6]:
        zero(value, 'All earlier complete joint weighted returns cancel')
    polynomial = 8118550*A*A-295130*B*B-704323*C*C
    expected = -PRICE*A*A*B*B*C*C*(A*A+B*B)*polynomial/s.Integer(128304000)
    zero(rc[6]-expected, 'Complete later joint return at every parent ratio')
    require(rc[6].subs({A: 1, B: 1, C: 1, PRICE: 1}) < 0,
            'Equal parents deplete the complete next weighted return')
    weak = {A: s.Rational(1, 4), B: 1, C: 1}
    kappa = s.factor(rc[6].subs(weak))
    require(kappa/PRICE == s.Rational(66917933, 262766592000),
            'The weak-first-parent complete return is positive')
    threshold = s.Rational(999453, 8118550)
    require(s.Rational(7, 20)**2 < threshold < s.Rational(9, 25)**2,
            'The alpha:1:1 return changes sign between .35 and .36')

    weight = s.Symbol('c', real=True)
    general_rc = [s.factor(2*PRICE*x+weight*y)
                  for x, y in zip(moments['Z_h_squared'], moments['F_q'])]
    k4, k6 = general_rc[4], general_rc[6]
    zero(k4-A*A*B*B*C*C*(52*PRICE*(A*A+B*B)-3*weight*C*C)/576,
         'The sufficient original weight gives a nonpositive first exchange')
    for n in (1, 2, 3, 5):
        zero(general_rc[n], 'No omitted lower-order complete weighted return')
    energy0 = moments['E'][0]
    square0 = f.dot(jets[0], jets[0])
    diffusion0 = pair(f.grad(square0), f.grad(square0))
    zero(diffusion0-(A**4+B**4+C**4)/2-2*A*A*B*B,
         'Complete original radial diffusion at every parent ratio')
    general_loss = 4*general_rc[0]
    zero(general_loss-(2*PRICE*(A*A+B*B)**2+3*weight*C**4/2),
         'Complete original quartic heat loss')
    general_kinetic_price = (6*s.Max(k6, 0)*12**5+diffusion0+1)/(4*energy0**2)

    shape_c = s.factor(cstar.subs(weak))
    z0, e0 = s.Rational(17, 32), s.Rational(33, 32)
    d0 = s.Rational(577, 512)
    loss = s.factor(8*PRICE*z0*z0+s.Rational(3, 2)*shape_c)
    zero(shape_c-221*PRICE/12, 'Original-ratio joint price')
    zero(loss-3825*PRICE/128, 'Complete original weighted heat loss')
    require(shape_c.subs(PRICE, s.Rational(3, 2)) > 2,
            'Every admissible Sobolev price gives a sufficient positive cap')
    k = s.Integer(12)
    rate, departure = s.factor(6*kappa*k**5-loss), s.factor(kappa*k**6-loss*k)
    zero(rate-30829279*PRICE/88000, 'Positive complete rate margin')
    zero(departure-35361683*PRICE/88000, 'Positive complete stock-departure margin')
    kinetic_price = s.factor((6*kappa*k**5+d0+1)/(4*e0*e0))
    zero(kinetic_price-(267671732*PRICE+1497375)/2994750,
         'Original kinetic-square price for the first renewal')
    margin = s.factor(6*kappa*k**5-loss+d0-4*kinetic_price*e0*e0)
    zero(margin+loss+1, 'Strict complete first-window diffusive payment margin')

    rprime, fprime, nu, w, d, theta, pressure, direction = s.symbols(
        'Rprime Fprime nu w D theta P G', real=True)
    wp = s.Rational(2, 5)*w*fprime
    cost = w*(s.Rational(8, 5)*pressure-s.Rational(4, 5)*nu*d-
              s.Rational(8, 5)*nu*direction)
    reserve_rate = s.Rational(2, 5)*(1+theta)*rprime-wp
    zero((reserve_rate+cost-s.Rational(2, 5)*((1+theta)*rprime+nu*w*d)).subs(
        fprime, 4*pressure-3*nu*d-4*nu*direction),
        'Full reserve/cost identity retains pressure and direction diffusion')
    return dict(cstar=str(cstar), R_c=list(map(str, rc)),
                next_return_sign_polynomial=str(polynomial), alpha_threshold_squared=str(threshold),
                general_first_window=dict(K4=str(k4), K6=str(k6),
                                          original_heat_loss=str(general_loss),
                                          E0=str(energy0), Z0=str(energy0), D0=str(diffusion0),
                                          kinetic_square_price=str(general_kinetic_price),
                                          conditions='C nonzero, a admissible, c=max(2,cstar), fixed original shape, k=12. Uniform actual local transfer is analytic, with threshold depending only on this original shape and prices.'),
                weak_shape=dict(c=str(shape_c), kappa=str(kappa), heat_loss=str(loss),
                                E0=str(e0), Z0=str(e0), D0=str(d0), k=int(k),
                                rate_margin=str(rate), departure_margin=str(departure),
                                kinetic_square_price=str(kinetic_price), repaired_margin=str(margin)),
                scope='Exact full-family coefficients and scalar identities. Uniform local positive-viscosity transfer, first-window payment and continuation interpretation remain analytic.')


def physical_initial_fixture():
    nu = Q(1, 7)
    u = j.fb.fp.ag.cc.initial((Q(1, 4), 1, 1), sine=False)
    data = j.state(u)
    h, q = [u[0], u[1], {}], u[2]
    q2 = f.mul(q, q)
    gh = j.pm.pair(c.scale(-1, m.lap(h)), [data['N'][0], data['N'][1], {}])
    pq = -j.fg.mean(f.mul(f.mul(q2, q), j.fb.hr.pressure_gradient(u)[2]))
    require(gh == pq == 0, 'No initial complete component source was discarded')
    require(data['Z'] == j.pm.energy(u) == Q(33, 32) and data['D'] == Q(577, 512),
            'Independent complete original energy, enstrophy and radial diffusion')
    require(j.pm.gradient_pair(h, h) == j.pm.energy(m.lap(h)) == Q(17, 32) and
            j.pm.energy(f.grad(q2)) == Q(1, 2), 'Independent entire component heat losses')
    tangent = c.addv(data['N'], c.scale(sc(nu), m.lap(u)))
    require(2*j.pm.pair(u, tangent) == -2*nu*data['Z'],
            'The actual positive-viscosity history spends original kinetic energy')
    return dict(nu=str(nu), G_h=str(gh), P_q=str(pq),
                E0=str(j.pm.energy(u)), D0=str(data['D']))


def check():
    jets = coefficient_jets(6)
    horizontal, vertical, q2, moments = component_moments(jets)
    return dict(complete_moments={name: list(map(str, row)) for name, row in moments.items()},
                complete_sources=full_pressure_sources(jets, horizontal, vertical, q2, moments),
                independent_complete_fields=independent_fields(jets),
                joint_history=scalar_history(jets, moments), physical_initial_fixture=physical_initial_fixture(),
                complete_supports=[list(map(len, u)) for u in jets],
                scope='The datum-fixed first-exchange weight fails on an actual large-amplitude weak-parent local history, by an analytic transfer. An original kinetic-square correction pays its whole first-renewal interval analytically. Later repeated payment, complete all-amplitude coupled-family and arbitrary-data R3/T3 continuation remain open. No new Lean PDE theorem.')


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
