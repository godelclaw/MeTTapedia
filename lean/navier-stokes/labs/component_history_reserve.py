#!/usr/bin/env python3
"""A complete component-history reserve and its actual 3D renewal defect.

Full Fourier fields, pressure and nonlinear outputs are retained. The lab
guide separates exact checks from the analytic invariant-family payment,
positive-viscosity local transfer and stochastic identification. A finite
three-dimensional original-history allowance remains open.
"""
from fractions import Fraction as Q
import hashlib
import json
from pathlib import Path
import sys

import sympy as s
import joint_quartic_vorticity as jq
import reached_finer_joint_reaction as j

f, c, m, pm, fg, sc, require = j.f, j.c, j.m, j.pm, j.fg, j.sc, j.require


def wave(k, sine=False):
    coefficient = -f.II/2 if sine else f.QQ_I(1)/2
    return {k: coefficient, tuple(-x for x in k):
            -coefficient if sine else coefficient}


def chart_datum(delta):
    psi = f.add(wave((1, 0, 0)), wave((0, 1, 0)),
                wave((1, 1, 0), True))
    q = f.add(wave((1, 0, 0)), f.scale(delta-1, wave((1, 1, 0))),
              f.scale(f.QQ_I(1)/4, wave((2, 1, 0), True)))
    return [f.diff(psi, 1), f.scale(-1, f.diff(psi, 0)),
            f.scale(f.QQ_I(1)/10, q)]


def dilated(u, n):
    return [{tuple(n*x for x in k): value for k, value in row.items()}
            for row in u]


def component_balances():
    nu = Q(1, 7)
    base = j.fb.fp.ag.cc.initial((3, 1, 1), sine=False)
    coefficients = j.coefficient_jets(base, sc(nu), 2)
    complete = c.addv(base, c.scale(sc(Q(1, 3)), coefficients[1]),
                     c.scale(sc(Q(1, 7)), coefficients[2]))
    fixtures = [('invariant-2.5D', dilated(chart_datum(sc(Q(1, 100))), 3)),
                ('complete-3D-datum', complete)]
    reports = []
    for label, u in fixtures:
        nonlinear = c.nonlinear(u)
        tangent = c.addv(c.scale(sc(nu), m.lap(u)), nonlinear)
        h, ht = [u[0], u[1], {}], [tangent[0], tangent[1], {}]
        q, qt = u[2], tangent[2]
        q2, q3 = f.mul(q, q), f.mul(f.mul(q, q), q)
        z, loss = pm.gradient_pair(h, h), pm.energy(m.lap(h))
        dq = pm.energy(f.grad(q2))
        gh = pm.pair(c.scale(-1, m.lap(h)),
                     [nonlinear[0], nonlinear[1], {}])
        pq = -fg.mean(f.mul(q3, j.fb.hr.pressure_gradient(u)[2]))
        zp, fqp = 2*pm.gradient_pair(h, ht), 4*fg.mean(f.mul(q3, qt))
        require(zp == 2*gh-2*nu*loss,
                'Full horizontal order-one equation retains actual pressure')
        require(fqp == 4*pq-3*nu*dq,
                'Full vertical fourth-moment equation retains actual pressure')
        f.equal(f.trace(f.jac(u)), {}, 'The complete datum is incompressible')
        if label == 'invariant-2.5D':
            require(gh == pq == 0, 'Both full renewal sources vanish in the invariant class')
            omega = f.add(f.diff(u[1], 0), f.scale(-1, f.diff(u[0], 1)))
            omega_t = f.add(f.diff(tangent[1], 0),
                            f.scale(-1, f.diff(tangent[0], 1)))
            for scalar, rate in ((q, qt), (omega, omega_t)):
                f.equal(f.add(rate, f.dot(u, f.grad(scalar)),
                              f.scale(-sc(nu), m.lap([scalar, {}, {}])[0])), {},
                        'Actual vertical velocity and horizontal vorticity share passive diffusion')
        else:
            require(any(k[2] != 0 for row in u for k in row),
                    'The identity fixture is genuinely three-dimensional')
            require(gh != 0 and pq != 0,
                    'Both complete nonzero three-dimensional sources remain')
        reports.append(dict(label=label, nu=str(nu), Z_h=str(z),
                            horizontal_source=str(gh), vertical_pressure_work=str(pq),
                            support=list(map(len, u))))
    require(reports[1]['horizontal_source'] == '84409/2823576' and
            reports[1]['vertical_pressure_work'] == '-4860354629/1735527929856',
            'Independent full component fixtures agree with the exact calibration')
    return dict(fixtures=reports,
                scope='Full smooth datum identities; the 3D polynomial fixture is not claimed as a reached later state.')


def scalar_reserve():
    a, z, loss, fq, dq, d, p, g, nu, w, theta, gh, pq = s.symbols(
        'a Z L Fq Dq D P G nu w theta Gh Pq', real=True)
    zp, fqp = 2*gh-2*nu*loss, 4*pq-3*nu*dq
    fp = 4*p-3*nu*d-4*nu*g
    cap_rate = 4*a*z*zp+2*fqp
    rd_rate = 4*a*z*zp+s.Rational(2, 3)*fqp
    wp = s.Rational(2, 5)*w*fp
    cost = w*(s.Rational(8, 5)*p-s.Rational(4, 5)*nu*d-
              s.Rational(8, 5)*nu*g)
    r3_rate = s.Rational(2, 5)*theta*cap_rate-wp+s.Rational(2, 5)*rd_rate
    defect = (s.Rational(16, 5)*a*z*(1+theta)*gh+
              s.Rational(16, 15)*(1+3*theta)*pq-
              s.Rational(16, 5)*nu*theta*a*z*loss-
              s.Rational(12, 5)*nu*theta*dq)
    slack = s.Rational(2, 5)*nu*(8*a*z*loss+2*dq-w*d)
    require(s.expand(defect-r3_rate-cost-slack) == 0,
            'Full dynamic-cap defect has exactly the stated favorable slack')
    require(s.expand(r3_rate+cost-
                     s.Rational(2, 5)*(theta*cap_rate+rd_rate+nu*w*d)) == 0,
            'Exact full payment defect retains all evolving-cap and component rates')
    invariant_rate = (-wp+s.Rational(2, 5)*rd_rate+cost).subs({gh: 0, pq: 0})
    require(s.expand(invariant_rate+slack) == 0,
            'The fixed original-cap reserve pays the entire invariant-class cost')
    require(s.Rational(3, 8)/s.Rational(1, 2)**2 == s.Rational(3, 2),
            'The scalar cosine forces every admissible Sobolev price a>=3/2')
    k = 3
    rd_margin = s.factor(k**3*(52*a-1)/72-(8*a+1))
    cap_margin = s.factor(k**3*(52*a-3)/72-(8*a+3))
    require(s.cancel(rd_margin-(92*a-11)/8) == 0 and
            s.cancel(cap_margin-(92*a-33)/8) == 0,
            'Complete positive-viscosity local margins')
    require(rd_margin.subs(a, s.Rational(3, 2)) > 0 and
            cap_margin.subs(a, s.Rational(3, 2)) > 0,
            'Both margins are positive at and above the necessary Sobolev threshold')
    return dict(defect=str(defect), slack=str(slack),
                exact_rate_identity='R3prime+a_dir^u=(2/5)(theta*Cprime+RDprime+nu*w*D)',
                invariant_payment='R_Gprime+a_dir^u=-(2nu/5)(8a*Zh*Lh+2Dq-w*D)<=0',
                local_transfer=dict(k=k, RD_margin=str(rd_margin), cap_margin=str(cap_margin),
                                    scaling='epsilon=nu/lambda, tau=3epsilon^(1/3), t=3nu^(1/3)lambda^(-4/3)'),
                scope='Scalar identities and positive margins. Sobolev comparison, full physical history payment and local PDE transfer are analytic.')


def coupled_family():
    coefficients = jq.coefficient_jets(4)
    h = [[u[0], u[1], {}] for u in coefficients]
    q = [u[2] for u in coefficients]
    z = [s.factor(sum(jq.pair(h[i], h[n-i], True) for i in range(n+1)))
         for n in range(5)]
    q2 = [f.add(*(f.mul(q[i], q[n-i]) for i in range(n+1))) for n in range(5)]
    fq = [jq.mean(f.add(*(f.mul(q2[i], q2[n-i]) for i in range(n+1))))
          for n in range(5)]
    loss = [sum(jq.pair(m.lap(h[i]), m.lap(h[n-i])) for i in range(n+1))
            for n in range(4)]
    dq = [sum(jq.pair(f.grad(q2[i]), f.grad(q2[n-i])) for i in range(n+1))
          for n in range(4)]
    nonlinear = [c.addv(*(c.nonlinear(coefficients[i]) if i == n-i else
                         c.linearized(coefficients[i], coefficients[n-i])
                         for i in range(n//2+1))) for n in range(4)]
    pressure = [f.add(*(j.fb.hr.pressure_gradient(coefficients[i])[2] if i == n-i else
                       m.pressure_variation(coefficients[i], coefficients[n-i])[2]
                       for i in range(n//2+1))) for n in range(4)]
    q3 = [f.add(*(f.mul(q2[i], q[n-i]) for i in range(n+1))) for n in range(4)]
    gh, pq = [], []
    for n in range(4):
        j.fb.hr.same(nonlinear[n], c.addv(c.scale(n+1, coefficients[n+1]),
                      c.scale(-jq.GNU, m.lap(coefficients[n]))),
                     'Complete actual recurrence retains every pressure output')
        source = s.factor(sum(jq.pair(c.scale(-1, m.lap(h[i])),
                      [nonlinear[n-i][0], nonlinear[n-i][1], {}]) for i in range(n+1)))
        work = -jq.mean(f.add(*(f.mul(q3[i], pressure[n-i]) for i in range(n+1))))
        jq.zero(source-((n+1)*z[n+1]/2+jq.NU*loss[n]),
                'Independent full horizontal-source coefficient')
        jq.zero(work-((n+1)*fq[n+1]/4+3*jq.NU*dq[n]/4),
                'Independent full vertical-pressure coefficient')
        gh.append(source)
        pq.append(work)
    A, B, C, NU = jq.VARIABLES
    expected_gh = s.Rational(13, 144)*A*A*B*B*C*C
    expected_pq = -A*A*B*B*C**4/192
    for row, expected in ((gh, expected_gh), (pq, expected_pq)):
        for value in row[:3]:
            jq.zero(value.subs(NU, 0), 'No earlier complete nonlinear component return')
        jq.zero(row[3].subs(NU, 0)-expected, 'Uniform complete first component exchange')
    jq.zero(z[4].subs(NU, 0)-13*A*A*B*B*C*C/288,
            'Uniform horizontal gradient stock gain')
    jq.zero(fq[4].subs(NU, 0)+A*A*B*B*C**4/192,
            'Uniform vertical fourth-moment depletion')
    price = s.Symbol('a', real=True)
    rd3 = s.factor(8*price*z[0]*expected_gh+s.Rational(8, 3)*expected_pq)
    cap3 = s.factor(8*price*z[0]*expected_gh+8*expected_pq)
    jq.zero(rd3-A*A*B*B*C*C*(26*price*(A*A+B*B)-C*C)/72,
            'Complete uniform diffusion-stock feedback coefficient')
    jq.zero(cap3-A*A*B*B*C*C*(26*price*(A*A+B*B)-3*C*C)/72,
            'Complete uniform evolving-cap feedback coefficient')
    jq.zero(loss[0]-(A*A+B*B)/2, 'Entire original horizontal heat loss')
    jq.zero(dq[0]-C**4/2, 'Entire original vertical heat loss')
    fixtures = jq.independent_derivative_jets(coefficients)
    return dict(complete_coefficients={key: list(map(str, row))
                                      for key, row in dict(Z_h=z, F_q=fq, G_h=gh, P_q=pq).items()},
                first_euler_exchange=dict(G_h=str(expected_gh), P_q=str(expected_pq),
                                          RD_rate=str(rd3), cap_rate=str(cap3)),
                complete_supports=[list(map(len, u)) for u in coefficients],
                independent_derivative_fixtures=fixtures,
                scope='Full original-family coefficients precede all component observations. The positive-viscosity actual-history transfer is analytic; finite original renewal payment remains open.')


def chart_crossing():
    ring = f.QQ_I.poly_ring('delta')
    delta_gen = ring.gens[0]
    delta = s.Symbol('delta', real=True)

    def mean(field):
        value = s.expand(ring.to_sympy(ring.convert(field.get(f.ORIGIN, f.ZERO))).subs(
            ring.symbols[0], delta))
        require(not value.has(s.I), 'The full chart moment is real')
        return s.factor(value)

    def pair(u, v, gradient=False):
        if gradient:
            return sum(mean(f.dot([f.diff(a, k) for a in u],
                                  [f.diff(a, k) for a in v])) for k in range(3))
        return mean(f.dot(u, v))

    u = dilated(chart_datum(delta_gen), 3)
    nonlinear = c.nonlinear(u)
    tangent = c.addv(m.lap(u), nonlinear)
    z = pair(u, u, True)
    p = -pair(m.cubic_velocity(u), j.fb.hr.pressure_gradient(u))
    g = pair(c.scale(-1, m.lap(u)), nonlinear)
    curl = f.curl(u)
    require(s.cancel(pair(curl, curl)-z) == 0, 'Independent literal full vorticity energy')
    literal = mean(f.add(*(f.mul(f.mul(curl[i], curl[k]), f.diff(u[i], k))
                          for i in range(3) for k in range(3))))
    require(s.cancel(literal-g) == 0, 'Independent literal complete stretching')
    gp = pair(c.scale(-1, m.lap(tangent)), nonlinear)+pair(
        c.scale(-1, m.lap(u)), c.linearized(u, tangent))
    gp = s.factor(gp)
    require(s.cancel(g-27*delta/400) == 0 and
            s.cancel(p-3*(46*delta-45)/8000) == 0,
            'Full chart boundary pressure and stretching law')
    require(s.cancel(gp-81*(32*delta**2-260*delta-101)/6400) == 0,
            'Actual forward crossing retains positive viscosity and nonlinearity')
    require(s.cancel(2*pair(u, tangent)+2*z) == 0,
            'Unforced kinetic energy decreases at prescribed viscosity one')
    finer, _, _ = j.fb.fp.geometry()
    for point in (Q(0), Q(1, 100), Q(-1, 100)):
        v = dilated(chart_datum(sc(point)), 3)
        j.fb.hr.same(finer(v), v, 'All retained parents are absent')
        j.fb.hr.same(finer(c.nonlinear(v)), c.nonlinear(v),
                     'Every full nonlinear output remains on the higher subgroup')
        values = j.state(v)
        substitution = s.Rational(point.numerator, point.denominator)
        require(values['P'] == p.subs(delta, substitution) and
                values['g'] == g.subs(delta, substitution),
                'Independent rational fixtures identify the full chart law')
    require(all(k[2] == 0 and all(x % 3 == 0 for x in k) for row in u for k in row),
            'The complete datum belongs to the invariant higher 2.5D subgroup')
    f.equal(f.trace(f.jac(u)), {}, 'The full chart datum is incompressible')
    return dict(P=str(p), g=str(g), gprime=str(gp), Z=str(z),
                forward_crossing_first_coefficient='16/303',
                datum_support=list(map(len, u)), tangent_support=list(map(len, tangent)),
                scope='Exact full NS initial data and derivatives. The actual forward small-delta crossing follows analytically by common local existence and continuity; it is an observer pole, not fluid blowup.')


def check():
    return dict(component_balances=component_balances(), scalar_reserve=scalar_reserve(),
                original_coupled_family=coupled_family(), chart_crossing=chart_crossing(),
                scope='Exact field and scalar checks support analytic physical payments and local transfers. The invariant 2.5D family is paid; the direct 3D monotone-payment extension fails. Complete coupled-family and arbitrary-data R3/T3 renewal payment remain open. No new Lean PDE certificate.')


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
