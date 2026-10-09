#!/usr/bin/env python3
"""Signed pressure-rate corrections along complete unforced NS histories.

Every Fourier output and both parent legs are retained. Exact identities
support the analytic local comparisons in README.md; they are not a Lean
PDE certificate, a complete Bellman payment or full-family regularity.
"""
import argparse
from fractions import Fraction as Q
import hashlib
import json
from pathlib import Path
import sys

import sympy as sym
import bernoulli_source_evolution as se

br, f, r, rc, sp = se.br, se.f, se.r, se.rc, se.sp
add, inner = br.vector_add, br.inner
require = br.require


def scale(c, w):
    return [f.scale(c, row) for row in w]


def scalar_pair(a, b):
    return sp.pair(a, b)


def rate_state(w):
    square = f.dot(w, w)
    pressure = r.pressure(w)
    b = f.add(pressure, f.scale(Q(1, 2), square))
    nonlinear = rc.bilinear(w, w)
    q = sp.old.pressure_cross(w, nonlinear)
    F = scalar_pair(square, square)
    J = F/4+3*scalar_pair(b, b)
    return square, b, nonlinear, q, F, J


def rate_variation(w, h, nonlinear):
    return f.add(sp.old.pressure_cross(h, nonlinear),
                 sp.old.pressure_cross(w, rc.linear(w, h)))


def stock_variation(w, h, b, c, alpha, nonlinear):
    ds = f.scale(2, f.dot(w, h))
    db = f.add(sp.old.pressure_cross(w, h), f.dot(w, h))
    dq = rate_variation(w, h, nonlinear)
    dJ = scalar_pair(f.dot(w, w), ds)/2
    dJ += 6*scalar_pair(c, f.add(db, f.scale(-alpha, dq)))
    return dJ, db, dq


def physical_checks():
    U = r.original(Q(3, 2), 0, Q(-2, 3))
    U[2] = f.add(U[2], sp.mode((1, 1, 0), Q(2, 5), True))
    cases = [(U, f.fixture(), Q(2, 7), Q(3, 5), Q(2, 3), Q(7, 5)),
             (r.original(3, 0, 1), r.original(1, 2, 3), Q(1, 500),
              Q(2), Q(1), Q(1, 10)),
             (U, add(f.fixture(), r.original(0, 2, 0)), Q(3, 7),
              Q(1, 4), Q(-1, 4), Q(5, 2))]
    records = []
    for U, w, nu, age, kappa, eta in cases:
        for v in (U, w):
            f.equal(rc.divergence(v), {}, 'Complete reference and deviation are solenoidal')
        u = add(U, w)
        s, b, N, q, F, J = rate_state(w)
        H = [f.scale(nu, f.lap(row)) for row in w]
        parent = rc.linear(U, w)
        full = add(H, add(N, parent))
        rc.equal_vectors(full, add(r.rhs(u, nu), scale(-1, r.rhs(U, nu))),
                         'The observer uses the complete actual unforced relative tangent')
        dq = rate_variation(w, full, N)
        sources = [rate_variation(w, h, N) for h in (H, N, parent)]
        f.equal(dq, f.add(*sources), 'Viscosity and the complete parent pressure rate remain')
        first = [Q(-11, 6), 3, Q(-3, 2), Q(1, 3)]
        values = [rate_state(add(w, scale(k, full)))[3] for k in range(4)]
        f.equal(dq, f.add(*(f.scale(c, v) for c, v in zip(first, values))),
                'Independent cubic interpolation verifies every pressure-rate output')

        G = f.add(*(f.mul(entry, entry) for row in f.jac(w) for entry in row))
        Tgrad = f.tensor_pressure([[f.add(*(f.mul(f.diff(w[i], j), f.diff(w[k], j))
                          for j in range(3))) for k in range(3)] for i in range(3)])
        _, _, D, Gdir = r.quartic(w)
        _, db, _ = stock_variation(w, full, b, b, Q(0), N)
        qb = f.add(db, f.adv(u, b), f.scale(-nu, f.lap(b)), f.scale(-1, q))
        hU = add([f.adv(w, row) for row in U],
                 scale(-2, add([f.adv(w, row) for row in U],
                               scale(-1, rc.project([f.adv(w, row) for row in U])))))
        p = r.pressure(w)
        commutator = f.add(f.adv(U, p), f.scale(-1,
             f.tensor_pressure([[f.adv(U, row) for row in rows]
                                for rows in f.tensor(w, w)])))
        RU = f.add(commutator, f.scale(-1, sp.old.pressure_cross(w, hU)))
        f.equal(qb, f.add(f.scale(-nu, G), f.scale(-2*nu, Tgrad),
                         RU, f.scale(-1, f.dot(w, hU))),
                'The material Bernoulli source retains the full pressure commutator')
        mq = f.add(dq, f.adv(u, q), f.scale(-nu, f.lap(q)))
        quartic_rate = scalar_pair(s, f.dot(w, full))
        quartic_bill = quartic_rate+nu*(3*D+4*Gdir)/4

        alpha = kappa*age
        c = f.add(b, f.scale(-alpha, q))
        forecast = F/4+3*scalar_pair(c, c)
        require(br.rational(forecast-F/4) >= 0, 'The forecast is coercive, irrespective of its rate')
        forecast_rate, _, _ = stock_variation(w, full, b, c, alpha, N)
        forecast_rate -= 6*kappa*scalar_pair(c, q)
        source = f.add(f.scale(1-kappa, q), qb, f.scale(-alpha, mq))
        heat_price = nu*((3*D+4*Gdir)/4+6*inner(f.grad(c), f.grad(c)))
        require(forecast_rate+heat_price == quartic_bill+6*scalar_pair(c, source),
                'The full forecast law retains its clock, material pressure rate and diffusion')

        L, Qrate = scalar_pair(b, q), scalar_pair(q, q)
        alpha_opt = L/(Qrate+eta)
        copt = f.add(b, f.scale(-alpha_opt, q))
        selected = F/4+3*scalar_pair(copt, copt)+3*eta*alpha_opt**2
        require(selected == J-3*L**2/(Qrate+eta),
                'The finite scalar minimization reconstructs its actual optimal witness')
        require(br.rational(selected-F/4) >= 0 and br.rational(J-selected) >= 0,
                'The signed selected stock is smooth and universally coercive')
        require(scalar_pair(copt, q) == eta*alpha_opt,
                'The exact stationarity equation retains the signed choice')
        dselected, _, _ = stock_variation(w, full, b, copt, alpha_opt, N)
        Ldot = scalar_pair(db, q)+scalar_pair(b, dq)
        Qdot = 2*scalar_pair(q, dq)
        direct = sp.joint(sp.variation(w, full)[0])-6*alpha_opt*Ldot+3*alpha_opt**2*Qdot
        require(dselected == direct,
                'Full selected rate agrees with the independent rational envelope derivative')
        selected_diffusion = nu*((3*D+4*Gdir)/4+6*inner(f.grad(copt), f.grad(copt)))
        selected_source = f.add(q, qb, f.scale(-alpha_opt, mq))
        require(dselected+selected_diffusion == quartic_bill+6*scalar_pair(copt, selected_source),
                'Changing the signed selector retains all material history and parent terms')
        records.append(dict(nu=str(nu), elapsed_time=str(age), kappa=str(kappa), eta=str(eta),
            F=str(br.rational(F)), J=str(br.rational(J)), forecast=str(br.rational(forecast)),
            forecast_full_rate=str(br.rational(forecast_rate)),
            signed_optimal_time=str(br.rational(alpha_opt)), selected_stock=str(br.rational(selected)),
            selected_full_rate=str(br.rational(dselected)),
            material_pressure_rate_squared=str(br.rational(scalar_pair(mq, mq))),
            parent_pressure_rate_squared=str(br.rational(scalar_pair(sources[2], sources[2]))),
            complete_pressure_rate_modes=len(dq)))
    require(any(Q(v['parent_pressure_rate_squared']) > 0 for v in records),
            'The complete parent rate is tested nonvacuously')
    mirror = scale(-1, w)
    _, mb, mn, mq, mf, mj = rate_state(mirror)
    ma = scalar_pair(mb, mq)/(scalar_pair(mq, mq)+eta)
    mc = f.add(mb, f.scale(-ma, mq))
    mirror_stock = mf/4+3*scalar_pair(mc, mc)+3*eta*ma**2
    positive_rate = stock_variation(w, N, b, copt, alpha_opt, N)[0]
    mirror_rate = stock_variation(mirror, mn, mb, mc, ma, mn)[0]
    require(alpha_opt != 0 and ma == -alpha_opt and mf == F and mj == J
            and mirror_stock == selected and mirror_rate == -positive_rate,
            'Opposite physical phases retain stock but reverse the signed selector and intrinsic rate')
    records[-1]['opposite_phase'] = dict(selector=str(br.rational(ma)),
        selected_stock=str(br.rational(mirror_stock)),
        forward_intrinsic_rate=str(br.rational(positive_rate)),
        opposite_intrinsic_rate=str(br.rational(mirror_rate)))
    return records


def family_rows(w, convert, order=5):
    series = se.Series(order)
    s, p = series.dot(w, w), series.pressure(w, w)
    b = [f.add(p[k], f.scale(Q(1, 2), s[k])) for k in range(order+1)]
    N = series.bilinear(w, w)
    q = series.scale(2, series.pressure(w, N))
    DN = series.add(series.bilinear(w, N), series.bilinear(N, w))
    dq = [f.add(f.scale(2, x), f.scale(2, y)) for x, y in
          zip(series.pressure(N, N), series.pressure(w, DN))]
    wN = series.dot(w, N)
    bN = [f.add(q[k], wN[k]) for k in range(order+1)]
    pair = lambda a, b: list(map(convert, series.pair(a, b)))
    L, Qrate = pair(b, q), pair(q, q)
    LN = [x+y for x, y in zip(pair(bN, q), pair(b, dq))]
    QN = [2*x for x in pair(q, dq)]
    intrinsic = [x+6*y for x, y in zip(pair(s, wN), pair(b, bN))]
    law = []
    for n in range(order+1):
        linear = -6*L[n]-(6*LN[n-1] if n else 0)
        quadratic = (6*Qrate[n-1] if n else 0)+(3*QN[n-2] if n >= 2 else 0)
        law.append([intrinsic[n], linear, quadratic])
    return dict(L=L, Q=Qrate, L_intrinsic=LN, Q_intrinsic=QN, forecast_rate=law)


def family_checks():
    ring = f.QQ_I.poly_ring('A', 'B', 'C', 'nu')
    A, B, C, nu = ring.gens
    initial = add(scale(A, r.original(1, 0, 0)),
                  add(scale(B, r.original(0, 1, 0)), scale(C, r.original(0, 0, 1))))
    reference = add(scale(A, r.original(1, 0, 0)), scale(C, r.original(0, 0, 1)))
    u, U = r.coefficient_jets(initial, nu, 5), r.coefficient_jets(reference, nu, 5)
    w = [add(a, scale(-1, b)) for a, b in zip(u, U)]
    convert = lambda value: sym.factor(ring.to_sympy(ring.convert(value)))
    row = family_rows(w, convert)
    a, b, c, snu = map(ring.to_sympy, ring.gens)
    factor = a**2*b**6*c**2
    expected = [-sym.Rational(607, 5645376), sym.Rational(1069, 1411344),
                sym.Rational(1517, 940896)]
    require(all(sym.expand(x) == 0 for value in row['forecast_rate'][:5] for x in value),
            'The entire first forecast rate is retained before its nonzero order')
    require(all(sym.expand(x-factor*y) == 0 for x, y in zip(row['forecast_rate'][5], expected)),
            'Formal independent amplitudes and viscosity determine the entire forecast polynomial')
    leading = [('L', 5, -sym.Rational(1069, 33872256)),
               ('Q', 4, sym.Rational(1517, 5645376)),
               ('L_intrinsic', 4, -sym.Rational(1069, 11290752))]
    for name, order, coefficient in leading:
        require(all(sym.expand(x) == 0 for x in row[name][:order])
                and sym.expand(row[name][order]-coefficient*factor) == 0,
                'The complete signed selector has its universal '+name+' law')
    fixtures = []
    for amplitudes, viscosity in [((1, 1, 1), Q(1, 500)), ((2, -1, 3), Q(2, 7)),
                                 ((Q(-1, 4), Q(3, 5), 2), Q(3, 7)),
                                 ((0, 2, 3), Q(1, 5)), ((2, 0, 3), Q(2, 7)),
                                 ((2, 3, 0), Q(3, 7))]:
        u, _ = sp.cy.velocity_time_jets(r.original(*amplitudes), viscosity, 5)
        U, _ = sp.cy.velocity_time_jets(r.original(amplitudes[0], 0, amplitudes[2]), viscosity, 5)
        w = [scale(Q(1, sym.factorial(n)), add(v, scale(-1, V)))
             for n, (v, V) in enumerate(zip(u, U))]
        fixture = family_rows(w, br.rational)
        substitution = dict(zip((a, b, c, snu), (*map(Q, amplitudes), viscosity)))
        for name in ('L', 'Q', 'L_intrinsic', 'Q_intrinsic'):
            require(all(sym.expand(x.subs(substitution)-y) == 0
                        for x, y in zip(row[name], fixture[name])),
                    'Independent complete NS derivative recurrence agrees on '+name)
        fixtures.append(dict(amplitudes=list(map(str, amplitudes)), nu=str(viscosity),
                              leading_forecast_polynomial=list(map(str, fixture['forecast_rate'][5]))))
    kappa = sym.symbols('kappa', real=True)
    polynomial = (-607+4276*kappa+9102*kappa**2)/sym.Integer(5645376)
    require(polynomial.subs(kappa, 1) == sym.Rational(4257, 1881792) > 0,
            'The full positive forecast has a strictly adverse first intrinsic rate')
    minimum = -sym.Rational(1069, 4551)
    require(sym.diff(polynomial, kappa).subs(kappa, minimum) == 0
            and polynomial.subs(kappa, minimum) < polynomial.subs(kappa, 0),
            'The favorable first-rate correction has the opposite signed time')
    difference = -6*sym.Rational(1069, 33872256)*sym.Rational(1069, 11290752)
    return dict(formal={name:list(map(str, value)) for name, value in row.items()
                        if name != 'forecast_rate'},
                formal_forecast_rate=[list(map(str, value)) for value in row['forecast_rate']],
                independent_fixtures=fixtures, forecast_polynomial=str(polynomial),
                adverse_full_strength=str(polynomial.subs(kappa, 1)),
                best_first_rate_kappa=str(minimum),
                selected_intrinsic_difference_t9_coefficient=str(difference),
                scope='Universal coefficients; actual local remainder transfer is analytic, not an all-prefix bound')


def scalar_checks():
    F, B2, L, Qr, eta, alpha = sym.symbols('F B2 L Qr eta alpha', real=True)
    chosen = L/(Qr+eta)
    objective = F/4+3*(B2-2*alpha*L+alpha**2*Qr)+3*eta*alpha**2
    value = F/4+3*B2-3*L**2/(Qr+eta)
    require(sym.factor(objective-value-3*(Qr+eta)*(alpha-chosen)**2) == 0,
            'The regularized scalar control has exact value and reconstruction')
    return dict(minimum='J_eta=J-3< b,q >^2/(||q||_2^2+eta)',
                selector='alpha=< b,q >/(||q||_2^2+eta)',
                coercivity='F/4<=J_eta<=J',
                remaining_source='P_self+P_mixed-S4+6< b-alpha q,q+Q_b-alpha M_u q >',
                original_regularizer='eta=max(|A|,|B|,|C|,nu)^6 > 0',
                scope='An actual-field auxiliary scalar choice, not an external fluid force or a full dynamic HJB payment')


def main(args):
    physical = physical_checks()
    print('Complete physical forecast and selected-control identities passed.', flush=True)
    report = dict(physical_fixtures=physical, scalar_control=scalar_checks(),
                  original_family=family_checks(),
                  scope='Exact field/scalar identities and analytic local comparisons; full original-history payment remains open')
    root = Path(__file__).resolve().parent
    report['source_sha256'] = hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
    report['dependencies_sha256'] = dict(sorted((p.name, hashlib.sha256(p.read_bytes()).hexdigest())
        for mod in tuple(sys.modules.values()) if (name := getattr(mod, '__file__', None))
        and (p := Path(name).resolve()).parent == root and p != Path(__file__).resolve()))
    args.out.write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps(dict(status='Complete signed pressure-rate control checks passed',
                         physical_fixtures=len(report['physical_fixtures']),
                         independent_parameters=['A', 'B', 'C', 'nu'],
                         source_sha256=report['source_sha256']), indent=2), flush=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--out', type=Path,
                        default=Path(__file__).with_name('pressure_rate_control_results.json'))
    main(parser.parse_args())
