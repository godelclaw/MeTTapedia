#!/usr/bin/env python3
"""One original bank pays complete heat-parent caloric variation.

Exact projected source, Fourier square-function and scalar checks support
an analytic all-prefix payment, including empty forecast stock. Every
generated parent remains in the separate joint bill. The universal heat
estimates and actual PDE transfer are analytic, not Lean certificates.
"""
import argparse
import json
from fractions import Fraction as Q
from math import factorial
from pathlib import Path

import sympy as sym
import caloric_coupled_onset as incoming

cp = incoming.cp
f, c, rc, heat, old, p = cp.f, cp.c, cp.rc, cp.heat, cp.old, cp.p
add, scale, require = cp.add, cp.scale, cp.require
ROOT = Path(__file__).resolve().parent
INPUT_PIN = 'e543d58312f150f32218de7bcb26ecba66ac6b6a95e9a0bc24f67fa530b785a0'


def inputs():
    path = ROOT/'caloric_coupled_onset_results.json'
    require(c.digest(path) == INPUT_PIN,
            'CHP1: the accepted complete original onset contract is unchanged')
    row = json.loads(path.read_text())
    require(c.digest(ROOT/'caloric_coupled_onset.py') == row['source_sha256'],
            'CHP1: the full original nonlinear parent and intrinsic signs retain their bytes')
    for name, pin in row['dependencies_sha256'].items():
        require(Path(name).name == name and c.digest(ROOT/name) == pin,
                'CHP1: every incoming mathematical source remains pinned')
    incoming.inputs()
    return row


def real(z):
    require(not z.y, 'CHP2: complete physical pairing is real')
    return Q(str(z.x))


def tensor_add(*rows):
    return [[f.add(*(row[i][j] for row in rows)) for j in range(3)]
            for i in range(3)]


def tensor_source(tensor):
    divergence = [f.add(*(f.diff(tensor[i][j], j) for j in range(3)))
                  for i in range(3)]
    return p.departure(scale(-1, rc.project(divergence)))


def parent_tensor(a, q):
    return tensor_add(f.tensor(a, a), f.tensor(a, q), f.tensor(q, a))


def parent_source(a, q):
    return p.departure(add(rc.bilinear(a, a), rc.bilinear(a, q),
                           rc.bilinear(q, a)))


def square_function(tensor, source):
    modes = set().union(*(component for component in source),
                        *(component for row in tensor for component in row))
    total_source, total_tensor = Q(0), Q(0)
    losses = []
    for k in sorted(modes):
        neg = tuple(-v for v in k)
        size = sum(v*v for v in k)
        norm_source = real(sum((a.get(k, f.ZERO)*a.get(neg, f.ZERO)
                               for a in source), f.ZERO))
        norm_tensor = real(sum((a.get(k, f.ZERO)*a.get(neg, f.ZERO)
                               for row in tensor for a in row), f.ZERO))
        require(norm_source >= 0 and norm_tensor >= 0,
                'CHP2: every complete Fourier norm is nonnegative')
        if not size:
            require(not norm_source,
                    'CHP2: the projected divergence has zero spatial mean')
            value = Q(0)
        else:
            value = norm_source/Q(2*size)
            require(value <= norm_tensor/2,
                    'CHP2: divergence, Leray and the actual departure projection contract at every mode')
        total_source += value
        total_tensor += norm_tensor
        if norm_tensor/2 > value:
            losses.append(list(k))
    require(total_source <= total_tensor/2,
            'CHP2: the entire heat-source square function is paid by the full tensor')
    return dict(infinite_heat_source_norm_squared=str(total_source),
                full_tensor_norm_squared=str(total_tensor),
                finite_heat_formula='sum_(k!=0)|eta_k|^2(1-exp(-2|k|^2 delta))/(2|k|^2)',
                bound='Every 0<delta<=1 is bounded by the checked infinite integral.',
                modes_with_strict_loss=losses)


def operator_fixtures():
    rows = []
    planar = old.original(0, 0, 1)
    cases = [((3,1,1), Q(1,3)), ((2,-1,3), -Q(1,3)), ((1,3,2), Q(2,5))]
    for amplitudes, phase in cases:
        a = old.original(*amplitudes)
        q = add(cp.triad(), scale(phase, planar))
        r = p.departure(q)
        tensor = parent_tensor(a, q)
        eta_a = tensor_source(tensor)
        eta_q = p.departure(rc.bilinear(q, q))
        total = p.departure(rc.bilinear(add(a, q), add(a, q)))
        for v in (a, q, r, eta_a, eta_q, total):
            c.physical(v)
        rc.equal_vectors(eta_a, parent_source(a, q),
                         'CHP3: the full heat-parent tensor retains transport, deformation and mixed pressure')
        rc.equal_vectors(total, add(eta_a, eta_q),
                         'CHP3: all actual nonlinear parents reconstruct the complete departure tangent')
        require(any(p.planar(q)), 'CHP3: the selected generated planar parent is retained')
        forecast, variation = cp.profile(r, total)
        _, parent_variation = cp.profile(r, eta_a)
        _, generated_variation = cp.profile(r, eta_q)
        require(variation == cp.rational(cp.plus(parent_variation, generated_variation)),
                'CHP3: both receiver and pressure variations commute with the complete source split')
        rows.append(dict(amplitudes=list(amplitudes), hidden_planar_phase=str(phase),
                         heat_parent_square_function=square_function(tensor, eta_a),
                         forecast=incoming.encode(forecast),
                         original_parent_variation=incoming.encode(parent_variation),
                         generated_joint_variation=incoming.encode(generated_variation),
                         complete_variation=incoming.encode(variation),
                         scope='Complete smooth divergence-free fields and full unforced operators with a selected original component; not asserted as later original-family seams.'))
    print('Complete original/generated source and both pressure-leg splits checked.', flush=True)
    return rows


def null_forecast():
    excluded = {(1,1,2), (-1,-1,-2)}
    q = [{k:z for k,z in component.items() if k not in excluded}
         for component in cp.triad()]
    a = scale(Q(1,2), q)
    r = p.departure(q)
    rc.equal_vectors(r, q, 'CHP4: the null fixture retains its actual departure')
    tensor = parent_tensor(a, q)
    eta_a = tensor_source(tensor)
    rc.equal_vectors(eta_a, scale(Q(5,4), p.departure(rc.bilinear(q, q))),
                     'CHP4: every original-parent cross term contributes to null-stock activation')
    forecast, variation = cp.profile(r, eta_a)
    require(not forecast and variation == {14: Q(4352,729)},
            'CHP4: complete heat-parent variation is positive at identically empty forecast')
    return dict(forecast_identically_zero=True,
                original_parent_variation=incoming.encode(variation),
                square_function=square_function(tensor, eta_a),
                implication='The original tensor/diffusion price must cover activation without any positive-stock discount.',
                scope='Exact operator fixture, not a claimed reached coupled-family seam.')


def independent_original_sources(row):
    rows = []
    require(len(row['independent_actual_histories']) == 7,
            'CHP5: all accepted amplitude, sign, viscosity and degenerate cases are retained')
    for case in row['independent_actual_histories']:
        amps, nu = case['amplitudes'], Q(case['nu'])
        initial = old.original(*amps)
        derivatives, _ = heat.se.sp.cy.velocity_time_jets(initial, nu, 3)
        jets = [scale(Q(1,factorial(n)), v) for n,v in enumerate(derivatives)]
        alternate = old.coefficient_jets(initial, nu, 3)
        for v,w in zip(jets, alternate):
            c.physical(v)
            rc.equal_vectors(v, w, 'CHP5: independent full canonical-pressure NS recurrences agree')
        a = [scale((-nu)**n/Q(factorial(n)), initial) for n in range(4)]
        q = [add(v, scale(-1, w)) for v,w in zip(jets,a)]
        for n in range(3):
            tensor = tensor_add(*(parent_tensor_pair(a[j], q[j], a[n-j], q[n-j])
                                  for j in range(n+1)))
            eta_a = tensor_source(tensor)
            eta_q = p.departure(add(*(rc.bilinear(q[j], q[n-j]) for j in range(n+1))))
            total = p.departure(add(*(rc.bilinear(jets[j], jets[n-j]) for j in range(n+1))))
            rc.equal_vectors(total, add(eta_a, eta_q),
                             'CHP5: every original source coefficient retains every generated parent')
            r = [p.departure(v) for v in q]
            actual = add(scale(n+1, r[n+1]), scale(-nu, [f.lap(v) for v in r[n]]))
            rc.equal_vectors(actual, total,
                             'CHP5: the complete source is identified with actual NS derivatives')
            square_function(tensor, eta_a)
        rows.append(dict(amplitudes=amps, nu=str(nu), full_source_orders_checked=[0,1,2],
                         independent_NS_recurrences=True, all_spatial_outputs_retained=True))
        print('Independent original heat-parent source checked: '+str(tuple(amps)), flush=True)
    return rows


def parent_tensor_pair(a, q, b, v):
    return tensor_add(f.tensor(a,b), f.tensor(a,v), f.tensor(q,b))


def scalar_contract():
    require(Q(1,4)+Q(1,4)+Q(1,2) == 1 and Q(3,8)+Q(5,8) == 1,
            'CHP6: both pressure legs use the stated spatial Holder exponents')
    require(Q(1,4) == Q(1,10)+Q(9,10)/6 and Q(1,5)*10 == 2,
            'CHP6: the departure Gagliardo-Nirenberg powers retain the original energy')
    b,e,y = sym.symbols('b e y', nonnegative=True)
    polynomial = sym.expand(10**10*e**9*(e*y**10-b*y**9)+9**9*b**10)
    quotient, remainder = sym.div(polynomial, (10*e*y-9*b)**2, y)
    require(remainder == 0 and all(z >= 0 for _,z in sym.Poly(quotient,b,e,y).terms()),
            'CHP6: the exact Young price has a nonnegative polynomial factorization')
    nu,sigma,Gamma,E,t = sym.symbols('nu sigma Gamma E t', positive=True)
    cY = sym.Rational(9**9,10**10)
    bill = 16*E**2*(cY*(sigma*nu/2)**-9*Gamma**10*sym.exp(-24*nu*t)
                      +Gamma*sym.exp(-6*nu*t))
    bank = 16*E**2*(cY*(sigma*nu/2)**-9*Gamma**10*sym.exp(-24*nu*t)/(24*nu)
                      +Gamma*sym.exp(-6*nu*t)/(6*nu))
    require(sym.simplify(sym.diff(bank,t)+bill) == 0,
            'CHP6: one original nonnegative bank pays the entire heat-parent history')
    require(10*2+2*2 == 24 and 2+2*2 == 6 and 1+2+2 == 5,
            'CHP6: original energy, heat-parent decay and every mixed tensor have their complete prices')
    require((1-Q(1,4))/4 == Q(3,16),
            'CHP6: the consumer retains three sixteenths of actual departure diffusion')
    return dict(first_pressure_leg_coefficient=24, second_pressure_leg_coefficient=16,
                heat_bound='integral_0^delta |DP(Htau r)[Htau(-R PLeray div F)]| <= K ||r||8^4 ||F||2',
                constant='K=(24 c4+16 c8/5)m8^3 s8/sqrt(2), fixed normalized periodic domain.',
                mixed_norm='L8_x(L2_tau); Cauchy in heat time is taken pointwise in space before Holder.',
                original_tensor_bound='||F_a||2<=5 L0 sqrt(E0) exp(-2nu t), E_r<=4E0 exp(-2nu t)',
                Gamma0='2 C14^2 K 5 L0 sqrt(E0)/nu',
                Young_constant=str(Q(9**9,10**10)),
                bill='16E0^2[cY(sigma nu/2)^-9 Gamma0^10 exp(-24nu t)+Gamma0 exp(-6nu t)]',
                initial_bank='16E0^2[cY(sigma nu/2)^-9 Gamma0^10/(24nu)+Gamma0/(6nu)]',
                retained_diffusion_at_sigma_one_quarter='3 Dr/16',
                remaining_bill='Lambda_q=Dplus Vcold[r;R N(q)]-kC Vcold; includes every generated planar and departure parent.',
                consumer='(Sigma_delta+R_a)prime+betaC(1-sigma)Dr/4<=betaC Lambda_q; betaC<=1 and R_a prime=-b_a. Initial capital BC+Bdelta+R_a(0).',
                original_resources_spent_once=True,
                trust='Exact operator/scalar identities. Universal heat maximal, Hilbert-valued square-function/CZ and GN estimates, actual all-prefix PDE payment and continuation bridge remain analytic.')


def main(args):
    row = inputs()
    fixtures = operator_fixtures()
    null = null_forecast()
    histories = independent_original_sources(row)
    contract = scalar_contract()
    dependencies = dict(row['dependencies_sha256'])
    for name in ('caloric_coupled_onset.py', 'caloric_coupled_onset_results.json'):
        dependencies[name] = c.digest(ROOT/name)
    result = dict(source_sha256=c.digest(Path(__file__)), input_receipt_sha256=INPUT_PIN,
                  complete_operator_fixtures=fixtures, null_forecast=null,
                  independent_original_sources=histories, physical_contract=contract,
                  original_heat_parent_all_prefix_payment_analytic=True,
                  all_independent_finite_amplitudes=True,
                  complete_generated_history_paid=False, complete_cold_history_paid=False,
                  complete_independent_family_paid=False, arbitrary_history_paid=False,
                  new_Lean_PDE_certificate=False, dependencies_sha256=dict(sorted(dependencies.items())))
    target = Path(__file__).with_name('caloric_heat_parent_payment_results.json')
    text = json.dumps(result, indent=2)+'\n'
    if args.write_results:
        target.write_text(text)
    else:
        require(target.read_text() == text,
                'CHP7: fresh complete replay matches every accepted result byte')
    print(json.dumps(dict(source_sha256=result['source_sha256'], incoming_sources=len(dependencies),
                          original_heat_parent_all_prefix_payment_analytic=True,
                          complete_generated_history_paid=False,
                          complete_independent_family_paid=False,
                          new_Lean_PDE_certificate=False), indent=2), flush=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write-results', action='store_true')
    main(parser.parse_args())
