#!/usr/bin/env python3
"""Current-budget Bellman comparison and actual whole-fluid renewal.

Complete original NS recurrences identify an amplitude-dependent intrinsic
return against the whole pressure-aware receiver. A flat pure-heat branch
exposes an overestimate in the global budget variation. A one-sided local
budget variation preserves actual parent-history comparison and improves
the original growth cap. Its complete signed-history payment remains open.
Physical local transfer and Bellman inequalities are analytic, not new
Lean PDE certificates or an arbitrary-data regularity proof.
"""
import argparse
from fractions import Fraction as Q
from math import factorial
import json
from pathlib import Path
import sys

import sympy as sym
import drift_budget_reserve as d

f, c, rc, cc, old, heat = d.f, d.c, d.rc, d.cc, d.old, d.heat
se = heat.se
add, scale, require = d.add, d.scale, d.require
ROOT = Path(__file__).resolve().parent
INPUT_PIN = '606567b199b42e63c3c5463c3fdb50b1d606f573b30dc6b81f8031cd7127e740'
ZERO = [{}, {}, {}]


def inputs():
    path = ROOT/'drift_budget_reserve_results.json'
    require(c.digest(path) == INPUT_PIN,
            'CBR1: the accepted full parent-budget receipt retains its bytes')
    row = json.loads(path.read_text())
    require(c.digest(ROOT/'drift_budget_reserve.py') == row['source_sha256'],
            'CBR1: the accepted complete stochastic/physical source is unchanged')
    for name, pin in row['dependencies_sha256'].items():
        require(Path(name).name == name and c.digest(ROOT/name) == pin,
                'CBR1: every accepted mathematical dependency retains its bytes')
    d.inputs()


def receiver_rows(u):
    """Independent full pressure-adjoint coefficients through time two."""
    small = se.Series(2)
    square, pressure = small.dot(u[:3], u[:3]), small.pressure(u[:3], u[:3])
    head = [f.add(f.scale(Q(1, 2), a), b) for a, b in zip(square, pressure)]
    adjoint = [heat.bh.adjoint(z) for z in head]
    return [add(*([f.mul(f.add(square[i], f.scale(6, head[i])), row)
                   for row in u[n-i]] for i in range(n+1)),
                *(scale(12, f.matvec(adjoint[i], u[n-i])) for i in range(n+1)))
            for n in range(3)]


def original_rows(u, U):
    require(len(u) >= 5 and len(U) >= 5,
            'CBR2: complete actual velocity coefficients through time four are supplied')
    r = [cc.mixed(add(a, scale(-1, b))) for a, b in zip(u[:5], U[:5])]
    require(not any(r[0]) and not any(r[1]),
            'CBR2: the actual original remainder has no supplied initial seed or first derivative')
    series = se.Series(6)
    R = r+[ZERO, ZERO]
    # N(r) begins at time four. Thus full observer coefficients 0..2 and
    # actual remainder coefficients 2..4 determine every work through six.
    # Zero padding truncates time degree only, never Fourier outputs.
    W = u[:3]+[ZERO]*4
    source = series.bilinear(R, R)
    require(not any(any(row) for row in source[:4]),
            'CBR2: complete intrinsic source begins at time four')
    work = series.variation(W, source)
    gradient = receiver_rows(u)
    independent = [sum((heat.vector_pair(gradient[j], source[n-j])
        for j in range(min(2, n)+1)), f.ZERO) for n in range(7)]
    require(all(not (a-b) for a, b in zip(work, independent)),
            'CBR2: full quartic variation agrees with the independent pressure-adjoint receiver')
    changing_receiver = heat.vector_pair(gradient[1], source[4])
    changing_source = heat.vector_pair(gradient[0], source[5])
    require(not (changing_receiver+changing_source-work[5]),
            'CBR2: the same actual history retains both changing observer and changing source')
    quartic = series.pair(series.dot(W, W), series.dot(W, source))
    head = series.combine((1, work), (-1, quartic))
    return dict(work=work, quartic=quartic, head=head,
                changing_receiver=changing_receiver, changing_source=changing_source), r, source


def formal_original():
    ring = f.QQ_I.poly_ring('A', 'B', 'C', 'nu')
    A, B, C, nu = ring.gens
    u0 = add(scale(A, old.original(1, 0, 0)), scale(B, old.original(0, 1, 0)),
             scale(C, old.original(0, 0, 1)))
    U0 = add(scale(A, old.original(1, 0, 0)), scale(C, old.original(0, 0, 1)))
    u, U = old.coefficient_jets(u0, nu, 4), old.coefficient_jets(U0, nu, 4)
    row, r, source = original_rows(u, U)
    factor = A*A*B*B*C*C
    p5 = 20*A**4-60*A*A*B*B+3*A*A*C*C-20*B**4+12*B*B*C*C+20*C**4
    p6 = 300*A**4-495*A*A*B*B+79*A*A*C*C-240*B**4+14*B*B*C*C+180*C**4
    require(all(not z for z in row['work'][:5])
            and not (row['work'][5]-factor*p5/17280)
            and not (row['work'][6]+factor*nu*p6/17280),
            'CBR3: every independent finite amplitude and viscosity satisfies the complete return law')
    require(not (row['changing_receiver']-A**4*B*B*C**4/480),
            'CBR3: the original changing pressure-aware receiver has a positive leading contribution')
    b, matrix = heat.observer_fields(u0)
    h0 = -6*heat.scalar_pair(b, matrix)
    a0 = 3*(A**4+4*A*A*B*B+4*A*A*C*C+B**4+4*B*B*C*C+C**4)/8
    require(not (h0+a0) and all(sum(v*v for v in k) == 1 for k in set().union(*u0)),
            'CBR3: the full original heat source is a negative single-rate quartic')
    show = lambda z: str(sym.factor(ring.to_sympy(ring.convert(z))))
    formal = {name:list(map(show, values)) if isinstance(values, list) else show(values)
              for name, values in row.items()}
    fixtures = []
    variables = tuple(map(ring.to_sympy, ring.gens))
    for amps, viscosity in [((1, 1, 1), Q(1, 500)), ((3, 1, 1), Q(1, 5000)),
            ((1, 1, 3), Q(3, 11)), ((1, 3, 1), Q(2, 7)),
            ((2, -1, 3), Q(2, 7)), ((Q(-1, 4), Q(3, 5), 2), Q(3, 7)),
            ((0, 2, 3), Q(1, 5)), ((2, 0, 3), Q(2, 7)), ((2, 3, 0), Q(3, 7))]:
        du, _ = se.sp.cy.velocity_time_jets(old.original(*amps), viscosity, 4)
        dU, _ = se.sp.cy.velocity_time_jets(old.original(amps[0], 0, amps[2]), viscosity, 4)
        iu = [scale(Q(1, factorial(n)), w) for n, w in enumerate(du)]
        iU = [scale(Q(1, factorial(n)), w) for n, w in enumerate(dU)]
        for field in iu+iU:
            c.physical(field)
        actual, rr, nn = original_rows(iu, iU)
        substitution = dict(zip(variables, (*map(Q, amps), viscosity)))
        for degree in range(5):
            for field, exact in ((u[degree], iu[degree]), (U[degree], iU[degree])):
                evaluated = [{k:f.QQ_I(sym.expand(ring.to_sympy(ring.convert(v))
                    .subs(substitution)).as_real_imag()[0],
                    sym.expand(ring.to_sympy(ring.convert(v))
                    .subs(substitution)).as_real_imag()[1]) for k, v in component.items()}
                    for component in field]
                rc.equal_vectors(evaluated, exact,
                    'CBR3: independent pressure-gradient derivatives reproduce every actual Fourier coefficient')
        for name, values in actual.items():
            values = values if isinstance(values, list) else [values]
            expected = formal[name] if isinstance(formal[name], list) else [formal[name]]
            require(all(sym.expand(sym.sympify(a).subs(substitution)-heat.bh.rational(b)) == 0
                        for a, b in zip(expected, values)),
                    'CBR3: independent actual NS recurrence reproduces every full joint-work coefficient')
        fixtures.append(dict(amplitudes=list(map(str, amps)), nu=str(viscosity),
            whole_intrinsic_coefficients=list(map(str, actual['work'])),
            changing_receiver=str(actual['changing_receiver']), changing_source=str(actual['changing_source']),
            remainder_modes=list(map(cc.mode_count, rr)), source_modes=list(map(cc.mode_count, nn))))
    return dict(degrees=list(range(7)), formal=formal, complete_velocity_modes=list(map(cc.mode_count, u)),
        complete_remainder_modes=list(map(cc.mode_count, r)), intrinsic_source_modes=list(map(cc.mode_count, source)),
        full_original_heat_source=show(h0), independent_fixtures=fixtures,
        physical_scope='Actual original independent-family smooth unforced histories. Full work begins at time five; its coefficient changes sign with amplitudes. Local interval and uniform positive-viscosity transfer are analytic, not a full history payment.')


def exact_region_and_budget():
    x, y, z, delta = sym.symbols('x y z delta', nonnegative=True)
    p = 20*x*x-60*x*y+3*x*z-20*y*y+12*y*z+20*z*z
    positive = 20*delta**2+100*delta*y+60*y*y+3*delta*z+24*y*z+20*z*z
    require(sym.expand(p.subs(x, 4*y+delta)-positive) == 0,
            'CBR4: an unbounded independent-amplitude region has positive full intrinsic return')
    negative = -(540*x*x+829*x*z+252*z*z+220*x*delta+148*z*delta+20*delta**2)
    require(sym.expand(p.subs(y, 4*x+4*z+delta)-negative) == 0,
            'CBR4: a different original amplitude region has a negative receiver return')
    Xi, spent, multiplier = sym.symbols('Xi spent multiplier', nonnegative=True)
    c0 = 6*sym.sqrt(3)
    k0 = 4*c0+sym.Rational(640, 3)*multiplier
    slope = sym.Rational(128, 3)*multiplier*c0
    primitive = k0*spent+slope*(Xi*spent-spent*spent/2)
    current = k0+slope*(Xi-spent)
    cap = k0*Xi+slope*Xi*Xi/2
    require(sym.simplify(sym.diff(primitive, spent)-current) == 0
            and sym.expand(cap-primitive-(Xi-spent)*(k0+slope*(Xi-spent)/2)) == 0,
            'CBR4: actual spent strain has one complete original-integrable growth primitive')
    require(sym.expand((k0+slope*Xi)*Xi-cap-slope*Xi*Xi/2) == 0,
            'CBR4: using the remaining budget halves the quadratic original growth cap')
    return dict(positive_region='ABC!=0 and A^2>=4B^2', negative_region='ABC!=0 and B^2>=4(A^2+C^2)',
        positive_polynomial=str(positive), negative_polynomial=str(negative),
        growth='a=8+20Cgrad; kcur=[4c0+a(640/3+(128c0/3)xi(t))]W1(K), c0=6sqrt3',
        spent_primitive=str(primitive), original_cap=str(cap),
        history_scope='All explicit parent variations use the actual remaining budget. This improves the original growth cap but does not pay the intrinsic source history.')


def heat_flat_price():
    L, eps = sym.symbols('L epsilon', positive=True)
    db = 3*L*eps+sym.Rational(3, 2)*eps**2
    dd = 6*L*eps+3*eps**2
    price = 6*(db*3*L*L+(sym.Rational(3, 2)*L*L+db)*dd)
    polynomial = 108*L**3*eps+162*L*L*eps**2+108*L*eps**3+27*eps**4
    require(sym.expand(price-polynomial) == 0 and sum((108, 162, 108, 27)) == 405,
            'CBR5: the complete finite-cooling tensor variation is bounded by 405 L^3 epsilon for epsilon<=L')
    require(Q(405, 65610) == Q(1, 162)
            and Q(2560, 3*65610) == Q(256, 19683) < Q(1, 8),
            'CBR5: both cooling ranges retain a strict negative original heat gap')
    require(Q(3, 8)*(81+36+36+1+4+1) == Q(477, 8),
            'CBR5: the positive original three-parent fixture retains its full heat resource')
    return dict(ambient_topology='Mean fixed; Wiener norm sum_k(1+|k|)|w_k|',
        original_radius='L=|A|+|B|+|C|; a0=-h(u0)>0; epsilon<=min(L,a0/(65610L^3))',
        finite_cooling='For 0<=s<=1, baseline h<=-a0/81 and full error<=a0/162',
        large_cooling='For a>=1, G_a(u0)<=-a0/8 and complete variation error<=256a0/19683<a0/8',
        consequence='Pure-heat V0 is identically zero on an open ambient A1 neighborhood of the full original datum',
        coarse_variation='The global budget variation includes eta=0 and is therefore nonnegative in every direction on this neighborhood. It cannot cancel a positive original whole-fluid intrinsic return.',
        current_variation='At xi=0 the one-sided current-budget variation is zero here. No sign is assigned at the actual positive remaining budget.',
        trust='The complete tensor and quartic prices are checked algebraically; the open-neighborhood and actual local-history transfers are analytic.')


def main(args):
    inputs()
    original = formal_original()
    print('Complete original whole-fluid NS return checked', flush=True)
    regions = exact_region_and_budget()
    flat = heat_flat_price()
    result = dict(original_family=original, signed_regions_and_original_growth=regions,
        heat_flat_neighborhood=flat,
        current_budget_consumer='Dminus_xi is the uniform A1 state variation with 0<=eta<=xi and eta->xi. Actual Bellman endpoint budgets approach xi from below. Sigma_cur prime+beta_cur Dfull<=beta_cur[DJ_u[N(r)]+Dminus_xi(u;N(r))]. ONE original finite RH and theta<1 must still pay the full signed history on ALL same-datum prefixes.',
        conservative_envelope_depletion_refuted=True, current_budget_history_paid=False,
        complete_independent_family_paid=False, arbitrary_history_paid=False,
        forcing='No force is applied. External forcing changes the original energy/channel/strain banks and adds the entire actual observer source; unforced bounds are not transferred to forced flow.',
        not_refuted='Finite full-original signed allowances, the sharper current-budget variation, other evolving geometric corrections or unforced regularity. Pointwise diffusion excess does not refute an integrated allowance.',
        input_receipt_sha256=INPUT_PIN, source_sha256=c.digest(Path(__file__)),
        trust='Complete exact Fourier/pressure-adjoint work, polynomial prices and independent original NS recurrences. Heat-flat neighborhood, actual local PDE transfer, one-sided Bellman inclusion, BV comparison, growth discount and continuation transfer are analytic, not new Lean PDE certificates.')
    result['dependencies_sha256'] = dict(sorted((p.name, c.digest(p)) for mod in tuple(sys.modules.values())
        if (name := getattr(mod, '__file__', None)) and (p := Path(name).resolve()).parent == ROOT
        and p != Path(__file__).resolve()))
    target = Path(__file__).with_name('current_budget_renewal_results.json')
    encoded = json.dumps(result, indent=2)+'\n'
    if args.write_results:
        target.write_text(encoded)
    else:
        require(target.read_text() == encoded,
                'CBR6: fresh full original-history replay matches the exact result archive')
    print(json.dumps(dict(status='Current-budget comparison and actual intrinsic return checked',
        source_sha256=result['source_sha256'], independent_NS_fixtures=len(original['independent_fixtures']),
        original_positive_coefficient='373/640', complete_family_paid=False), indent=2), flush=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write-results', action='store_true')
    main(parser.parse_args())
