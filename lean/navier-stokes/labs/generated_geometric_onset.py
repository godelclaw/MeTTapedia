#!/usr/bin/env python3
"""Complete generated geometric depletion on an original NS interval.

Full exact pressure operators and independent original NS recurrences
check a negative degree-nine return. An analytic all-control, all-horizon
thermal comparison makes the current stochastic value flat on the same
short original interval. Later renewal and complete family payment remain
open. No new Lean PDE theorem or numerical evolution is claimed.
"""
import argparse
from fractions import Fraction as Q
from math import factorial
import json
from pathlib import Path
import sys

import sympy as sym
import heat_parent_history as accepted
import small_strain_thermal_gap as gap

f, c, rc, cc, heat, old = accepted.f, accepted.c, accepted.rc, accepted.cc, accepted.heat, accepted.old
add, scale, require = accepted.add, accepted.scale, accepted.require
ROOT = Path(__file__).resolve().parent
INPUT_PIN = '6c70a7819f5959c927be77472c583ab47d52cc9ee51d273595d1200264121d39'
DECAY_CONSTANT = 384
STRAIN_THRESHOLD = Q(1, 79626240)
RELATIVE_RADIUS = Q(1, 26542080)
RETURN_CONSTANT = Q(13347456875279, 23367487118976000)
ZERO = [{}, {}, {}]


def inputs():
    path = ROOT/'heat_parent_history_results.json'
    require(c.digest(path) == INPUT_PIN,
            'GGO1: the accepted complete original heat-parent receipt retains its bytes')
    row = json.loads(path.read_text())
    require(c.digest(ROOT/'heat_parent_history.py') == row['source_sha256'],
            'GGO1: the accepted complete parent source is unchanged')
    for name, pin in row['dependencies_sha256'].items():
        require(Path(name).name == name and c.digest(ROOT/name) == pin,
                'GGO1: every incoming complete mathematical source is pinned')
    accepted.inputs()


def unit_seed():
    cosy = old.original(1, 0, 0)[0]
    cosx = old.original(0, 0, 1)[2]
    return [{}, {}, f.scale(-1, f.mul(f.diff(cosx, 0), cosy))]


def leading_geometry():
    w = unit_seed()
    c.physical(w)
    rc.equal_vectors([f.lap(row) for row in w], scale(-2, w),
            'GGO2: the complete first generated field has cooling eigenvalue two')
    rc.equal_vectors(rc.bilinear(w, w), ZERO,
            'GGO2: its initial planar geometry has zero entire nonlinear self-source')
    b, tensor = heat.observer_fields(w)
    require(not old.pressure(w),
            'GGO2: canonical seed pressure is zero, without dropping its later evolution')
    F = heat.bh.rational(heat.scalar_pair(f.dot(w, w), f.dot(w, w)))
    thermal = heat.bh.rational(-6*heat.scalar_pair(b, tensor))
    require(F == Q(9, 64) and thermal == -Q(9, 32),
            'GGO2: the complete seed thermal cost has its exact normalized negative gap')
    X, Y = sym.symbols('X Y', nonnegative=True)
    gradient_square = (1-X)*(1-Y)+X*Y
    hessian_square = 2*(X*(1-Y)+(1-X)*Y)
    require(sym.expand(1-gradient_square-X*(1-Y)-Y*(1-X)) == 0
            and sym.expand(2-hessian_square-2*gradient_square) == 0,
            'GGO2: trig-square identities give full gradient bound L and Hessian bound sqrt(2)L')
    return dict(seed='(0,0,AC sin(x)cos(y))', cooling_eigenvalue=2,
        complete_seed_pressure='0', complete_seed_nonlinearity='0',
        fourth_moment='9(AC)^4/64', complete_thermal='-9(AC)^4/32',
        star_bound='L=|AC|', hessian_Frobenius_bound='sqrt(2)L',
        scope='The planar seed is the actual q prime(0); later generated modes are retained, not set to zero.')


def all_control_prices():
    require(DECAY_CONSTANT == gap.DECAY_CONSTANT,
            'GGO3: reuse the complete mean-zero passive propagator constant')
    require(3*DECAY_CONSTANT*(RELATIVE_RADIUS+3*STRAIN_THRESHOLD) == Q(1, 11520),
            'GGO3: the entire all-control Duhamel distance has one fixed conservative radius')
    L, d = sym.symbols('L d', positive=True)
    error = 27*(2*L+d)*d*((L+d)**2+L*L)
    require(sym.expand(error-(108*L**3*d+162*L**2*d**2+108*L*d**3+27*d**4)) == 0
            and 108+162+108+27 == 405,
            'GGO3: retain the complete ambient pressure and gradient thermal error')
    z = sym.symbols('z', nonnegative=True)
    require(sym.expand((1-z*z)-(1-z)*(1+z)) == 0
            and Q(405, 4)*Q(1, 11520)/Q(9, 32) == Q(1, 32),
            'GGO3: integration pays slower leaked modes on EVERY cooling horizon')
    # With z=exp(-4b), baseline -a0(1-z^2)/8 and error
    # at most a0(1-z)/32 leave at least 3a0(1-z^2)/32.
    require(sym.expand((1-z*z)/8-(1-z)/32-3*(1-z*z)/32)
            == sym.expand(z*(1-z)/32),
            'GGO3: the accumulated gap is nonnegative for the entire interval 0<=z<=1')
    return dict(fixed_decay_constant=DECAY_CONSTANT,
        strain_threshold=str(STRAIN_THRESHOLD), relative_state_radius=str(RELATIVE_RADIUS),
        state='Ambient mean-zero f+e0, f=(0,0,AC sin(x)cos(y)), L=|AC|>0, star(e0)<L/26542080',
        propagator='star(T_B(s,t)g)<=384 exp(xi)exp(-(s-t))star(g), mean(g)=0',
        source='star(B.grad f)<=3L W1(B); retain drift gradient and complete seed Hessian',
        whole_history_distance='star(w_s-exp(-2s)f)<=d exp(-s), d=1152(epsilon+3Lxi)<=L/11520',
        thermal_error='abs(h(w_s)-h(exp(-2s)f))<=405L^3 d exp(-4s)',
        every_horizon='G_B(f+e0)<=-(3a0/32)(1-exp(-8b))<0 for EVERY b>0 and EVERY admissible smooth passive policy; a0=9L^4/32',
        flat_value='V_xi=0 and Dminus_xi=0 on the open mean-zero star neighborhood, for ALL 0<=xi<=1/79626240',
        caution='Instantaneous late thermal negativity is NOT asserted. Slower modes can be generated; only the entire accumulated cost is compared.',
        trust='Exact gap constants and operator prices; Nash/Bernstein/Duhamel, all-policy comparison and flat-value conclusion are analytic, periodic only.')


def ambient_checks():
    w = unit_seed()
    B = c.cosine_vector((0, 2, 1), (1, 0, 0), 1)
    perturbation = add(f.fixture(), f.grad(f.dot(f.fixture(), f.fixture())))
    require(any(rc.divergence(perturbation)),
            'GGO4: value comparisons retain non-solenoidal ambient state directions')
    perturbation = scale(Q(1, 10**10)/max(1, gap.star_bound(perturbation)), perturbation)
    d = gap.star_bound(perturbation)
    require(d < RELATIVE_RADIUS,
            'GGO4: the complete ambient fixture is in the certified geometric radius')
    h0, h1 = gap.thermal(w), gap.thermal(add(w, perturbation))
    require(abs(h1-h0) <=405*d and h1 < h0/2,
            'GGO4: complete ambient pressure and gradient cost obey the stated initial error price')
    identities = gap.complete_passive_identities(add(w, perturbation), B)
    return dict(ambient_star_bound=str(d), complete_seed_heat=str(h0),
        complete_ambient_heat=str(h1), full_passive_operator_identities=identities,
        scope='Exact initial ambient and passive operators; these fixtures are not presented as later seams of the original NS history.')


def complete_work(q, order=9):
    """Cubic adjoint receiver paired with the complete quadratic NS source."""
    require(not any(q[0]) and not any(rc.bilinear(q[1], q[1])),
            'GGO5: zero initial generated state and planar self-source justify the time-degree bound')
    cap = order-3
    rows = q+[ZERO]*max(0, cap+1-len(q))
    sq = [f.add(*(f.dot(rows[j], rows[n-j]) for j in range(n+1))) for n in range(cap+1)]
    pp = [f.tensor_pressure([[f.add(*(f.mul(rows[j][a], rows[n-j][b]) for j in range(n+1)))
                             for b in range(3)] for a in range(3)]) for n in range(cap+1)]
    b = [f.add(f.scale(Q(1, 2), s), p) for s, p in zip(sq, pp)]
    adj = list(map(heat.bh.adjoint, b))
    dual = [add(*([f.mul(f.add(sq[j], f.scale(6, b[j])), v) for v in rows[n-j]]
                  for j in range(n+1)),
                *(scale(12, f.matvec(adj[j], rows[n-j])) for j in range(n+1)))
            for n in range(cap+1)]
    nonlinear = [add(*(rc.bilinear(rows[j], rows[n-j]) for j in range(n+1)))
                 for n in range(cap+1)]
    return [sum((heat.vector_pair(dual[j], nonlinear[n-j])
                 for j in range(max(3, n-cap), min(n, cap)+1)), f.ZERO)
            for n in range(order+1)]


def independent_work(q):
    """Different quartic-product differentiation, retaining every output."""
    ser = heat.se.Series(9)
    rows = q+[ZERO]*(10-len(q))
    source = ser.bilinear(rows, rows)
    s, p = ser.dot(rows, rows), ser.pressure(rows, rows)
    ds, dp = ser.scale(2, ser.dot(rows, source)), ser.scale(2, ser.pressure(rows, source))
    terms = dict(moment=[2*z for z in ser.pair(s, ds)],
        moment_pressure=[3*z for z in ser.pair(s, dp)],
        pressure_moment=[3*z for z in ser.pair(p, ds)],
        pressure_square=[6*z for z in ser.pair(p, dp)])
    work = [sum((row[n] for row in terms.values()), f.ZERO) for n in range(10)]
    return work, terms


def original_histories():
    ring = f.QQ_I.poly_ring('A', 'B', 'C', 'nu'); A, B, C, nu = ring.gens
    u0 = add(scale(A, old.original(1, 0, 0)), scale(B, old.original(0, 1, 0)),
             scale(C, old.original(0, 0, 1)))
    u = old.coefficient_jets(u0, nu, 5)
    a = [scale((-nu)**n/Q(factorial(n)), u0) for n in range(6)]
    q = [add(x, scale(-1, y)) for x, y in zip(u, a)]
    accepted.generated_recurrences(a, q, nu)
    rc.equal_vectors(q[1], scale(A*C, unit_seed()),
            'GGO5: the seed comes from the original full NS equation, without an inserted parent')
    work = complete_work(q)
    require(all(not z for z in work[:9]) and not(work[9]+RETURN_CONSTANT*A**6*B**2*C**6),
            'GGO5: the complete degree-nine intrinsic return is negative for ALL nondegenerate independent amplitudes')
    show = lambda z: str(sym.factor(ring.to_sympy(ring.convert(z))))
    fixtures = []
    for amps, viscosity in [((1,1,1), Q(1,500)), ((3,1,1), Q(1,5000)),
                           ((1,3,2), Q(2,7)), ((2,-1,3), Q(2,7)), ((0,2,3), Q(1,5))]:
        # This separate derivative recurrence reconstructs canonical pressure
        # and its gradient explicitly, rather than projecting advection.
        initial = old.original(*amps)
        derivatives, _ = heat.se.sp.cy.velocity_time_jets(initial, viscosity, 5)
        uu = [scale(Q(1, factorial(n)), row) for n, row in enumerate(derivatives)]
        aa = [scale(Q((-viscosity)**n, factorial(n)), initial) for n in range(6)]
        qq = [add(x, scale(-1, y)) for x, y in zip(uu, aa)]
        for row in uu+aa+qq: c.physical(row)
        accepted.generated_recurrences(aa, qq, viscosity)
        actual, terms = independent_work(qq)
        adjoint = complete_work(qq)
        expected = -RETURN_CONSTANT*Q(amps[0])**6*Q(amps[1])**2*Q(amps[2])**6
        require(all(not z for z in actual[:9]) and not(actual[9]-expected)
                and all(not(x-y) for x,y in zip(actual,adjoint)),
                'GGO6: independent full pressure-gradient histories and quartic variations reconstruct every work coefficient')
        fixtures.append(dict(amplitudes=list(amps), nu=str(viscosity),
            coefficients=list(map(str, actual)), generated_modes=list(map(cc.mode_count, qq)),
            complete_degree9_terms={name:str(row[9]) for name,row in terms.items()}))
        print('Complete independent original recurrence checked: '+str(amps), flush=True)
    return dict(degrees=list(range(10)), formal_coefficients=list(map(show, work)),
        generated_modes=list(map(cc.mode_count, q)), generated_recurrence_orders=list(range(5)),
        full_NS_coefficient_depth=5, independent_pressure_gradient_histories=fixtures,
        no_unavailable_coefficient='Work is quintic and q0=0, so degree<=9 uses q1 through q5 only. Complete spatial convolutions are retained.',
        physical_transfer='For every fixed ABC!=0 and nu>0, smooth local NS evolution gives a strictly negative actual work on one original short interval. The Taylor/PDE transfer is analytic.')


def physical_joint_payment():
    return dict(original_data='u0=(A cos(y)+B cos(z),0,C cos(x)), ABC!=0, all finite independent amplitudes, nu>0',
        full_generated_fluid='a=exp(nu t Delta)original u0, q=u-a, q0=0; every generated mode, pressure, parent and phase retained',
        original_short_bank='Xi_a,H<= (|A|+|B|+|C|)H; choose ONE original H0 with H0<=xi_g/(|A|+|B|+|C|)',
        evolving_geometry='q(t)/t tends in star norm to f=(0,0,AC sin(x)cos(y)); on a sufficiently short original interval it stays in the flat cone. No permanent planar geometry is assumed.',
        same_current_value='Quartic homogeneity transfers the ALL-policy flat neighborhood to q(t); V_xi(t)(q(t))=0 and Dminus_xi(t)(q(t);N(q(t)))=0 for the ACTUAL remaining original budget.',
        complete_joint_bill='P_a=DJ_q[N(q)]=-13347456875279 A^6 B^2 C^6 t^9/23367487118976000+O(t^10)<0 on one original short interval',
        original_reserve='Sigma_a=beta_a[Jq+V_xi(q)+kappa], kappa=||u0||4^4/4; Sigma_a(t)+integral_0^t beta_a Dfull(q)<=kappa on EVERY same-original prefix t<=H0',
        zero_additional_allowance='RH0=0, theta=0 on THIS original short interval; no restarted credit or later seam is supplied',
        no_finite_horizon_family_claim='For a prescribed longer H, its larger original bank need not satisfy xi_g. The same stochastic value is NOT assigned a zero correction there.',
        open='Entire later joint history at every prescribed finite horizon, complete coupled-family continuation, general data, changing scales and R3 transfer remain OPEN.',
        forcing='External forcing adds a separate full stock/value source. Passive comparison policies are not forces applied to the actual fluid.',
        trust='Analytic all-policy comparison, stochastic identification, local NS Taylor transfer and reserve payment, supported by complete exact operators and independent time recurrences. Not newly Lean-certified.')


def main(args):
    inputs()
    seed, prices, ambient = leading_geometry(), all_control_prices(), ambient_checks()
    print('Complete seed, ambient operators and all-horizon constants checked', flush=True)
    original = original_histories()
    result = dict(leading_generated_geometry=seed, all_control_accumulated_gap=prices,
        ambient_complete_checks=ambient, actual_original_histories=original,
        analytic_current_joint_onset=physical_joint_payment(),
        input_receipt_sha256=INPUT_PIN, source_sha256=c.digest(Path(__file__)),
        original_short_joint_depletion_analytic=True, complete_independent_family_paid=False,
        arbitrary_history_paid=False, new_Lean_PDE_certificate=False,
        trust='Exact full pressure/passive operators, conservative scalar prices and independent original NS recurrences; physical all-policy and actual short-interval payment are analytic. Later original payment remains OPEN.')
    result['dependencies_sha256'] = dict(sorted((p.name, c.digest(p)) for mod in tuple(sys.modules.values())
        if (name := getattr(mod, '__file__', None)) and (p := Path(name).resolve()).parent == ROOT
        and p != Path(__file__).resolve()))
    target = Path(__file__).with_name('generated_geometric_onset_results.json')
    encoded = json.dumps(result, indent=2)+'\n'
    if args.write_results: target.write_text(encoded)
    else: require(target.read_text() == encoded, 'GGO7: fresh replay matches every accepted receipt byte')
    print(json.dumps(dict(status='Complete generated geometric onset checked',
        source_sha256=result['source_sha256'], independent_histories=len(original['independent_pressure_gradient_histories']),
        formal_return=original['formal_coefficients'][-1], full_family_paid=False), indent=2), flush=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__); parser.add_argument('--write-results', action='store_true')
    main(parser.parse_args())
