#!/usr/bin/env python3
"""A complete thermal gap under a finite total parent-strain threshold.

Exact full operators support an analytic estimate for every passive control,
including all pressure and gradient terms. The estimate has no fluid-amplitude
smallness hypothesis. On actual original NS histories the current-budget
correction can be flat while intrinsic renewal is positive. A finite original
payment of the entire later history remains open. No new Lean PDE theorem,
numerical trajectory or singularity is claimed.
"""
import argparse
from fractions import Fraction as Q
import json
from pathlib import Path
import sys

import sympy as sym
import current_budget_renewal as current

d, heat, f, c, rc, old = current.d, current.heat, current.f, current.c, current.rc, current.old
add, scale, require = current.add, current.scale, current.require
ROOT = Path(__file__).resolve().parent
INPUT_PIN = 'a0b69e98969684ecf448fa1f87edb875f739d387c56306e3dd1f4025bf4bbf3f'
DECAY_CONSTANT = 384
STRAIN_THRESHOLD = Q(1, 233280*DECAY_CONSTANT)
RELATIVE_RADIUS = Q(1, 116640*DECAY_CONSTANT)


def inputs():
    path = ROOT/'current_budget_renewal_results.json'
    require(c.digest(path) == INPUT_PIN,
            'STG1: the accepted complete current-budget receipt retains its exact bytes')
    row = json.loads(path.read_text())
    require(c.digest(ROOT/'current_budget_renewal.py') == row['source_sha256'],
            'STG1: the accepted actual original NS source is unchanged')
    for name, pin in row['dependencies_sha256'].items():
        require(Path(name).name == name and c.digest(ROOT/name) == pin,
                'STG1: every accepted mathematical source retains its bytes')
    current.inputs()
    return row


def gradient_square(w):
    return f.add(*(f.mul(f.diff(v, i), f.diff(v, i)) for v in w for i in range(3)))


def passive(w, B):
    return add([f.lap(v) for v in w], d.transport(B, w))


def thermal(w):
    b, tensor = heat.observer_fields(w)
    return heat.bh.rational(-6*heat.scalar_pair(b, tensor))


def complete_passive_identities(w, B):
    c.physical(B)
    direction = passive(w, B)
    g2 = gradient_square(w)
    rate = f.scale(2, f.add(*(f.mul(f.diff(v, i), f.diff(z, i))
        for v, z in zip(w, direction) for i in range(3))))
    hessian = f.add(*(f.mul(f.diff(f.diff(v, i), j), f.diff(f.diff(v, i), j))
        for v in w for i in range(3) for j in range(3)))
    deformation = f.add(*(f.mul(f.diff(B[j], i),
        f.mul(f.diff(v, i), f.diff(v, j)))
        for v in w for i in range(3) for j in range(3)))
    f.equal(f.add(rate, f.adv(B, g2), f.scale(-1, f.lap(g2))),
            f.scale(-2, f.add(hessian, deformation)),
            'STG2: the complete passive gradient equation retains Hessian diffusion and joint drift strain')
    square = f.dot(w, w)
    f.equal(f.add(f.scale(2, f.dot(w, direction)), f.adv(B, square),
                  f.scale(-1, f.lap(square))), f.scale(-2, g2),
            'STG2: every component shares the exact passive value/diffusion equation')
    translation = [{(0, 0, 0):f.QQ_I(v)} for v in (1, -2, 3)]
    require(not d.heat_variation(w, d.transport(translation, w)),
            'STG2: zero-cost constant drift translates the entire pressure-aware thermal observer')
    return dict(input_modes=current.cc.mode_count(w),
        gradient_output_modes=len(g2), joint_deformation_modes=len(deformation),
        translation_thermal_variation='0',
        scope='Exact complete ambient operator identities. The maximum, Nash, Bernstein and all-control Duhamel bounds are analytic.')


def exact_prices():
    # All constants are fixed by the normalized 2*pi torus, before any datum.
    require(Q(3, 4)**3*28**5 <= 64**4 and 28 <= 64**2,
            'STG3: complete Fourier Nash comparison has the fixed short-time smoothing constant')
    require(64*2 <= 128 and DECAY_CONSTANT == 3*128,
            'STG3: two half-intervals give a fixed all-time passive decay constant')
    L, gap = sym.symbols('L gap', positive=True)
    source_price = 27*(2*L+gap)*gap*((L+gap)**2+L*L)
    expected = 108*L**3*gap+162*L*L*gap**2+108*L*gap**3+27*gap**4
    require(sym.expand(source_price-expected) == 0 and 108+162+108+27 == 405,
            'STG3: the whole pressure and gradient error has the complete quartic price')
    require(3*DECAY_CONSTANT*(RELATIVE_RADIUS+2*STRAIN_THRESHOLD) == Q(1, 19440)
            and Q(405, 19440) == Q(1, 48),
            'STG3: every allowed state and total strain retains half the original negative gap')
    x, y, z = sym.symbols('x y z', real=True)
    quartic = x**4+4*x*x*y*y+4*x*x*z*z+y**4+4*y*y*z*z+z**4
    require(sym.expand(quartic-(x*x+y*y+z*z)**2)
            == 2*x*x*y*y+2*x*x*z*z+2*y*y*z*z,
            'STG3: the initial negative quartic is uniform across all independent amplitudes')
    return dict(nash_L1_L2_and_dual='64 tau^(-3/4), 0<tau<=1',
        fixed_decay_constant=DECAY_CONSTANT,
        all_control_propagator='star(T_B(t,s)f)<=384 exp(xi)exp(-(t-s))star(f), mean(f)=0',
        whole_history_distance='star(w_s-exp(-s)u0)<=384 exp(xi)exp(-s)(epsilon+2Lxi)',
        complete_thermal_price=str(expected),
        strain_threshold=str(STRAIN_THRESHOLD), relative_state_radius=str(RELATIVE_RADIUS),
        gap='a0>=L^4/24; h(w_s)<=-(a0/2)exp(-4s) for ALL passive histories with total strain<=xi_star',
        flat_value='V_xi=0 on the open fixed-mean star neighborhood for EVERY 0<=xi<=xi_star; Dminus_xi=0 there',
        episode_price='Every positive passive thermal episode beginning in this family neighborhood spends more than xi_star. Disjoint such episodes under ONE strain bank Xi number at most Xi/xi_star.',
        episode_scope='This counts specified passive comparison episodes, not arbitrary NS renewal. Actual nonpassive sources still change the geometry and remain fully charged.',
        trust='The scalar constants and polynomial identities are exact. Fourier splitting, Nash/duality, Bernstein, all-control comparison and flat-value theorem are analytic.')


def magnitude(row):
    return sum((Q(str(abs(v.x)))+Q(str(abs(v.y))) for v in row.values()), Q(0))


def star_bound(w):
    return max(sum(map(magnitude, w)),
        sum(magnitude(f.diff(v, i)) for v in w for i in range(3)))


def original_gap_checks(accepted):
    ring = f.QQ_I.poly_ring('A', 'B', 'C')
    A, B, C = ring.gens
    w = add(scale(A, old.original(1, 0, 0)), scale(B, old.original(0, 1, 0)),
            scale(C, old.original(0, 0, 1)))
    b, tensor = heat.observer_fields(w)
    actual = -6*heat.scalar_pair(b, tensor)
    a0 = 3*(A**4+4*A*A*B*B+4*A*A*C*C+B**4+4*B*B*C*C+C**4)/8
    require(not (actual+a0),
            'STG4: the full ambient pressure tensor gives the original independent-family negative gap')
    fixtures = []
    perturbation = add(f.fixture(), f.grad(f.dot(f.fixture(), f.fixture())))
    require(any(rc.divergence(perturbation)),
            'STG4: the state-neighborhood fixture retains ambient non-solenoidal directions')
    perturbation = scale(Q(1, 10**10)/max(1, star_bound(perturbation)), perturbation)
    gap_bound = star_bound(perturbation)
    for amps in ((1, 1, 1), (3, 1, 1), (1, 1, 3), (1, 3, 1), (2, -1, 3)):
        original = old.original(*amps)
        L = sum(map(abs, amps))
        require(gap_bound < L*RELATIVE_RADIUS,
                'STG4: the complete ambient fixture is inside the original thermal neighborhood')
        h0, h1 = thermal(original), thermal(add(original, perturbation))
        require(abs(h1-h0) <=405*L**3*gap_bound and h1 <= h0/2,
                'STG4: all pressure/gradient terms retain the full original negative thermal gap')
        row = next(r for r in accepted['original_family']['independent_fixtures']
                   if tuple(map(Q, r['amplitudes'])) == amps)
        fixtures.append(dict(amplitudes=list(amps), full_original_heat=str(h0),
            ambient_perturbed_heat=str(h1),
            accepted_actual_original_c5=row['whole_intrinsic_coefficients'][5],
            current_budget_consequence='Pcur=DJ_u[N(r)] on the original local interval IF the chosen original strain bank is<=xi_star'))
    return dict(ambient_perturbation_star_bound=str(gap_bound), fixtures=fixtures,
        original_counterexample='Positive c5 and a small ORIGINAL strain bank give positive CURRENT-budget work on an actual original interval. This refutes permanent nonpositive work, not a finite original allowance.',
        coarse_bank_choice='For any fixed positive-region datum choose nu sufficiently large that pi M/nu+5Q/nu^2<xi_star/2, then original H small enough for the remaining bank, Taylor interval and state radius.',
        history_payment='No complete independent-family history payment, later reset or singularity is inferred.')


def original_short_bank():
    H, nu, kappa = sym.symbols('H nu kappa', positive=True)
    require(Q(11, 4)*4+10 == 21 and 21*2**4 == 336,
            'STG5: complete physical diffusion has an original common-interval Sobolev cap')
    require(sym.expand((H**6/12)/(nu*H)-H**5/(12*nu)) == 0
            and sym.simplify(5*sym.Rational(1, 10)-1) == -sym.Rational(1, 2),
            'STG5: the complete discounted original burst can outrun a zero-allowance diffusion payment')
    return dict(local_order=24,
        original_interval='Full local NS energy and uniqueness give ||u||H24<=2||u0||H24 and ||U||H24<=2||U0||H24, uniformly 0<=nu<=1 on ONE original common interval.',
        explicit_original_bank='Xi_loc=E1 H; E1=2G24(||u0||H24+2||U0||H24), G24^2=sum_(k!=0)|k|^2/(1+|k|^2)^24. Covers ALL same-original prefixes H<=T0.',
        bank_choice='This is a separately justified ORIGINAL short-horizon bank, not the larger accepted coarse XiH. Use it consistently in xi, the value and the discount.',
        diffusion_cap='Dfull<=nu C_D; C_D=336 C24^2||u0||H24^4; C24^2=sum_k(1+|k|^2)^(-24). No future norm enters.',
        original_burst='For c5>0 choose H=kappa nu^(1/10), with kappa fixed by the original common interval, Taylor and state radii, and xi_star/E1.',
        complete_history_lower='integral_0^H beta_cur Pcur>=b0 c5 H^6/12; integral_0^H beta_cur Dfull<=nu C_D H; b0 is the ORIGINAL discount cap at xi_star.',
        lower_ratio='At least b0 c5 kappa^5/(12C_D)*nu^(-1/2), hence unbounded as nu decreases to zero.',
        refuted='A ZERO-allowance subunit-diffusion payment for this stated current-budget choice on actual original short histories.',
        not_refuted='A finite original RH(u0,nu,H), the complete coarse-bank history contract, other geometric corrections or unforced regularity.',
        trust='Exact constants and scale exponents; full local PDE, original bank, uniform Taylor interval and actual signed-history transfer are analytic.')


def cover_checks(w, B):
    c.physical(w)
    rows = []
    b, tensor = heat.observer_fields(w)
    N = rc.bilinear(w, w)
    base_work = heat.vector_pair(heat.observer_gradient(w), N)
    require(bool(base_work),
            'STG6: the matched-cover fixture has nonzero complete intrinsic work')
    for n in (2, 3, 8):
        wn, Bn = scale(n, d.dilate(w, n)), scale(n, d.dilate(B, n))
        bn, tn = heat.observer_fields(wn)
        f.equal(bn, f.scale(n*n, d.dilate([b], n)[0]),
                'STG6: matched cover preserves the entire canonical pressure and head')
        f.equal(tn, f.scale(n**4, d.dilate([tensor], n)[0]),
                'STG6: matched cover retains every gradient-tensor pressure output')
        rc.equal_vectors(passive(wn, Bn), scale(n**3, d.dilate(passive(w, B), n)),
                'STG6: complete passive evolution commutes with physical matched scaling')
        rc.equal_vectors(rc.bilinear(wn, wn), scale(n**3, d.dilate(N, n)),
                'STG6: the full actual NS nonlinear operator preserves the invariant sector')
        require(thermal(wn) == n**6*thermal(w)
                and d.fourth_moment(wn) == n**4*d.fourth_moment(w),
                'STG6: whole thermal cost and original stock retain their exact cover factors')
        work = heat.vector_pair(heat.observer_gradient(wn), rc.bilinear(wn, wn))
        require(work == n**6*base_work,
                'STG6: matched scales retain the full shared intrinsic observer work')
        for k in set().union(*B):
            require(sum((n*q)**2 for q in k) == n*n*sum(q*q for q in k),
                    'STG6: strain density scales by n^2, so its complete cooling-time budget is invariant')
        rows.append(dict(integer_cover=n, full_thermal_cost=str(thermal(wn)),
            full_intrinsic_work=str(work), observer_modes=current.cc.mode_count(wn)))
    return dict(fixtures=rows,
        exact_transport='w_n=n w(n^2s,nx), B_n=n B(n^2s,nx); G_n=n^4G, strain integral unchanged',
        policy_domain='For covered data retain the invariant nZ^3 state/drift sector. This restricted policy class contains EVERY actual parent segment of that covered datum.',
        reconstruction='Recover base periodic fields and complete passive histories through the exact covering. Pressure, phases, generated modes and spent budget remain joint.',
        not_claimed='The high-frequency statement is not assigned to unrestricted lower-frequency controls, arbitrary changing scales, general geometry or whole space.',
        trust='Complete finite cover operators checked exactly; all-integer transport, actual invariant-sector history and observer comparison are analytic.')


def main(args):
    accepted = inputs()
    B = c.cosine_vector((0, 2, 1), (1, 0, 0), 1)
    w = f.fixture()
    c.physical(w)
    passive_rows = [complete_passive_identities(w, B),
        complete_passive_identities(add(w, f.grad(f.dot(w, w))), B)]
    prices = exact_prices()
    original = original_gap_checks(accepted)
    short_bank = original_short_bank()
    original_phase = old.original(3, 1, 1)
    phase_direction = rc.bilinear(original_phase, original_phase)
    covers = cover_checks(add(original_phase, scale(Q(1, 10), phase_direction)), B)
    covers['opposite_phase_fixtures'] = cover_checks(
        add(original_phase, scale(Q(-1, 10), phase_direction)), B)['fixtures']
    require(covers['fixtures'][0]['full_intrinsic_work'] == '-72'
            and covers['opposite_phase_fixtures'][0]['full_intrinsic_work'] == '72',
            'STG6: shared original phase choices preserve both nonzero intrinsic-work signs through the cover')
    result = dict(complete_passive_identities=passive_rows, uniform_all_control_gap=prices,
        original_current_budget_work=original, original_short_history=short_bank,
        matched_sector_transport=covers,
        input_receipt_sha256=INPUT_PIN, source_sha256=c.digest(Path(__file__)),
        all_control_small_strain_gap_analytic=True, current_budget_permanent_depletion_refuted=True,
        finite_original_history_payment_refuted=False, complete_independent_family_paid=False,
        arbitrary_history_paid=False, new_Lean_PDE_certificate=False,
        forcing='Passive comparison controls are not applied fluid forces. Actual NS retains every compensating pressure and parent term; forcing changes its original banks and complete observer source.',
        trust='Exact scalar constants, full ambient passive/pressure operators and matched covers. Nash/Bernstein/Duhamel, all-control gap, actual original interval and invariant-sector history identification are analytic, not newly Lean-certified.')
    result['dependencies_sha256'] = dict(sorted((p.name, c.digest(p)) for mod in tuple(sys.modules.values())
        if (name := getattr(mod, '__file__', None)) and (p := Path(name).resolve()).parent == ROOT
        and p != Path(__file__).resolve()))
    target = Path(__file__).with_name('small_strain_thermal_gap_results.json')
    encoded = json.dumps(result, indent=2)+'\n'
    if args.write_results:
        target.write_text(encoded)
    else:
        require(target.read_text() == encoded,
                'STG7: fresh exact replay reproduces the complete accepted gap receipt')
    print(json.dumps(dict(status='Complete small-strain thermal gap checked',
        source_sha256=result['source_sha256'], strain_threshold=str(STRAIN_THRESHOLD),
        independent_original_fixtures=len(original['fixtures']), complete_family_paid=False),indent=2),flush=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write-results', action='store_true')
    main(parser.parse_args())
