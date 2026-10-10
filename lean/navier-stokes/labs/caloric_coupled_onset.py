#!/usr/bin/env python3
"""Complete caloric renewal created by the original coupled NS parents.

Translation and degeneracy explain the degree-thirteen pressure forecast.
The complete actual source reverses the favorable intrinsic return, while
the lower-order physical diffusion pays the original short-time burst.
Full cold-history payment remains open; physical transfers are analytic.
"""
import argparse
import json
from fractions import Fraction as Q
from math import factorial
from pathlib import Path

import sympy as sym
import caloric_forecast_boundary as incoming

cp = incoming.cp
f, c, rc, heat, old, p = cp.f, cp.c, cp.rc, cp.heat, cp.old, cp.p
add, scale, require = cp.add, cp.scale, cp.require
ROOT = Path(__file__).resolve().parent
INPUT_PIN = 'aa2c7e9f0d05979839eb7df7e6e3a19ae0cd40ab4f220c4f0f20943f5b8753c5'
PROFILE = {12: Q(17,35831808), 16: Q(38593283,9045739929600),
           20: Q(301718059,244376317785600), 24: -Q(1020089053,481233364254720)}
ZERO = [{},{},{}]


def inputs():
    path = ROOT/'caloric_forecast_boundary_results.json'
    require(c.digest(path) == INPUT_PIN,
            'CCO1: the accepted complete heat-boundary contract is unchanged')
    row = json.loads(path.read_text())
    require(c.digest(ROOT/'caloric_forecast_boundary.py') == row['source_sha256'],
            'CCO1: the accepted symmetry, full source and original heat price retain their bytes')
    for name,pin in row['dependencies_sha256'].items():
        require(Path(name).name == name and c.digest(ROOT/name) == pin,
                'CCO1: every incoming mathematical source remains pinned')
    incoming.inputs()
    return row


def real_profile(row):
    result = {}
    for k,v in row.items():
        if hasattr(v,'terms'):
            require(all(not a.y for _,a in v.terms()),
                    'CCO2: every formal Gaussian-polynomial heat coefficient is real')
            result[k] = v
        else:
            require(not v.y, 'CCO2: every complete heat coefficient is real')
            result[k] = v.x
    return result


def combined_profiles(jets, initial, nu):
    q = [add(v,scale(-(-nu)**n/Q(factorial(n)),initial)) for n,v in enumerate(jets)]
    departure = [p.departure(v) for v in q]
    require(not any(departure[0]) and not any(departure[1]),
            'CCO2: the complete actual original departure starts at degree two')
    r = {n:list(map(cp.lift,departure[n])) for n in range(2,6)}
    square = {n:cp.plus(*(cp.dot(r[j],r[n-j]) for j in r if n-j in r))
              for n in range(4,8)}
    pressure = {n:cp.plus(*(cp.pressure(r[j],r[n-j]) for j in r if n-j in r))
                for n in range(4,8)}
    receiver = {n:[cp.plus(*(cp.mul(square[j],r[n-j][k]) for j in square if n-j in r))
                   for k in range(3)] for n in range(6,10)}
    work = {}
    for n in range(10,14):
        gradient = cp.times(-4,cp.plus(*(cp.vector_pair(
            receiver[j],[cp.diff(pressure[n-j],k) for k in range(3)])
            for j in receiver if n-j in pressure)))
        scalar = cp.times(4,cp.plus(*(cp.pair(pressure[j],cp.plus(*(
            cp.diff(receiver[n-j][k],k) for k in range(3))))
            for j in pressure if n-j in receiver)))
        require(gradient == scalar,
                'CCO2: complete pressure-gradient and pressure-divergence heat profiles agree')
        work[n] = real_profile(gradient)

    # The full noncaloric source is R N(u), not N(r) or N(H_tau r).
    eta = {}
    for n in range(1,5):
        eta[n] = add(scale(n+1,departure[n+1]),
                     scale(-nu,[f.lap(v) for v in departure[n]]))
        nonlinear = p.departure(add(*(rc.bilinear(jets[j],jets[n-j])
                                    for j in range(n+1))))
        rc.equal_vectors(eta[n],nonlinear,
                         'CCO3: every complete original NS parent reconstructs the noncaloric source')
    xi = {n:list(map(cp.lift,z)) for n,z in eta.items()}
    cross = {n:cp.plus(*(cp.dot(r[j],xi[n-j]) for j in r if n-j in xi))
             for n in range(3,7)}
    pressure_change = {n:cp.times(2,cp.plus(*(cp.pressure(r[j],xi[n-j])
                                          for j in r if n-j in xi)))
                       for n in range(3,7)}
    receiver_change = {n:[cp.plus(
        cp.times(2,cp.plus(*(cp.mul(cross[j],r[n-j][k]) for j in cross if n-j in r))),
        cp.plus(*(cp.mul(square[j],xi[n-j][k]) for j in square if n-j in xi)))
        for k in range(3)] for n in range(5,9)}
    variation,legs = {},{}
    for n in range(9,13):
        first = cp.times(-4,cp.plus(*(cp.vector_pair(
            receiver_change[j],[cp.diff(pressure[n-j],k) for k in range(3)])
            for j in receiver_change if n-j in pressure)))
        second = cp.times(-4,cp.plus(*(cp.vector_pair(
            receiver[j],[cp.diff(pressure_change[n-j],k) for k in range(3)])
            for j in receiver if n-j in pressure_change)))
        total = cp.plus(first,second)
        scalar = cp.times(4,cp.plus(
            cp.plus(*(cp.pair(pressure[j],cp.plus(*(cp.diff(receiver_change[n-j][k],k)
                    for k in range(3)))) for j in pressure if n-j in receiver_change)),
            cp.plus(*(cp.pair(pressure_change[j],cp.plus(*(cp.diff(receiver[n-j][k],k)
                    for k in range(3)))) for j in pressure_change if n-j in receiver))))
        require(total == scalar,
                'CCO3: both changing receiver and changing pressure reconstruct the complete variation')
        variation[n] = real_profile(total)
        legs[n] = dict(receiver=real_profile(first),pressure=real_profile(second))
    return departure,work,variation,legs


def encode(profile):
    return {str(k):str(v) for k,v in sorted(profile.items())}


def symbolic_family():
    ring = f.QQ_I.poly_ring('A','B','C','nu')
    A,B,C,nu = ring.gens
    initial = add(scale(A,old.original(1,0,0)),scale(B,old.original(0,1,0)),
                  scale(C,old.original(0,0,1)))
    jets = old.coefficient_jets(initial,nu,5)
    departure,work,variation,legs = combined_profiles(jets,initial,nu)
    for n in range(2,6):
        for component in departure[n]:
            for z in component.values():
                require(all(min(m[:3]) >= 1 and sum(m) == n+1 for m,_ in z.terms()),
                        'CCO4: every complete departure term uses all three original parents and has its full NS degree')
    require(all(not work[n] for n in range(10,13)),
            'CCO4: the complete heat forecast vanishes through degree twelve')
    require(work[13] == {k:A**6*B**6*C**6*v for k,v in PROFILE.items()},
            'CCO4: one exact heat law governs every independent amplitude and viscosity')
    unit_r2 = p.departure(old.coefficient_jets(old.original(1,1,1),Q(0),2)[2])
    rc.equal_vectors(departure[2],scale(A*B*C,unit_r2),
                     'CCO4: one exact leading geometry serves every independent amplitude')
    require(all(not variation[n] for n in range(9,12))
            and variation[12] == {k:13*A**6*B**6*C**6*v for k,v in PROFILE.items()},
            'CCO4: all actual generated parents give the complete leading noncaloric variation')
    show = lambda z:str(sym.factor(ring.to_sympy(ring.convert(z))))
    print('Symbolic complete caloric forecast and actual noncaloric onset checked.',flush=True)
    return dict(forecast_degree_thirteen={str(k):show(v) for k,v in sorted(work[13].items())},
        full_variation_degree_twelve={str(k):show(v) for k,v in sorted(variation[12].items())},
        receiver_variation_degree_twelve={str(k):show(v) for k,v in sorted(legs[12]['receiver'].items())},
        pressure_variation_degree_twelve={str(k):show(v) for k,v in sorted(legs[12]['pressure'].items())},
        all_lower_forecasts_zero=True,all_lower_variations_zero=True,
        degree_coverage='Five r factors start at degree2; pressure through13 uses only r2..r5. Four r factors and eta starting at1 give variation through12 from the same complete jets. All Fourier outputs and individual input heat rates remain.')


def independent_histories():
    rows = []
    cases = [((1,1,1),Q(1,500)),((3,1,1),Q(1,5000)),((1,3,2),Q(2,7)),
             ((2,-1,3),Q(2,7)),((0,2,3),Q(1,5)),((2,0,3),Q(1,5)),((2,3,0),Q(1,5))]
    for amps,nu in cases:
        initial = old.original(*amps)
        derivatives,_ = heat.se.sp.cy.velocity_time_jets(initial,nu,5)
        jets = [scale(Q(1,factorial(n)),v) for n,v in enumerate(derivatives)]
        for v in jets:
            c.physical(v)
        departure,work,variation,legs = combined_profiles(jets,initial,nu)
        abc = Q(amps[0])*Q(amps[1])*Q(amps[2])
        require(all(not work[n] for n in range(10,13))
                and work[13] == {k:abc**6*v for k,v in PROFILE.items() if abc},
                'CCO5: independent canonical-pressure NS recurrence verifies every forecast heat rate')
        require(all(not variation[n] for n in range(9,12))
                and variation[12] == {k:13*abc**6*v for k,v in PROFILE.items() if abc},
                'CCO5: independent actual recurrence verifies the complete noncaloric variation')
        r2 = departure[2]
        intrinsic_source = rc.bilinear(r2,r2)
        rc.equal_vectors(intrinsic_source,p.departure(intrinsic_source),
                         'CCO5: the complete leading intrinsic source has zero selected planar component')
        forecast,intrinsic = cp.profile(r2,intrinsic_source)
        require(not forecast and intrinsic == ({20:-abc**6/Q(67584)} if abc else {}),
                'CCO5: the favorable intrinsic return survives while actual parents reverse the full sign')
        square = f.dot(r2,r2)
        diffusion = heat.bh.rational(f.ZERO+4*(Q(1,2)*heat.scalar_pair(
            f.dot(f.grad(square),f.grad(square)),{f.ORIGIN:f.QQ_I.one})
            +p.accepted.accepted.weighted_gradient_square(r2)))
        require(diffusion == Q(5,512)*abc**4,
                'CCO5: the actual physical diffusion keeps its lower degree-eight coefficient')
        if not abc:
            require(all(not any(v) for v in departure),
                    'CCO5: each independent degenerate family has zero complete departure through the full depth')
        rows.append(dict(amplitudes=list(amps),nu=str(nu),forecast_degree_thirteen=encode(work[13]),
            full_variation_degree_twelve=encode(variation[12]),intrinsic_variation_degree_twelve=encode(intrinsic),
            intrinsic_projection_preserved=True,diffusion_degree_eight_divided_by_nu=str(diffusion)))
        print('Independent complete caloric onset checked: '+str(amps),flush=True)
    return rows


def physical_contract():
    require(sum(PROFILE.values(),Q(0)) == cp.accepted.PRESSURE,
            'CCO6: the unsmoothed boundary is the accepted actual degree-thirteen pressure')
    positive = PROFILE[16]+PROFILE[24]
    require(positive == Q(5165368013,2406166821273600) > 0
            and PROFILE[12] > 0 and PROFILE[20] > 0,
            'CCO6: retaining the negative fastest mode gives a strictly positive profile at every heat time')
    integral = sum((v/Q(k) for k,v in PROFILE.items()),Q(0))
    require(integral == Q(262378144673,938405060296704000) > 0,
            'CCO6: the full infinite heat integral is an exact finite upper bound for each positive cold integral')
    require(13*PROFILE[20]+Q(1,67584) > 0,
            'CCO6: actual parent creation overcomes the favorable intrinsic return')
    require(Q(13)/(Q(5,512)/4) == Q(26624,5),
            'CCO6: complete cold renewal over physical residual diffusion has the stated original onset coefficient')
    return dict(profile=encode(PROFILE),physical_boundary=str(sum(PROFILE.values(),Q(0))),
        positive_lower_profile={str(k):str(v) for k,v in {12:PROFILE[12],16:positive,20:PROFILE[20]}.items()},
        infinite_heat_integral=str(integral),
        cold_integral='Phi_delta=sum_R c_R(1-exp(-R delta))/R>0 for every original 0<delta<=1; bounded by the stated infinite integral.',
        complete_actual_onset='P(Htau r(t))=(ABC)^6 t^13 F(tau)+O(t^14), uniformly on each compact heat interval; complete DP[Htau eta]=13(ABC)^6 t^12 F(tau)+O(t^13).',
        intrinsic_actual_onset='DP(Htau r)[Htau N(r)]=-(ABC)^6 t^12 exp(-20tau)/67584+O(t^13). All other actual parents must remain.',
        cold_stock='V_cold=(ABC)^6 Phi_delta t^13/nu+O(t^14); Lambda_cold=13(ABC)^6 Phi_delta t^12/nu+O(t^13). The original finite discount contributes at higher order.',
        first_payment='Lambda_cold/(Dr/4)=(26624/5)(ABC)^2 Phi_delta t^4/nu^2+O(t^5). At every finite nondegenerate independent amplitude and nu>0, original local Sobolev bounds give one original interval with Lambda_cold<=Dr/8 and no new intrinsic allowance. Degenerate families have r=0.',
        repeated_history='This is the original onset. Existing parents at a later seam invalidate a restart of the degree-thirteen argument; full cold renewal remains open.',
        selection_rule='Each r Taylor coefficient has factor ABC and joint amplitude/viscosity degree n+1; translation in x,y,z independently flips C,A,B while preserving P and R. Quintic pressure then has factor (ABC)^6, forcing degrees below13 to vanish.',
        trust='Exact complete symbolic and independent NS coefficients. Selection-rule interpretation, original local-flow transfer, remainder bounds and local cold payment are analytic, not newly Lean-certified.')


def main(args):
    row = inputs()
    formal,independent = symbolic_family(),independent_histories()
    contract = physical_contract()
    dependencies = dict(row['dependencies_sha256'])
    for name in ('caloric_forecast_boundary.py','caloric_forecast_boundary_results.json'):
        dependencies[name] = c.digest(ROOT/name)
    result = dict(source_sha256=c.digest(Path(__file__)),input_receipt_sha256=INPUT_PIN,
        formal_family=formal,independent_actual_histories=independent,physical_contract=contract,
        actual_original_local_cold_payment_analytic=True,all_independent_finite_amplitudes=True,
        complete_cold_history_paid=False,complete_independent_family_paid=False,
        arbitrary_history_paid=False,new_Lean_PDE_certificate=False,
        dependencies_sha256=dict(sorted(dependencies.items())))
    target = Path(__file__).with_name('caloric_coupled_onset_results.json')
    text = json.dumps(result,indent=2)+'\n'
    if args.write_results:
        target.write_text(text)
    else:
        require(target.read_text() == text,
                'CCO7: fresh full replay matches every accepted result byte')
    print(json.dumps(dict(source_sha256=result['source_sha256'],incoming_sources=len(dependencies),
        actual_original_local_cold_payment_analytic=True,complete_cold_history_paid=False,
        complete_independent_family_paid=False,new_Lean_PDE_certificate=False),indent=2),flush=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write-results',action='store_true')
    main(parser.parse_args())
