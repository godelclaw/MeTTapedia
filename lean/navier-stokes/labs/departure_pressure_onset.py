#!/usr/bin/env python3
"""Actual generated pressure turns positive, with a local viscous payment.

Complete original NS histories give the first departure self-pressure term
at degree thirteen and its diffusion at degree eight. At every nondegenerate
finite independent amplitude and positive viscosity, original local Sobolev
bounds supply a short interval on which that positive work is paid by
diffusion. The prescribed longer pressure history remains open.
"""
import argparse
from fractions import Fraction as Q
from math import factorial
import json
from pathlib import Path
import sys

import sympy as sym
import departure_pressure_continuation as accepted

f,c,rc,cc,heat,old = accepted.f,accepted.c,accepted.rc,accepted.cc,accepted.heat,accepted.old
add,scale,require = accepted.add,accepted.scale,accepted.require
ROOT = Path(__file__).resolve().parent
INPUT_PIN = '8d124f9048749e479928ee8afe4df9775cf5b8c4e7bda6e97ee55d8d8d93e229'
ZERO = [{},{},{}]
PRESSURE = Q(120610221421,31280168676556800)
DIFFUSION = Q(5,512)


def inputs():
    row = json.loads((ROOT/'departure_pressure_continuation_results.json').read_text())
    require(c.digest(ROOT/'departure_pressure_continuation_results.json') == INPUT_PIN
            and c.digest(ROOT/'departure_pressure_continuation.py') == row['source_sha256'],
            'DPO1: the accepted actual-fluid continuation consumer is unchanged')
    for name,pin in row['dependencies_sha256'].items():
        require(Path(name).name == name and c.digest(ROOT/name) == pin,
                'DPO1: every complete incoming mathematical source remains pinned')
    accepted.inputs()


def complete_pressure_law(q):
    r = list(map(accepted.departure,q))
    require(not any(r[0]) and not any(r[1]),
            'DPO2: the actual original departure starts at degree two')
    r += [ZERO]*4
    square = [f.add(*(f.dot(r[j],r[n-j]) for j in range(n+1))) for n in range(8)]
    pressure = [f.tensor_pressure([[f.add(*(f.mul(r[j][i],r[n-j][k])
                     for j in range(n+1))) for k in range(3)] for i in range(3)])
                for n in range(8)]
    cubic = [f.add(*(f.dot(r[j],f.grad(pressure[n-j]))
                     for j in range(max(0,n-7),min(5,n)+1))) for n in range(10)]
    direct = [-4*sum((heat.scalar_pair(square[j],cubic[n-j])
                      for j in range(max(0,n-9),min(7,n)+1)),f.ZERO) for n in range(14)]
    receiver = [add(*([f.mul(square[j],x) for x in r[n-j]]
                      for j in range(max(0,n-5),min(7,n)+1))) for n in range(10)]
    divergence = [f.add(*(f.diff(z[j],j) for j in range(3))) for z in receiver]
    scalar = [4*sum((heat.scalar_pair(pressure[j],divergence[n-j])
                     for j in range(max(0,n-9),min(7,n)+1)),f.ZERO) for n in range(14)]
    require(all(not(x-y) for x,y in zip(direct,scalar)),
            'DPO2: complete pressure-gradient and scalar-divergence variations agree through degree thirteen')
    r2 = r[2]; sq2 = f.dot(r2,r2)
    Ds = heat.scalar_pair(f.dot(f.grad(sq2),f.grad(sq2)),{f.ORIGIN:f.QQ_I.one})
    Z = accepted.accepted.accepted.weighted_gradient_square(r2)
    return direct,4*(Ds/2+Z)


def original_histories():
    ring = f.QQ_I.poly_ring('A','B','C','nu'); A,B,C,nu = ring.gens
    initial = add(scale(A,old.original(1,0,0)),scale(B,old.original(0,1,0)),
                  scale(C,old.original(0,0,1)))
    u = old.coefficient_jets(initial,nu,5)
    a = [scale((-nu)**n/Q(factorial(n)),initial) for n in range(6)]
    q = [add(x,scale(-1,y)) for x,y in zip(u,a)]
    pressure,diffusion = complete_pressure_law(q)
    require(all(not(x) for x in pressure[:13])
            and not(pressure[13]-PRESSURE*A**6*B**6*C**6)
            and not(diffusion-DIFFUSION*A**4*B**4*C**4),
            'DPO3: the complete all-amplitude first pressure return is positive and its viscosity has lower time order')
    show = lambda x:str(sym.factor(ring.to_sympy(ring.convert(x))))
    rows=[]
    for amps,v in [((1,1,1),Q(1,500)),((3,1,1),Q(1,5000)),((1,3,2),Q(2,7)),
                   ((2,-1,3),Q(2,7)),((0,2,3),Q(1,5))]:
        data = old.original(*amps)
        derivatives,_ = heat.se.sp.cy.velocity_time_jets(data,v,5)
        uu = [scale(Q(1,factorial(n)),x) for n,x in enumerate(derivatives)]
        aa = [scale(Q((-v)**n,factorial(n)),data) for n in range(6)]
        qq = [add(x,scale(-1,y)) for x,y in zip(uu,aa)]
        for n in range(6):
            for w in (uu[n],aa[n],qq[n],accepted.planar(qq[n]),accepted.departure(qq[n])):
                c.physical(w)
            rc.equal_vectors(uu[n],add(aa[n],accepted.planar(qq[n]),accepted.departure(qq[n])),
                    'DPO4: independent actual-original recurrences reconstruct every changing parent and departure')
        current,d = complete_pressure_law(qq)
        amplitude = Q(amps[0])*Q(amps[1])*Q(amps[2])
        require(all(not(x) for x in current[:13])
                and not(current[13]-PRESSURE*amplitude**6)
                and not(d-DIFFUSION*amplitude**4),
                'DPO4: five independent complete original NS histories verify pressure and diffusion together')
        rows.append(dict(amplitudes=list(amps),nu=str(v),coefficients=list(map(str,current)),
                         departure_diffusion_degree_eight=str(v*d)))
        print('Independent positive pressure and viscous onset checked: '+str(amps),flush=True)
    require(PRESSURE > 0 and DIFFUSION > 0 and PRESSURE/(DIFFUSION/4)
            == Q(120610221421,76367599308000),
            'DPO5: the complete positive pressure-to-residual-diffusion ratio starts at degree five')
    return dict(formal_pressure_coefficients=list(map(show,pressure)),
        diffusion_coefficient_divided_by_nu=show(diffusion),independent_actual_histories=rows,
        complete_NS_depth=5,
        degree_coverage='Iselfp has five r factors, each starts at degree2. Work through13 needs only r2,r3,r4,r5 and full original jets through5. Spatial outputs are complete; no higher time coefficients are assigned.',
        trust='Exact complete coefficients; transfer to actual smooth local NS histories and datum-fixed remainder bounds analytic.')


def physical_payment():
    return dict(original_data='u0=(A cos y+B cos z,0,C cos x), all finite independent A,B,C and nu>0; a=heat(original u0), q=u-a, s=(0,0,average_z q3), r=q-s',
        actual_first_pressure='Iselfp=i t^13+O(t^14), i=120610221421 A^6B^6C^6/31280168676556800; positive for ABC nonzero',
        actual_first_diffusion='Dr=nu d t^8+O(nu t^9), d=5 A^4B^4C^4/512; full departure diffusion retained',
        positive_burst='The assertion Iselfp<=0 throughout actual original histories fails for every nondegenerate independent finite amplitude. This does not refute a finite original signed payment.',
        original_remainders='Local original H16 bounds control the complete sixth time derivative in H4; Taylor and continuity of the pressure quintilinear and diffusion quartilinear maps supply finite original BI,BD>=1 on an original local interval tau. No future norm or prescribed longer continuation is assumed.',
        pointwise_local_payment='For delta<=min(tau,1,d/(2BD),i/(2BI),(nu d/(32i))^(1/5)), the actual bounds abs(Iselfp-i t^13)<=BI t^14 and abs(Dr-nu d t^8)<=nu BD t^9 give 0<Iselfp<=Dr/8 for 0<t<=delta.',
        same_discount_contract='The accepted same-original betaC is positive. Therefore int_0^T betaC Iselfp<= (1/2)int_0^T betaC Dr/4 for EVERY T<=delta, with RH=0 and theta=1/2 in the actual direct departure consumer. Original source allowance and spent discount are unchanged.',
        scope='Analytic local pressure payment at every ABC nonzero finite amplitude and positive viscosity. It does not pay a prescribed larger horizon, refresh any stock or exclude later positive renewal.',
        degenerate_scope='The exact coefficients vanish when ABC=0. No later law is inferred solely from those zero coefficients.',
        viscosity='Pressure leading coefficient does not depend on nu, while its available diffusion is proportional to nu. The local absorption uses nu>0 essentially.',
        physical_identification='All parent and pressure sources are generated by the complete actual unforced NS recurrence; no closed projected PDE, injected force or separately averaged phase is used.',
        remaining='Finite original signed pressure payment before all prescribed same-original horizons; physically identified stochastic/Bellman correction retaining later changing parents and resources already spent.',
        domain='Normalized periodic domain only; no whole-space projection or spectral-energy transfer.',
        trust='Exact mathematical coefficients plus analytic local PDE and original remainder bounds. No new Lean certificate or complete family regularity claim.')


def main(args):
    inputs();histories=original_histories()
    result=dict(source_sha256=c.digest(Path(__file__)),input_receipt_sha256=INPUT_PIN,
        actual_original_histories=histories,analytic_local_payment=physical_payment(),
        positive_actual_pressure_onset_analytic=True,local_pressure_paid_analytic=True,
        prescribed_longer_pressure_history_paid=False,complete_independent_family_paid=False,
        arbitrary_history_paid=False,new_Lean_PDE_certificate=False)
    result['dependencies_sha256']=dict(sorted((p.name,c.digest(p)) for mod in tuple(sys.modules.values())
        if (name:=getattr(mod,'__file__',None)) and (p:=Path(name).resolve()).parent==ROOT
        and p!=Path(__file__).resolve()))
    target=Path(__file__).with_name('departure_pressure_onset_results.json');encoded=json.dumps(result,indent=2)+'\n'
    if args.write_results: target.write_text(encoded)
    else: require(target.read_text()==encoded,'DPO6: fresh replay matches every exact accepted receipt byte')
    print(json.dumps(dict(status='Actual positive departure pressure has a local viscous payment',
        source_sha256=result['source_sha256'],independent_histories=len(histories['independent_actual_histories']),
        local_pressure_paid_analytic=True,prescribed_longer_pressure_history_paid=False),indent=2),flush=True)


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('--write-results',action='store_true')
    main(parser.parse_args())
