#!/usr/bin/env python3
"""Enclose a complete coupled velocity history from its original datum.

The certificate reuses the complete continuous-time Fourier residual and
gradient comparison of pressure_prefix_certificate. It retains all physical
convolution outputs in the residual, even though the reference is finite.
An accepted small-gradient endpoint supplies the existing analytic viscous
tail. The arithmetic model is explicit binary64 enclosure, not Lean.
"""

import argparse
from fractions import Fraction as Q
import hashlib
import json
import math
from pathlib import Path
import sys
import time

import numpy as np

from pressure_prefix_control import VelocityFlow
from pressure_prefix_certificate import (arithmetic_check, bernstein, control_step,
    SlabVerifier, add, mul, require, summarize, down, up, reconstruct)


def initial(n):
    result = np.zeros((n,n,n,3), complex)
    for k,j in (((0,1,0),0),((0,0,1),0),((1,0,0),2)):
        result[k+(j,)] = n**3/2
        result[tuple(-q % n for q in k)+(j,)] = n**3/2
    return result


def complete_payment(summary):
    """An original-data consumer; no estimates are inferred from samples."""
    E,nu=Q(3,2),Q(1,4)
    M,L=Q(summary['gradient_energy_upper']),Q(summary['full_dissipation_upper'])
    Mb,Ib,Db=2*(M+E),2*E/nu,2*L+E/nu
    coefficient=5*(Mb*Mb*Ib+3*Db)
    ceiling=-(-coefficient.numerator//coefficient.denominator)
    require(Q(ceiling)>=coefficient,'Exact rational rounding of the complete original allowance')
    return dict(gradient_remainder_upper=str(Mb),integrated_gradient_remainder_upper=str(Ib),
                integrated_full_cost_upper=str(Db),higher_return_allowance=str(ceiling)+'*exp(60)',
                higher_return_allowance_coefficient=ceiling,
                consumer='CCR10 on all horizons and same-datum prefixes; original heat and chi are never reset',
                original_price='Derived from the original datum certificate, not a future-solution assumption')


def persistent_vertical_phase(endpoint_upper,final):
    """Spend the remaining original-parent variation, without resetting it."""
    require(final==18 and Q(endpoint_upper)<Q(-9,10000),
            'The actual vertical readout at eighteen has the required strict margin')
    exponential_lower=sum((Q(9)**j/math.factorial(j) for j in range(26)),Q(0))
    require(exponential_lower>8000,'Exact positive Taylor terms prove exp(9)>8000')
    require(Q(-9,10000)+Q(6,8000)==Q(-3,20000),
            'The original remaining variation cannot undo the certified reversal')
    return dict(persistent_vertical_cosine_upper='-3/20000 * exp(-(t-18)/4), all t>=18',
                original_remaining_variation='E0/nu * exp(-nu*18); E0=3/2,nu=1/4',
                proof='Integrate the actual original-parent rate, retaining the original heat clock')


def run(n,dt,h,final):
    arithmetic_check()
    nu=.25
    require(n>=16 and n&(n-1)==0 and dt>0 and h>0 and final>0,
            'Positive physical times and a power-of-two retained grid')
    steps,slabs=round(h/dt),round(final/h)
    require(Q(steps)*Q(dt)==Q(h) and Q(slabs)*Q(h)==Q(final),'Exact original seams')
    flow,verifier=VelocityFlow(n,nu),SlabVerifier(n,nu)
    state=initial(n)
    X=Y=0.
    previous=None
    records=[]
    digest=hashlib.sha256()
    start=time.time()
    for slab in range(slabs):
        old=state.copy()
        f0,j0=flow.jets(old)
        for _ in range(steps):
            state,_=flow.step(state,dt)
        f1,j1=flow.jets(state)
        raw=[np.ascontiguousarray(a/n**3) for a in bernstein(old,state,f0,f1,j0,j1,h)]
        require(previous is None or np.array_equal(raw[0],previous),'Identical inherited endpoint')
        previous=raw[-1].copy()
        for a in raw:
            digest.update(a.tobytes())
        row=verifier.slab(raw,h)
        control=control_step(X,Y,row,h,nu)
        X,Y=control['X'],control['Y']
        row.update(control)
        row['end_time']=(slab+1)*h
        row['actual_H1_upper']=add(row['final_H1'],Y)
        endpoint,radius=reconstruct(raw[-1],verifier.K,verifier.k2)
        coefficient=float((2*endpoint[(1,0,0,2)]).real)
        uncertainty=mul(float(up(np.sqrt(2.))),add(X,radius))
        row['vertical_cosine_interval']=[float(down(coefficient-uncertainty)),
                                         float(up(coefficient+uncertainty))]
        records.append(row)
        print(json.dumps(dict(slab=slab+1,total=slabs,elapsed=time.time()-start,**row)),
              file=sys.stderr,flush=True)
    passes=records[-1]['actual_H1_upper']<=1/64
    summary=summarize(records,h,nu) if passes else None
    # The comparison lemma is independent of its original reference datum.
    # Here the exact unit-band datum has g(u0)=0 and energy3/2.
    if summary is not None:
        summary['scope']='Original coupled datum; normalized period-2pi torus; analytic/computational, not Lean'
        summary['signed_renewal_allowance']=(f"K={summary['signed_renewal_allowance_constant']} "
            'on every original-datum prefix, for every horizon; g(u0)=0')
    return dict(status='complete coupled velocity certificate' if passes else 'finite coupled prefix enclosed; tail not reached',
                nu=nu,n=n,dt=dt,h=h,final=final,
                datum='(cos y+cos z,0,cos x)',original_gradient_energy='3/2',
                arithmetic='Explicit binary64 enclosures; analytic PDE comparison, not Lean',
                curve_sha256=digest.hexdigest(),summary=summary,payment=complete_payment(summary) if passes else None,
                persistent_phase=persistent_vertical_phase(records[-1]['vertical_cosine_interval'][1],final)
                  if passes and final==18 else None,
                records=records,source_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--n',type=int,default=32)
    p.add_argument('--dt',type=float,default=1/512)
    p.add_argument('--slab',type=float,default=1/16)
    p.add_argument('--final',type=float,default=18.)
    a=p.parse_args()
    print(json.dumps(run(a.n,a.dt,a.slab,a.final),indent=2,sort_keys=True),flush=True)
