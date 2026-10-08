#!/usr/bin/env python3
"""Consume one fully enclosed original velocity history and price its signed cost.

Every raw reference, seam and clock must match the whole-velocity artifact.
Rational quadrature and inherited L2/H1 error give a lower bound on the
actual unforced cost. Dropping nonnegative diffusion gives no upper bound
on that cost. This is an analytic/computational certificate, not Lean.
"""
from fractions import Fraction as Q
import argparse
import hashlib
import json
from pathlib import Path
import time
import numpy as np
import pressure_prefix_certificate as pc
from pressure_polynomial_enclosure import rational_upper
import finer_pressure_cost_enclosure as cost

def run(a):
    velocity=json.loads(Path(a.velocity_result).read_text())
    pc.require(velocity['n']==64 and Q(velocity['h_exact'])==Q(1,64)
               and Q(velocity['nu_exact'])==Q(.0002)
               and Q(velocity['T_exact'])==Q(45,64)
               and len(velocity['records'])==45,
               'Complete stated reference configuration and time coverage')
    cost.scalar_checks()
    pc.arithmetic_check()
    enc=cost.ParentEnclosure(64);h=Q(1,64)
    nu=Q(1,5000);mid_nu=Q(.0002);lower_nu=float(pc.down(.0002))
    pc.require(Q(lower_nu)<=nu and lower_nu>0,'Outward physical viscosity for exact rational target')
    change=abs(nu-mid_nu)
    X=Y=0.;work=(Q(0),Q(0));payment=Q(0);digest=hashlib.sha256()
    previous=None;records=[];started=time.monotonic()
    destination=Path(a.out);journal=destination.with_suffix('.jsonl')
    with journal.open('w') as stream:
        for index in range(45):
            nominal=velocity['records'][index]
            pc.require(nominal['index']==index and Q(nominal['start_exact'])==index*h
                       and Q(nominal['end_exact'])==(index+1)*h,
                       'Every original physical slab occurs once in order')
            path=Path(a.directory)/('slab-'+str(index)+'.npz')
            raw=list(np.load(path)['raw'])
            fingerprint=hashlib.sha256(b''.join(v.tobytes() for v in raw)).hexdigest()
            pc.require(fingerprint==nominal['reference_sha256'],'Cost and PDE enclosure use the same raw reference')
            pc.require(previous is None or np.array_equal(previous,raw[0]),'Identical inherited reference endpoints')
            previous=raw[-1].copy()
            for v in raw:digest.update(v.tobytes())
            if index==0:
                pc.require(np.all(raw[0][~enc.low]==0),'The original finer field is exactly empty')
                original=np.zeros_like(raw[0])
                for k,j,v in [((0,1,0),0,Q(3,2)),((0,0,1),0,Q(1,2)),((1,0,0),2,Q(1,2))]:
                    original[k+(j,)]=float(v)
                    original[tuple(-i%64 for i in k)+(j,)]=float(v)
                pc.require(np.array_equal(raw[0],original),'Exact original complete three-parent datum')
            # The reference verifier used exact dyadic mid_nu. Pay the full
            # change of its NS residual for nu=1/5000 using supported Delta V.
            row=dict(nominal)
            row['epsilon0']=pc.add(row['epsilon0'],rational_upper(change*Q(row['D'])))
            row['epsilon1']=pc.add(row['epsilon1'],rational_upper(37*change*Q(row['D'])))
            control=pc.control_step(X,Y,row,float(h),lower_nu)
            X,Y=control['X'],control['Y']
            interval,caps,price=enc.integrate(raw,h)
            work=cost.compact(cost.plus(work,interval))
            dF,dg=cost.transfer(control,caps)
            payment+=Q(8,5)*h*dg
            record=dict(index=index,start_exact=str(index*h),end_exact=str((index+1)*h),
                        X=X,Y=Y,weighted_parent_work=[str(v) for v in interval],
                        cumulative_work=[str(v) for v in work],
                        caps={k:str(v) for k,v in caps.items()},quadrature_price=str(price),
                        endpoint_F_error=str(dF),cumulative_work_transfer_error=str(payment),
                        reference_sha256=fingerprint,elapsed=time.monotonic()-started)
            records.append(record)
            stream.write(json.dumps(record)+'\n');stream.flush()
            print(json.dumps(dict(index=index+1,total=45,end=float((index+1)*h),
                                  X=X,Y=Y,gauss_order=int(caps['gauss_order']),
                                  work_interval=[float(v) for v in interval],
                                  cumulative_transfer_price=float(payment),elapsed=record['elapsed'])),flush=True)
    F,_=enc.observations(enc.point(raw,Q(1)))
    W=cost.potential(F)
    reference=cost.plus(cost.plus(W,(Q(-1),Q(-1))),cost.scale(work,Q(8,5)))
    error=payment+Q(2,5)*dF
    actual_lower=cost.compact((reference[0]-error,reference[0]-error))[0]
    velocity=json.loads(Path(a.velocity_result).read_text())
    pc.require(len(velocity['records'])==45 and velocity['curve_sha256']==digest.hexdigest()
               and Q(velocity['T_exact'])==45*h,
               'Complete same-curve velocity coverage and original clock')
    result=dict(status='Actual-flow positive signed cost enclosed' if actual_lower>0 else
                       'Complete reference and actual error enclosed; positive signed margin not established',
                datum='(3cos y+cos z,0,cos x)',nu_exact=str(nu),T_exact=str(45*h),
                actual_signed_cost_lower=str(actual_lower),reference_lower_interval=[str(v) for v in reference],
                complete_transfer_price=str(error),final_X=X,final_Y=Y,
                curve_sha256=digest.hexdigest(),records=records,
                arithmetic='Explicit binary64 Fourier enclosures and rational quadrature; analytic PDE comparison, not Lean.',
                scope='One actual unforced finite prefix; zero allowance tested, finite full-datum payment and arbitrary-data regularity remain open.',
                source_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
                consumer_sha256=hashlib.sha256(Path(cost.__file__).read_bytes()).hexdigest())
    destination.write_text(json.dumps(result,indent=2))
    print(json.dumps(dict(status=result['status'],actual_lower=float(actual_lower),
                          reference_lower=float(reference[0]),complete_error_price=float(error),
                          final_X=X,final_Y=Y,scope=result['scope'])),flush=True)

if __name__ == '__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--directory',required=True)
    p.add_argument('--velocity-result',required=True)
    p.add_argument('--out',required=True)
    run(p.parse_args())
