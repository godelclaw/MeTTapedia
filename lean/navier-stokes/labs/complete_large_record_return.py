"""Enclose full heat stocks and the first large-amplification crossing.

This is a numerical enclosure under IEEE binary64 round-to-nearest, not a
Lean theorem. The accompanying analysis explains the cell and roundoff bounds.
Python-flint supplies rigorous scalar Bessel/trigonometric/exponential balls.
"""
import argparse
from fractions import Fraction
import json
import math
import time

from flint import arb, ctx
import numpy as np


ctx.prec = 128
EPS = 2.0**-24
DMARGIN = 2.0**-16
CAP = 2.0**18


def require(ok, label):
    if not bool(ok):
        raise ArithmeticError(label)


def midpoint(value):
    mid = float(value.mid())
    require(abs(value-arb(mid)) < arb(2)**-50,
            'each scalar approximation has absolute error below 2^-50')
    return mid


def upper(value):
    result=math.nextafter(float(value.upper()), math.inf)
    require(math.isfinite(result) and arb(result)>=value, 'outward scalar upper bound')
    return result


def lower(value):
    result=math.nextafter(float(value.lower()), -math.inf)
    require(math.isfinite(result) and arb(result)<=value, 'outward scalar lower bound')
    return result


def power23(value):
    require(value>=0, 'nonnegative power domain')
    # Arb's root method returns nan at exact zero in this installed version.
    return arb(0) if value==0 else value.root(3)**2


def prerequisites():
    require(np.finfo(np.float64).eps == 2.0**-52, 'IEEE binary64 required')
    tail = Fraction(5*33**4*2**33, math.factorial(33))
    require(tail < Fraction(1, 2**50), 'Fourier derivative tails through order four')
    # n^j(2^n/n!) has ratio <1/8 for n>=33, 0<=j<=4.
    require(Fraction(34,33)**4*Fraction(2,34) < Fraction(1,8),
            'the factorial tail ratio bound')
    require((arb(4)/34).exp() < 2, 'the Bessel series exponential factor')
    # Uniform full-heat truncation, independently of the time parameter.
    q = sum(arb(n*n)*(-arb(2*n*n)/3).exp() for n in range(1,7))
    rest = arb(49)*(-arb(98)/3).exp()*arb(1000)/999
    require(arb(49)/36*(-arb(26)/3).exp() < arb(1)/1000,
            'uniform heat-series tail ratio')
    heat_bound = 2*(-arb(2)/3).exp()*(1+q+rest)
    require(heat_bound < 2, 'the full active observer vanishes for rho>=1/3')
    require(power23(arb(0))==0 and power23(arb(1))==1, 'power endpoints')
    return str(heat_bound)


def trig_table(size, modes):
    cosine = np.empty((len(modes),size))
    sine = np.empty_like(cosine)
    for i,n in enumerate(modes):
        for j in range(size):
            angle = arb.pi()*int(n)*(2*j+1)/size
            cosine[i,j], sine[i,j] = midpoint(angle.cos()), midpoint(angle.sin())
    return cosine,sine


def bounded_mean(value):
    require(np.all(np.isfinite(value)) and float(np.max(np.abs(value))) < CAP,
            'pointwise density is bounded by 2^18')
    # Explicit two-stage sum: at most 256+2^14 additions along any path.
    require(value.size % 256 == 0 and value.size <= 2**22, 'sum size bound')
    return float(value.reshape(-1,256).sum(axis=1).sum()/value.size)


def profile(f, b, direction):
    q = np.clip(f/b-1.0+direction*EPS,0.0,1.0)
    z = q**3*(10.0-15.0*q+6.0*q*q)
    return np.clip(z+direction*EPS,0.0,1.0)


def enclose(tau, nx, ny, nr, progress=False):
    require(tau in (3,4,'sqrt6'), 'only the certified endpoint parameters')
    require(256<=nx<=2048 and 512<=ny<=4096 and nx*ny<=2**22,
            'spatial roundoff domain')
    require(256<=nr<=4096, 'heat roundoff domain')
    start=time.monotonic()
    n=np.arange(-32,33)
    parameter=arb(6).sqrt() if tau=='sqrt6' else arb(tau)
    balls=[parameter.bessel_j(int(k))*((-1)**int(k)) for k in n]
    coeff=np.array([midpoint(c) for c in balls])
    require(all(abs(c)<=1 for c in balls), 'Fourier coefficient bound')
    for j,cap in enumerate((4,16,64,256,1024)):
        bound=sum(abs(c)*abs(int(k))**j for c,k in zip(balls,n))+arb(2)**-50
        require(bound<cap, 'uniform derivative envelope')
    cosny,sinny=trig_table(ny,n)
    cx,sx=trig_table(nx,[1])
    cx,sx=cx.T,sx.T
    cy,sy=cosny[33],sinny[33]  # n=1
    dx,dy=upper(arb.pi()/nx),upper(arb.pi()/ny)
    dr=upper(arb(1)/(6*nr))
    b=arb(2).sqrt()
    blo,bhi=lower(b),upper(b)
    total_lo,total_hi=arb(0),arb(0)
    boxes=[]
    for j in range(nr):
        rho=arb(2*j+1)/(6*nr)
        left=arb(j)/(3*nr)
        decay=[(-(int(k*k)+1)*rho).exp() for k in n]
        co=coeff*np.array([midpoint(d) for d in decay])
        gre,gim=co@cosny,co@sinny
        gyre,gyim=-(n*co)@sinny,(n*co)@cosny
        gyyre,gyyim=-(n*n*co)@cosny,-(n*n*co)@sinny
        a=midpoint((-rho).exp())
        aa=upper((-left).exp())
        bd=[upper(sum(abs(c)*abs(int(k))**p*(-(int(k*k)+1)*left).exp()
                      for c,k in zip(balls,n))+arb(2)**-50) for p in range(5)]
        eg=bd[0]*dx+bd[1]*dy+(bd[2]+bd[0])*dr+EPS
        egy=bd[1]*dx+bd[2]*dy+(bd[3]+bd[1])*dr+EPS
        egyy=bd[2]*dx+bd[3]*dy+(bd[4]+bd[2])*dr+EPS
        ea=aa*(dy+dr)+EPS
        w=[sx*gyre+cx*gyim,-cx*gre+sx*gim,
           np.broadcast_to(-a*cy,(nx,ny))]
        dw=[[cx*gyre-sx*gyim,sx*gre+cx*gim,np.zeros((nx,ny))],
            [sx*gyyre+cx*gyyim,-cx*gyre+sx*gyim,
             np.broadcast_to(a*sy,(nx,ny))]]
        ew=[egy,eg,ea]
        edw=[[egy,eg,0.0],[egyy,egy,ea]]
        fmin=np.maximum(np.sqrt(sum(np.maximum(np.abs(v)-e,0.0)**2
                                    for v,e in zip(w,ew)))-EPS,0.0)
        fmax=np.sqrt(sum((np.abs(v)+e)**2 for v,e in zip(w,ew)))+EPS
        lo,hi=np.zeros((nx,ny)),np.zeros((nx,ny))
        for d,ed in zip(dw,edw):
            for k in range(3):
                p,q=(k+1)%3,(k+2)%3
                cross=w[p]*d[q]-w[q]*d[p]
                error=(np.abs(w[p])*ed[q]+ew[p]*np.abs(d[q])+ew[p]*ed[q]
                       +np.abs(w[q])*ed[p]+ew[q]*np.abs(d[p])+ew[q]*ed[p]+EPS)
                lo+=np.maximum(np.abs(cross)-error,0.0)**2
                hi+=(np.abs(cross)+error)**2
        dlo=bounded_mean(profile(fmin,bhi,-1)**2*lo/np.maximum(fmax,bhi)**2)
        dhi=bounded_mean(profile(fmax,blo,1)**2*hi/np.maximum(fmin,blo)**2)
        # This margin exceeds the documented pointwise and two-stage-sum error.
        dlow=arb(max(0.0,dlo-DMARGIN))
        dhigh=arb(dhi+DMARGIN)
        total_lo+=power23(dlow)/(3*nr)
        total_hi+=power23(dhigh)/(3*nr)
        boxes.append([float(dlow),float(dhigh)])
        if progress and (j+1)%128==0:
            print(json.dumps({'tau':tau,'heat_boxes':j+1,'of':nr}),flush=True)
    return dict(tau=tau,nx=nx,ny=ny,nr=nr,lower=lower(total_lo),upper=upper(total_hi),
                lower_arb=str(total_lo),upper_arb=str(total_hi),
                heat_box_D_bounds=boxes,elapsed_seconds=time.monotonic()-start)


def roundoff_checks():
    unit=Fraction(1,2**53)
    def gamma(n):
        return n*unit/(1-n*unit)
    dot=2*(65*32**2)*(3*Fraction(1,2**50)+gamma(260))
    require(dot<Fraction(1,2**26), 'Fourier center error fits within the field enlargement')
    residual=gamma(512)*2**24+gamma(256+2**14+2)*2**18
    require(residual<Fraction(1,2**18), 'density and explicit block sums fit within the final margin')
    require(Fraction(1,2**18)<Fraction(1,2**16), 'strict room in the D margin')


def replay_row(row):
    require(len(row['heat_box_D_bounds'])==row['nr'], 'all heat cells retained')
    lo,hi=arb(0),arb(0)
    for a,b in row['heat_box_D_bounds']:
        require(math.isfinite(a) and math.isfinite(b) and 0<=a<=b,
                'finite nonnegative density interval')
        lo+=power23(arb(a))/(3*row['nr'])
        hi+=power23(arb(b))/(3*row['nr'])
    require(arb(row['lower'])<=lo and arb(row['upper'])>=hi,
            'stored endpoints enclose the replayed heat sums')


def replay_certificate(data):
    if 'crossing_row' in data:
        row=data['crossing_row']
        require(row['tau']=='sqrt6', 'the first Euler large-amplification crossing')
        replay_row(row)
        require(arb(row['upper'])<arb(1)/50, 'W(sqrt6)<1/50')
        return {'replayed_heat_sums':True,'crossing_stock_upper':'1/50',
                'spatial_enclosure_recomputed':False,'new_Lean_proof':False}
    require(len(data['rows'])==2, 'two endpoint rows')
    for row,tau in zip(data['rows'],(3,4)):
        require(row['tau']==tau, 'ordered endpoints')
        replay_row(row)
    require(arb(data['rows'][0]['upper'])<arb(1)/50, 'W(3)<1/50')
    require(arb(data['rows'][1]['lower'])>arb(3)/125, 'W(4)>3/125')
    return {'replayed_heat_sums':True,'strict_stock_gap':'greater than 1/250',
            'spatial_enclosure_recomputed':False,'new_Lean_proof':False}


def main():
    p=argparse.ArgumentParser()
    p.add_argument('--enclose',action='store_true')
    p.add_argument('--first-crossing',action='store_true')
    p.add_argument('--replay')
    p.add_argument('--nx',type=int,default=1024)
    p.add_argument('--ny',type=int,default=2048)
    p.add_argument('--nr',type=int,default=512)
    p.add_argument('--output')
    p.add_argument('--progress',action='store_true')
    args=p.parse_args()
    roundoff_checks()
    heat=prerequisites()
    if sum(bool(x) for x in (args.enclose,args.first_crossing,args.replay))>1:
        p.error('--enclose, --first-crossing and --replay are alternative operations')
    if args.replay:
        with open(args.replay) as handle:
            print(json.dumps(replay_certificate(json.load(handle)),indent=2,sort_keys=True))
        return
    if args.first_crossing:
        if not args.output:
            p.error('--first-crossing requires --output')
        row=enclose('sqrt6',args.nx,args.ny,args.nr,args.progress)
        result={'crossing_row':row,'heat_tail_squared_bound':heat,
                'new_Lean_proof':False,'arbitrary_data_payment':'OPEN'}
        replay_certificate(result)
        with open(args.output,'w') as handle:
            json.dump(result,handle,indent=2,sort_keys=True)
            handle.write('\n')
        print(json.dumps({k:v for k,v in row.items() if k!='heat_box_D_bounds'},sort_keys=True))
        return
    if not args.enclose:
        from large_record_material_return import reference_euler_history
        reference=reference_euler_history()
        require(3**2+2>4*2, 'every reference time from 3 to 4 is above twice the original maximum')
        require(434**2<64**3, 'the reference angular cost has a finite uniform bound')
        print(json.dumps({'exact_reference':reference,
                          'complete_heat_tail_squared_bound':heat,
                          'heat_endpoint':'1/3, after which the full active observer vanishes',
                          'original_threshold':'sqrt2, retained from time zero',
                          'endpoint_enclosure':'run --enclose --output certificate.json',
                          'crossing_enclosure':'run --first-crossing --output crossing.json',
                          'new_Lean_proof':False,
                          'arbitrary_data_R3_T3_payment':'OPEN'},indent=2,sort_keys=True))
        return
    if not args.output:
        p.error('--enclose requires --output')
    rows=[]
    for tau in (3,4):
        row=enclose(tau,args.nx,args.ny,args.nr,args.progress)
        rows.append(row)
        print(json.dumps({k:v for k,v in row.items() if k!='heat_box_D_bounds'},sort_keys=True),flush=True)
    gap=lower(arb(rows[1]['lower'])-arb(rows[0]['upper']))
    result=dict(rows=rows,heat_tail_squared_bound=heat,
                strict_stock_gap_lower=gap,strict_positive_gap=gap>0,
                new_Lean_proof=False,arbitrary_data_payment='OPEN',
                certification='Arb scalar balls plus analytic box/roundoff bounds')
    replay_certificate(result)
    with open(args.output,'w') as handle:
        json.dump(result,handle,indent=2,sort_keys=True)
        handle.write('\n')
    require(gap>0,'the endpoint enclosures must separate')


if __name__=='__main__':
    main()
