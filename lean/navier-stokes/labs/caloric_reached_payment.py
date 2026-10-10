#!/usr/bin/env python3
"""Complete caloric pressure variation and a carried actual-window payment.

Heat smoothing bounds every receiver and pressure variation. An enclosed
later original NS window pays its entire signed defect with one original
error allowance and the unchanged causal discount. Physical transfer is
analytic, not a new Lean certificate or a full-family regularity claim.
"""
from pathlib import Path
from fractions import Fraction as Q
from math import factorial
import sys,json,hashlib,gc
import numpy as np
import argparse
import caloric_departure_pressure as cp
import gradient_original_prefix as g
import evolved_head_reversal as ehr
from pressure_gradient_certificate import shared_velocity,root_lower
from pressure_operator_enclosure import Ball,linear,resize
bw=g.bw;pc=bw.pc;require=pc.require;root=bw.root;upper=bw.upper
ROOT=Path(__file__).resolve().parent
INPUT_PIN='59c0313ff149679763cdc6b5d88b3ee5641a56d8c2f9423676c410b0f0fd016e'
GRID,BAND=128,21
TIME,NU=Q(63,128),Q(1,5000)
HALF_TIME,TAU,HALF_TAU=Q(1,524288),Q(1,100),Q(1,262144)
EXP_CACHE={}

def exp_bounds(x):
    require(x>=0,'Nonnegative heat exponent');powers=0
    while x>1:x/=2;powers+=1
    hi=sum((-x)**j/Q(factorial(j)) for j in range(21))
    lo=hi-x**21/Q(factorial(21))
    return lo**(2**powers),hi**(2**powers)

def exp_mid(x):
    lo,hi=exp_bounds(x);c=float((lo+hi)/2)
    return c,max(abs(Q(c)-lo),abs(Q(c)-hi))

def heat(a,tau,K):
    k2=np.sum(K*K,axis=-1);selected=~np.any(abs(K)>BAND,axis=-1)
    key=(tau,a.center.shape[0])
    if key not in EXP_CACHE:
        coeff=np.zeros(k2.shape);err=Q(0)
        for k in np.unique(k2[selected]):
            c,e=exp_mid(tau*int(k));coeff[k2==k]=c;err=max(err,e)
        EXP_CACHE[key]=(coeff,err)
    coeff,err=EXP_CACHE[key];center=coeff[...,None]*a.center
    radius=upper(Q(a.radius)+err*Q(a.size)+Q(16,2**53)*Q(a.size)+Q(1,10**290))
    return Ball(center,radius)

def R(a):
    c=a.center.copy();c[:,:,0,2]=0;return Ball(c,a.radius,a.physical)

def Pi(a):
    c=np.zeros_like(a.center);c[:,:,0,2]=a.center[:,:,0,2]
    return Ball(c,a.radius,a.physical)

def joined(components):
    return Ball(np.concatenate([v.center for v in components],axis=-1),
                upper(sum(Q(v.radius) for v in components)),True)

def grad_physical(ops,p):
    return joined([ops.physical(ops.derivative(p,j,2*BAND)) for j in range(3)])

def pressure_observation(ops,w,directions):
    wp=ops.physical(w);square=bw.dot(wp,wp)
    receiver=bw.product(square,wp,'transport')
    p=ops.pressure_tensor(ops.outer(wp,wp),2*BAND)
    gradp=grad_physical(ops,p)
    result={'pressure':bw.scale(bw.inner(receiver,gradp),Q(-4))}
    for name,z in directions.items():
        zp=ops.physical(z);dot=bw.dot(wp,zp)
        dr=linear([bw.product(dot,wp,'transport'),bw.product(square,zp,'transport')],[Q(2),Q(1)])
        dp=linear([ops.pressure_tensor(ops.outer(wp,zp),2*BAND)],[Q(2)])
        grad_dp=grad_physical(ops,dp)
        result[name]=bw.scale(bw.interval_sum(bw.inner(dr,gradp),bw.inner(receiver,grad_dp)),Q(-4))
        del zp,dot,dr,dp,grad_dp;gc.collect()
    return result

def original_errors(original,prefix):
    accepted=ehr.inherited_errors(prefix,original)
    ctl=prefix['records'][ehr.INDEX]['original_control']
    return Q(ctl['Xmax']),Q(ctl['Ymax']),Q(accepted['integrated_H2_error'])

def calculate(archive):
    original,prefix=ehr.inputs()
    source=archive/f'slab-{ehr.INDEX}.npz'
    with np.load(source) as archive:raw=archive['raw']
    require(hashlib.sha256(raw.tobytes()).hexdigest()==ehr.RAW_PIN,'Pinned original full velocity reference')
    coeff,_=shared_velocity(raw);cost=g.CompleteCost(BAND,GRID);ops=cost.ops
    full=[Ball(resize(v.center,GRID),v.radius) for v in coeff];del coeff,raw;gc.collect()
    require(all(np.all(v.center[0,0,0]==0) for v in full),'Exact reconstruction retains the original zero spatial mean')
    e,er=exp_mid(NU*TIME);ac=np.zeros_like(full[0].center)
    ac[0,1,0,0]=ac[0,-1,0,0]=1.5*e
    ac[0,0,1,0]=ac[0,0,-1,0]=.5*e
    ac[1,0,0,2]=ac[-1,0,0,2]=.5*e
    a=Ball(ac,upper(5*er+Q(32,2**53)*5))
    q=linear([full[0],a],[Q(1),Q(-1)]);r=R(q);s=Pi(q)
    X,Y,A=original_errors(original,prefix);xi=2*HALF_TIME/g.STEP
    cold={}
    for i,v in enumerate(full):
        cold[i]=dict(L2=bw.normball(v),H1=ops.gradnorm(v,BAND),
                     W0=ops.wiener(v,BAND),W1=ops.wiener(v,BAND,1))
    delta={k:sum(cold[i][k]*xi**i for i in range(1,6)) for k in cold[0]}
    rmid=ops.gradnorm(r,BAND)
    rcap=rmid+delta['H1']+5*NU*HALF_TIME+Y
    lower_sq,_=bw.inner(s,s);smid=Q(root_lower(max(Q(0),lower_sq)))
    smin=smid-delta['L2']-5*NU*HALF_TIME-X
    require(smin>0,'A reached generated planar parent has a positive actual lower norm')
    K=ops.K;tlo=TAU-HALF_TAU
    require(tlo>=Q(99,10000),'The entire chosen heat interval has uniform infinite-tail smoothing')
    hfull=[heat(v,tlo,K) for v in full]
    hbase=heat(r,tlo,K)
    base=[ops.wiener(hbase,BAND,j) for j in range(6)]
    hw=[[ops.wiener(v,BAND,j) for j in range(6)] for v in hfull]
    field=[base[j]+sum(hw[i][j]*xi**i for i in range(1,6))+5*NU*HALF_TIME for j in range(6)]
    T=[sum(i*hw[i][j]*xi**(i-1) for i in range(1,6))*2/g.STEP+5*NU for j in range(4)]
    TT=[sum(i*(i-1)*hw[i][j]*xi**(i-2) for i in range(2,6))*(2/g.STEP)**2+5*NU**2 for j in range(2)]
    r0,r1,r2,r3,r4,r5=field;t0,t1,t2,t3=T;tt0,tt1=TT
    mtt=8*(4*r0**3*r1*tt0+r0**4*tt1+12*r0**2*r1*t0**2+8*r0**3*t0*t1)
    mth=8*(4*r0**3*r1*t2+r0**4*t3+12*r0**2*r1*t0*r2+4*r0**3*(t0*r3+r2*t1))
    mhh=8*(4*r0**3*r1*r4+r0**4*r5+12*r0**2*r1*r2**2+8*r0**3*r2*r3)
    w=heat(r,TAU,K);dt=R(linear([full[1],a],[2/g.STEP,NU]));ht=heat(dt,TAU,K)
    thermal=ops.laplace(w,BAND)
    observation=pressure_observation(ops,w,{'time_derivative':ht,'thermal_derivative':thermal})
    centre=observation['pressure'][0]
    first=max(map(abs,observation['time_derivative']))*HALF_TIME+max(map(abs,observation['thermal_derivative']))*HALF_TAU
    second=(mtt*HALF_TIME**2+2*mth*HALF_TIME*HALF_TAU+mhh*HALF_TAU**2)/2
    cmin=Q(99,5000);oneD=Q(68,5);secondD=Q(370)
    require((oneD-1)**2*cmin>=Q(22,7)
            and secondD>1/cmin and 4*cmin**3*(secondD-1/cmin)**2>=Q(22,7)
            and oneD**3<=51**2 and 3*secondD*oneD**2<=470**2,
            'Infinite Gaussian sums give W0(Htau e)<=51X and W1(Htau e)<=470X')
    d0,d1=51*X,470*X
    actual_error=32*(r0+d0)**3*(r1+d1)*d0+8*(r0+d0)**4*d1
    pmin=centre-first-second-actual_error
    for name,x in [('center_lower',centre),('time_heat_first',first),('time_heat_second',second),('actual_observation_error',actual_error),('actual_pressure_lower',pmin)]:
        print(name,float(x),flush=True)
    require(pmin>0,'The complete actual pressure is positive over a nontrivial physical/heat rectangle')
    vmin=2*HALF_TAU*pmin/NU
    del hfull,ht,thermal,w;gc.collect()
    quadratic=cost.quadratic([ops.physical(full[0])],0)
    nmid=bw.normball(quadratic[4]);del quadratic;gc.collect()
    n0=nmid+(cold[0]['W0']+delta['W0'])*delta['H1']+cold[0]['H1']*delta['W0']
    w0,w1=cold[0]['W0']+delta['W0'],cold[0]['W1']+delta['W1']
    n=n0+w0*Y+w1*X
    L=Q(160*16**4*4)*rcap**4/NU
    kmin=27*Q(64)**4*smin**4/NU**3
    b=kmin*vmin-L*n
    require(b>0,'The unchanged original causal stock discount pays all complete resolved variation')
    allowance=27*(10*L)**4*Y**6*A/(256*b**3)
    result=dict(status='Complete actual later-window defect has one carried original error allowance',
        raw_sha256=ehr.RAW_PIN,original_datum=prefix['datum'],nu_exact=str(NU),
        physical_window_exact=[str(TIME-HALF_TIME),str(TIME+HALF_TIME)],
        heat_window_exact=[str(tlo),str(TAU+HALF_TAU)],
        point_observation={k:list(map(str,v)) for k,v in observation.items()},
        inherited_original_errors={k:str(v) for k,v in [('X',X),('Y',Y),('integrated_H2_error',A)]},
        cap_float={k:float(v) for k,v in [('r_H1',rcap),('planar_L2_lower',smin),('N_reference',n0),('N_good',n),('k_lower',kmin),('V_lower',vmin),('pressure_lower',pmin),('absolute_variation_good_upper',L*n),('discount_minus_variation',b),('original_error_allowance',allowance)]},
        scalar_exact={k:str(v) for k,v in [('r_H1',rcap),('planar_L2_lower',smin),('N_reference',n0),('N_good',n),('k_lower',kmin),('V_lower',vmin),('pressure_lower',pmin),('variation_factor',L),('discount_minus_variation',b),('original_error_allowance',allowance)]},
        pressure_error_exact={k:str(v) for k,v in [('first',first),('second',second),('actual_error',actual_error),('Mtt',mtt),('Mth',mth),('Mhh',mhh)]},
        heat_tail_constants=[51,470],sobolev_constant=16,variation_constant=160*16**4*4,
        reference_caps_exact=dict(midpoint={k:str(v) for k,v in cold[0].items()},time_variation={k:str(v) for k,v in delta.items()},
            r_Wj=list(map(str,field)),time_Wj=list(map(str,T)),second_time_Wj=list(map(str,TT)),
            r_H1_mid=str(rmid),s_L2_mid_lower=str(smid),N_mid=str(nmid)),
        scope='Analytic actual NS transfer with complete enclosed reference operators and original errors; no new Lean or evolution producer; no complete preceding/following/all-family pressure payment')
    return result

def inputs():
    require(cp.c.digest(ROOT/'caloric_departure_pressure_results.json')==INPUT_PIN,
            'CRP1: the accepted original caloric contract is pinned')
    incoming=json.loads((ROOT/'caloric_departure_pressure_results.json').read_text())
    require(cp.c.digest(ROOT/'caloric_departure_pressure.py')==incoming['source_sha256'],
            'CRP1: the accepted complete caloric source is unchanged')
    cp.inputs()
    for name,sha in incoming['dependencies_sha256'].items():
        require(Path(name).name==name and cp.c.digest(ROOT/name)==sha,
                'CRP1: every complete incoming mathematical source is unchanged')
    return ehr.inputs()


def scalar_checks(window,original,prefix):
    import sympy as sy
    x=sy.symbols('x')
    require(sy.expand((3*x-4)**2*(3*x*x+8*x+16)-(27*x**4-256*x+256))==0,
            'CRP2: exact Young factorization pays every weighted H2 error')
    require(Q(1)+Q(8)*Q(22,7)/Q(12,7)<16 and Q(12,7)**2<3,
            'CRP2: the explicit periodic mean-zero Sobolev constant is below16')
    c=Q(99,5000);d=Q(68,5);m=Q(370)
    require((d-1)**2*c>=Q(22,7) and m>1/c
            and 4*c**3*(m-1/c)**2>=Q(22,7)
            and d**3<=51**2 and 3*m*d**2<=470**2,
            'CRP3: complete infinite Gaussian tails have the stated heat prices')
    require(window['raw_sha256']==ehr.RAW_PIN and window['original_datum']==prefix['datum']
            and window['nu_exact']==str(NU)
            and window['physical_window_exact']==list(map(str,[TIME-HALF_TIME,TIME+HALF_TIME]))
            and window['heat_window_exact']==list(map(str,[TAU-HALF_TAU,TAU+HALF_TAU])),
            'CRP4: this is one original full-flow window and its current heat observer')
    ctl=prefix['records'][ehr.INDEX]['original_control'];err=window['inherited_original_errors']
    X,Y,A=map(Q,[err['X'],err['Y'],err['integrated_H2_error']])
    require(X==Q(ctl['Xmax']) and Y==Q(ctl['Ymax'])
            and A==Q(prefix['records'][ehr.INDEX]['error']['integrated_H2_error']),
            'CRP4: original full-velocity errors and the conservative H2 bill are carried')
    v={k:Q(a) for k,a in window['scalar_exact'].items()}
    c=window['reference_caps_exact'];mid={k:Q(a) for k,a in c['midpoint'].items()}
    delta={k:Q(a) for k,a in c['time_variation'].items()}
    require(v['r_H1']==Q(c['r_H1_mid'])+delta['H1']+5*NU*HALF_TIME+Y
            and v['planar_L2_lower']==Q(c['s_L2_mid_lower'])-delta['L2']-5*NU*HALF_TIME-X,
            'CRP5: current departure and generated-parent norms use the full original reference')
    n0=Q(c['N_mid'])+(mid['W0']+delta['W0'])*delta['H1']+mid['H1']*delta['W0']
    require(n0==v['N_reference'] and v['N_good']==n0+(mid['W0']+delta['W0'])*Y+(mid['W1']+delta['W1'])*X,
            'CRP5: complete N(v), transport, pressure and actual comparison errors remain')
    r0,r1,r2,r3,r4,r5=map(Q,c['r_Wj']);t0,t1,t2,t3=map(Q,c['time_Wj']);tt0,tt1=map(Q,c['second_time_Wj'])
    mtt=8*(4*r0**3*r1*tt0+r0**4*tt1+12*r0**2*r1*t0**2+8*r0**3*t0*t1)
    mth=8*(4*r0**3*r1*t2+r0**4*t3+12*r0**2*r1*t0*r2+4*r0**3*(t0*r3+r2*t1))
    mhh=8*(4*r0**3*r1*r4+r0**4*r5+12*r0**2*r1*r2**2+8*r0**3*r2*r3)
    pe={k:Q(a) for k,a in window['pressure_error_exact'].items()}
    ob={k:tuple(map(Q,a)) for k,a in window['point_observation'].items()}
    first=max(map(abs,ob['time_derivative']))*HALF_TIME+max(map(abs,ob['thermal_derivative']))*HALF_TAU
    second=(mtt*HALF_TIME**2+2*mth*HALF_TIME*HALF_TAU+mhh*HALF_TAU**2)/2
    d0,d1=51*X,470*X
    actual=32*(r0+d0)**3*(r1+d1)*d0+8*(r0+d0)**4*d1
    require(pe==dict(first=first,second=second,actual_error=actual,Mtt=mtt,Mth=mth,Mhh=mhh)
            and v['pressure_lower']==ob['pressure'][0]-first-second-actual,
            'CRP6: time, heat and infinite actual errors are all paid in the pressure lower bound')
    require(v['pressure_lower']>Q(3,10**8) and v['V_lower']==2*HALF_TAU*v['pressure_lower']/NU
            and v['V_lower']>Q(1,10**9),
            'CRP6: a nontrivial actual heat rectangle supplies positive current stock')
    L=Q(160*16**4*4)*v['r_H1']**4/NU
    k=27*Q(64)**4*v['planar_L2_lower']**4/NU**3
    b=k*v['V_lower']-L*v['N_good']
    require(v['variation_factor']==L and v['k_lower']==k
            and v['discount_minus_variation']==b and b>14*10**9,
            'CRP7: the unchanged original discount pays the complete resolved variation')
    bill=27*(10*L)**4*Y**6*A/(256*b**3)
    require(v['original_error_allowance']==bill and bill<Q(1,10**55),
            'CRP7: one original allowance pays every weighted subprefix, without resetting beta')
    require(v['r_H1']<Q(19,100) and v['planar_L2_lower']>Q(68,100)
            and v['N_good']<Q(8,5) and L*v['N_good']<4*10**8,
            'CRP7: the explicit readable bounds are conservative')
    lam,q0,nu0,n0,s0,v0,y0,a0,b0=sy.symbols('lam Q nu n s V Y A b',positive=True)
    factor=sy.Integer(160*16**4*4)
    scaled_L=factor*(lam*q0)**4/(lam*nu0)
    scaled_k=27*64**4*(lam*s0)**4/(lam*nu0)**3
    base_L=factor*q0**4/nu0;base_k=27*64**4*s0**4/nu0**3
    require(sy.simplify(scaled_L-lam**3*base_L)==0
            and sy.simplify(scaled_k*lam**4*v0-scaled_L*lam**2*n0
                            -lam**5*(base_k*v0-base_L*n0))==0
            and sy.simplify(27*(10*scaled_L)**4*(lam*y0)**6*(lam*a0)
                    /(256*(lam**5*b0)**3)
                    -lam**4*27*(10*base_L)**4*y0**6*a0/(256*b0**3))==0,
            'CRP8: complete rates and the carried allowance commute with all positive amplitude transport')
    return dict(sobolev_constant=16,complete_variation_constant=160*16**4*4,
        heat_tail_constants=[51,470],fixed_original_window_allowance='1/'+str(10**55),
        weighted_error_factorization='27x^4-256x+256=(3x-4)^2(3x^2+8x+16)',
        amplitude_transport=dict(domain='every lambda>0, u_lambda(t)=lambda u(lambda t), nu_lambda=lambda/5000',
            stock_power=4,complete_defect_power=5,causal_growth_power=1,error_allowance_power=4,
            fixed_original_parent_ratio=[3,1,1],full_independent_family_paid=False))


def main(args):
    original,prefix=inputs();target=ROOT/'caloric_reached_payment_results.json'
    if args.archive_dir is not None:
        window=calculate(args.archive_dir)
    else:
        require(not args.write_results,'A new field receipt requires its pinned original archive')
        window=json.loads(target.read_text())['actual_window_enclosure']
    scalar=scalar_checks(window,original,prefix)
    fixtures=[cp.exact_fixture(cp.triad(sign),NU,'complete_phase_'+str(sign)) for sign in [1,-1]]
    result=dict(source_sha256=cp.c.digest(Path(__file__)),input_receipt_sha256=INPUT_PIN,
        actual_window_enclosure=window,exact_scalar_contract=scalar,complete_operator_fixtures=fixtures,
        universal_complete_variation_bound_analytic=True,actual_later_window_paid_analytic=True,
        complete_original_history_paid=False,complete_independent_family_paid=False,
        arbitrary_history_paid=False,new_Lean_PDE_certificate=False)
    result['dependencies_sha256']=dict(sorted((z.name,cp.c.digest(z)) for mod in tuple(sys.modules.values())
        if (name:=getattr(mod,'__file__',None)) and (z:=Path(name).resolve()).parent==ROOT
        and z!=Path(__file__).resolve()))
    encoded=json.dumps(result,indent=2)+'\n'
    if args.write_results:target.write_text(encoded)
    else:require(target.read_text()==encoded,'CRP8: fresh exact prices and requested field replay match all receipt bytes')
    print(json.dumps(dict(status='Complete caloric variation bounded and one original later window paid analytically',
        incoming_sources=len(result['dependencies_sha256']),full_field_replayed=args.archive_dir is not None,
        complete_original_history_paid=False,complete_independent_family_paid=False),indent=2),flush=True)


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--archive-dir',type=Path,help='Directory containing the pinned original slab-31.npz')
    parser.add_argument('--write-results',action='store_true')
    main(parser.parse_args())
