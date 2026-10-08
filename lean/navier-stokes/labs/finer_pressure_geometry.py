#!/usr/bin/env python3
"""Exact finer direction diffusion and complete pressure-covariance evolution.

Includes an independently checked sharp matrix inequality, whole Fourier
identities, an actual all-time cellular calibration and a stronger consequence
of the existing original-prefix receipt. The inherited PDE certificate is
analytic/computational; these checks do not regenerate its raw references,
prove an arbitrary-history payment or add Lean theorems.
"""
from fractions import Fraction as Q
import argparse
import hashlib
import json
from pathlib import Path
import sys
import sympy as sy
import finer_pressure_reversal as fp
f,c,m,hr,pm=fp.f,fp.c,fp.m,fp.hr,fp.pm
mat=fp.ag.pm
sc,require=fp.scalar,fp.require

def times(field,vector):return [f.mul(field,a) for a in vector]
def mean(field):return Q(str(hr.mean(field)))
def cross(a,b):
    return [f.add(f.mul(a[(i+1)%3],b[(i+2)%3]),
                  f.scale(-1,f.mul(a[(i+2)%3],b[(i+1)%3]))) for i in range(3)]
def pressure(a):return f.tensor_pressure(f.tensor(a,a))

def matrix_bound():
    a=sy.symbols('a',real=True)
    b=sy.Matrix(3,3,sy.symbols('b0:9',real=True))
    b[0,0]=-b[1,1]-b[2,2]
    r=sy.Matrix([a,0,0]);sq=(r.dot(r))
    angular=sq*sum(v*v for v in b)-sum(v*v for v in b.T*r)
    stream=2*(r.T*b*r)[0]
    gap=8*sq*angular-stream**2
    sos=4*a**4*((b[1,1]-b[2,2])**2
                  +2*(b[1,0]**2+b[1,2]**2+b[2,0]**2+b[2,1]**2))
    require(sy.expand(gap-sos)==0,'Sharp trace-free pointwise bound in an orthogonal frame')
    sharp=b.subs({b[1,1]:1,b[2,2]:1,b[1,0]:0,b[1,2]:0,b[2,0]:0,b[2,1]:0})
    require(sy.expand((8*sq*(sq*sum(v*v for v in sharp)-sum(v*v for v in sharp.T*r))
                       -(2*(r.T*sharp*r)[0])**2))==0,
            'The pointwise coefficient eight is attained')
    x,y,nu=sy.symbols('x y nu', positive=True)
    gap=(16*y*y/(5*nu)
         -(8*sy.sqrt(8)*x*y/5-8*nu*x*x/5))
    require(sy.simplify(gap-8*nu*(x-sy.sqrt(2)*y/nu)**2/5)==0,
            'Complete square prices the sharp covariance bound with all angular diffusion')
    return dict(status='Trace-free sharp sum-of-squares and covariance price passed',
                coefficient=8,proof_domain='Every real trace-free 3x3 matrix and vector, by orthogonal invariance; zero vector included.')

def field_check(u,nu,label,finer):
    r=finer(u);v=c.addv(u,c.scale(-1,r));N=c.nonlinear(u)
    h=c.addv(N,c.scale(-1,finer(N)),hr.solenoidal(hr.adv(u,v)),
             c.scale(-1,hr.projection(hr.adv(r,v))))
    rt=c.addv(c.scale(sc(nu),m.lap(r)),finer(N))
    pi=pressure(r);b=f.grad(pi);s=c.addv(b,h)
    hr.same(c.addv(rt,hr.adv(u,r),c.scale(-sc(nu),m.lap(r))),c.scale(-1,s),
            'Complete original material equation')
    square=f.dot(r,r);cube=m.cubic_velocity(r);gradient=[pm.derivative(r,j) for j in range(3)]
    angular=f.add(*(f.dot(cross(r,a),cross(r,a)) for a in gradient))
    M=sum(pm.pair(times(square,a),a) for a in gradient)
    D=pm.energy(f.grad(square));G=mean(angular);F=mean(f.mul(square,square));E=pm.energy(r)
    require(M==D/4+G and G>0,'Complete nonzero direction diffusion and amplitude decomposition')
    P=fp.pressure(r);J=pm.pair(cube,h);Fdot=4*pm.pair(cube,rt)
    require(Fdot+3*nu*D+4*nu*G==4*P-4*J,'Full quartic geometry identity')
    original=Q(8,5)*P-Q(4,5)*nu*D
    full=original-Q(8,5)*nu*M
    angle=original-Q(8,5)*nu*G
    require(full==Q(2,5)*Fdot+Q(8,5)*J and angle==full+Q(2,5)*nu*D,
            'Exact normalized full-diffusion and sharper continuation costs')
    mu=mean(f.mul(square,pi))/E
    q=f.add(pi,{f.ORIGIN:sc(-mu)})
    z=times(q,r);B=pm.energy(z)
    require(pm.pair(z,r)==0,'Pressure mean is optimized against the same receiver')
    require(P==mean(f.mul(q,f.dot(r,f.grad(square)))) and P*P<=8*B*G and P!=0,
            'Informative full signed pressure covariance and geometric bound')
    pit=f.tensor_pressure(mat.symmetric_product(r,rt))
    sqt=f.scale(2,f.dot(r,rt));Et=2*pm.pair(r,rt)
    mut=(mean(f.add(f.mul(sqt,pi),f.mul(square,pit)))-mu*Et)/E
    zt=c.addv(times(q,rt),times(f.add(pit,{f.ORIGIN:sc(-mut)}),r))
    comm=f.add(f.dot(u,f.grad(pi)),f.scale(-1,f.tensor_pressure(mat.matrix_adv(u,f.tensor(r,r)))))
    td=mat.matrix_add(*(f.tensor(a,a) for a in gradient))
    Lpi=f.add(comm,f.scale(-1,f.tensor_pressure(mat.matrix_add(mat.symmetric_product(s,r),
                                  mat.matrix_scale(sc(2*nu),td)))))
    f.equal(f.add(pit,f.dot(u,f.grad(pi)),f.scale(-sc(nu),f.lap(pi))),Lpi,
            'Whole scalar pressure commutator and both material legs')
    mixed=c.addv(*(times(f.grad(pi)[j],gradient[j]) for j in range(3)))
    source=c.addv(c.scale(-1,times(q,s)),times(Lpi,r),c.scale(-sc(2*nu),mixed))
    hr.same(c.addv(zt,hr.adv(u,z),c.scale(-sc(nu),m.lap(z))),
            c.addv(source,c.scale(-sc(mut),r)),
            'Complete joint-field source includes the evolving weighted mean')
    Bdot=2*pm.pair(z,zt);diff=2*nu*pm.gradient_pair(z,z)
    require(Bdot+diff==2*pm.pair(z,source),
            'Independent full pressure-covariance derivative retains mixed diffusion')
    pieces=dict(local_pressure=-2*pm.pair(z,times(q,b)),
                local_parent=-2*pm.pair(z,times(q,h)),
                transport_commutator=2*pm.pair(z,times(comm,r)),
                full_pressure_response=-2*pm.pair(z,times(f.tensor_pressure(mat.matrix_add(
                    mat.symmetric_product(s,r),mat.matrix_scale(sc(2*nu),td))),r)),
                mixed_diffusion=-4*nu*pm.pair(z,mixed),complete_diffusion=-diff)
    require(sum(pieces.values())==Bdot,'Every signed source and full diffusion term is retained')
    return dict(label=label,nu=str(nu),F=str(F),P=str(P),M=str(M),D=str(D),G=str(G),
                weighted_mean=str(mu),pressure_variance=str(B),pressure_bound_squared=str(8*B*G),
                Bprime=str(Bdot),Bprime_terms={k:str(v) for k,v in pieces.items()},
                full_cost_div_weight=str(full),angle_cost_div_weight=str(angle),
                scope='Complete exact field identities; special-family reachability is not asserted.')

def receipt_check(path):
    data=json.loads(path.read_text())
    require(Q(data['nu_exact'])==Q(1,5000) and Q(data['T_exact'])==Q(45,64)
            and len(data['records'])==45,'Same original stated physical prefix')
    require(data['curve_sha256']==
            '560963adf30017746f08f76ccce1d2c4051bdf8b0d0bc3c3a6dc8e5a679f0a2f',
            'The inherited receipt is the complete accepted original curve')
    reference=[Q(v) for v in data['reference_lower_interval']]
    error=Q(data['complete_transfer_price']);lower=Q(data['actual_signed_cost_lower'])
    upper=reference[1]+error
    require(Q(43,125000000)<lower<=reference[0]-error,
            'Full quartic-diffusion expression has the same inherited positive lower bound')
    require(upper<Q(3503,10**10),
            'Symmetric endpoint and parent-work transfer also supplies the full-cost upper bound')
    return dict(status='Inherited original-prefix full-diffusion consequence passed',
                complete_full_diffusion_cost_lower=str(Q(43,125000000)),
                complete_full_diffusion_cost_upper=str(Q(3503,10**10)),
                enclosed_expression_interval=[str(reference[0]-error),str(upper)],
                sharper_angle_cost_lower=str(Q(43,125000000)),
                receipt_sha256=hashlib.sha256(path.read_bytes()).hexdigest(),
                curve_sha256=data['curve_sha256'],nu_exact=data['nu_exact'],T_exact=data['T_exact'],
                interpretation='a_full integrates exactly to W(T)-1+(8/5)integral wJ; a_angle is larger by nonnegative amplitude diffusion.',
                scope='Consequence of the existing analytic/computational actual-flow certificate; no new raw PDE enclosure or arbitrary-history payment.')

def cellular_calibration(finer):
    u=c.scale(sc(Q(1,2)),c.addv(fp.gp.ap.wave((2,2,0),(1,-1,0),sine=True),
                              fp.gp.ap.wave((2,-2,0),(1,1,0),sine=True)))
    hr.same(finer(u),u,'The full cellular calibration is in the finer field')
    hr.same(c.nonlinear(u),[{}, {}, {}],'Exact unforced nonlinear cellular flow has only pressure acceleration')
    hr.same(m.lap(u),c.scale(-8,u),'Exact heat evolution of the whole actual cell')
    square=f.dot(u,u);pi=pressure(u);grad=[pm.derivative(u,j) for j in range(3)]
    require(mean(f.mul(square,pi))==0,'The weighted pressure mean vanishes in this complete cell')
    B=mean(f.mul(square,f.mul(pi,pi)))
    F=mean(f.mul(square,square));D=pm.energy(f.grad(square))
    M=sum(pm.pair(times(square,a),a) for a in grad)
    G=sum(pm.energy(cross(u,a)) for a in grad)
    require(fp.pressure(u)==0 and B==Q(1,64)>0 and
            (F,D,M,G)==(Q(5,16),Q(2),Q(3,2),Q(1)),
            'Actual all-time pressure-work cancellation despite nonzero pressure variance and angular diffusion')
    return dict(velocity='A exp(-8 nu t)(sin(2x)cos(2y),-cos(2x)sin(2y),0)',
                pressure='A^2 exp(-16 nu t)(cos(4x)+cos(4y))/4',
                unit_F=str(F),unit_D=str(D),unit_M=str(M),unit_G=str(G),unit_B=str(B),
                pressure_work='0 for the entire history',
                variance='B(t)=A^6 exp(-48 nu t)/64',
                conservative_variance_reserve='R_B(t)=B(t)/(15 nu^2); R_Bprime+(16/(5nu))wB<=0',
                initial_variance_reserve='A^6/(960 nu^2)',
                scope='Exact actual unforced all-amplitude cellular calibration; it does not prove the complete coupled-family payment.')

if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--receipt',type=Path,default=Path(__file__).with_name('finer_pressure_cost_results.json'))
    args=parser.parse_args()
    finer,legs,shapes=fp.geometry()
    base=fp.ag.cc.initial((3,1,1),sine=False)
    seed=fp.evaluate_vector(legs,(3,1,1,Q(1,18),Q(1,12),Q(1,12)))
    q=c.addv(shapes[0],c.scale(sc(Q(1,2)),shapes[1]),c.scale(2,shapes[2]))
    tail=m.symmetrize(fp.gp.ap.wave((3,2,1),(2,-3,0),sine=True))
    u=c.addv(base,c.nonlinear(base),q,seed,tail)
    result=dict(matrix=matrix_bound(),fields=[field_check(u,Q(1),'complete_material',finer),
                   field_check(c.scale(-1,u),Q(2,7),'opposite_phase',finer)],
                calibration=cellular_calibration(finer),receipt=receipt_check(args.receipt),
                scope='Complete analytic geometry and inherited actual-prefix consequence, with independent exact fixtures; arbitrary-data history payment remains open.')
    root=Path(__file__).resolve().parent
    result['source_sha256']=hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
    dependencies={}
    for module in tuple(sys.modules.values()):
        name=getattr(module,'__file__',None)
        if not name:continue
        path=Path(name).resolve()
        if path.parent==root and path!=Path(__file__).resolve():
            dependencies[path.name]=hashlib.sha256(path.read_bytes()).hexdigest()
    result['dependencies_sha256']=dict(sorted(dependencies.items()))
    print(json.dumps(result,indent=2))
