"""Critical stretching as a signed velocity-cross-curl completion.

The uniform-viscosity NS interval and resulting clock obstruction are
analytic arguments. Exact algebra and finite snapshot checks do not
certify an arbitrary-data history bound or a continuum error enclosure.
"""
import argparse
import json
from pathlib import Path
import numpy as np
from full_history import cross
from kida_pelz_symmetry import ReflectionFlow
from critical_joint_replay import generated_fields, reflection_observation


def exact_check():
    import sympy as s
    import mixed_parent_action as f
    from generated_curl_critical import datum, inner
    x,y,z,r,delta,a,c,nu=s.symbols('x y z r delta a c nu',positive=True)
    v=s.Matrix([x,y,z]);phi=(delta**2+v.dot(v))**s.Rational(3,4)-delta**s.Rational(3,2)
    aa=3/(2*(delta**2+r**2)**s.Rational(1,4))
    cc=1-r**2/(2*(delta**2+r**2))
    Hess=s.hessian(phi,(x,y,z)).subs({x:0,y:0,z:r})
    f.need(s.simplify(Hess-aa*s.diag(1,1,cc))==s.zeros(3),'exact regularized critical Hessian')
    b1,b2=s.symbols('b1 b2',real=True);L=s.Matrix([r*b2,-r*b1,0])
    Q=s.Matrix([[0,-L[2],L[1]],[L[2],0,-L[0]],[-L[1],L[0],0]])
    H=a*s.diag(1,1,c);entries=s.symbols('g:9',real=True);G=s.Matrix(3,3,entries)
    G[2,2]=-G[0,0]-G[1,1]
    HG=H*G;curlf=s.Matrix([HG[2,1]-HG[1,2],HG[0,2]-HG[2,0],HG[1,0]-HG[0,1]])
    norm=lambda A:s.trace(A.T*H*A)
    pair=s.trace(G.T*H*Q);K=norm(Q);D=norm(G)
    f.zero(pair-L.dot(curlf),'exact cross-matrix dual pairing')
    f.zero(K-a*(1+c)*L.dot(L),'sharp coefficient uses L perpendicular to eta')
    f.zero(pair-nu*D/2-K/(2*nu)+nu*norm(G-Q/nu)/2,'full signed completed square')
    f.zero(s.trace(Q),'optimal matrix preserves the divergence-free jet constraint')
    f.zero((pair-nu*D/2-K/(2*nu)).subs(dict(zip(entries,list(Q/nu)))),'sharp algebraic maximum')
    u=datum(s.Rational(1,4));V,pressure=f.source(u);eta=f.curl(V)
    vxw=[f.add(f.times(V[1],eta[2]),f.scale(-1,f.times(V[2],eta[1]))),
         f.add(f.times(V[2],eta[0]),f.scale(-1,f.times(V[0],eta[2]))),
         f.add(f.times(V[0],eta[1]),f.scale(-1,f.times(V[1],eta[0])))]
    f.exact(f.curl(vxw),f.Lie(V,eta),'complete curl identity with transport retained')
    W=f.energy(vxw);f.zero(W-s.Rational(5054805,16777216),'positive actual first-generated cross energy')
    I=inner(vxw,f.curl(eta));f.zero(I-s.Rational(421,16384),'independent integrated quadratic weak identity')
    f.need(W>0 and bool(pressure),'complete actual pressure and nonzero generated cross product')
    t,S=s.symbols('t S',positive=True)
    f.zero(s.integrate(2*a*t**4,(t,0,S))-2*a*S**5/5,'leading complete Lamb clock')
    amplitude,length=s.symbols('amplitude length',positive=True)
    cost=amplitude**s.Rational(3,2)/length**s.Rational(3,2)
    clock=amplitude/length**2;strain=amplitude*length
    f.zero(s.sqrt(strain)*clock-cost,'whole-space two-parameter source-clock covariance')
    Kscale=amplitude**s.Rational(5,2)/length**s.Rational(5,2)
    f.zero(Kscale/(amplitude/length)-cost,'both signed completion terms have the full critical covariance')
    return {'critical_Hessian':'a diag(1,1,1-r^2/(2rho^2)) in the eta-aligned frame',
        'full_scaling_audit':'u_new=A u(Bx,ABt), nu_new=A nu/B: I and sqrt(M1)S_E both scale as (A/B)^(3/2) on R3',
        'dual_norm':'K=a(2-r^2/(2rho^2))|b cross eta|^2',
        'signed_completion':'Rself-nu D/2=int K/(2nu)-(nu/2)int||grad eta-[b cross eta]_cross/nu||_H^2',
        'first_generated_cross_energy_mean':str(W),'first_generated_quadratic_self_work_mean':str(I),
        'initial_pressure_modes':len(pressure),'uniform_small_time_Lamb_clock':'int K=2a_delta W_physical S^5/5+O(S^6), uniformly 0<nu<=1',
        'failed_sufficient_price':'int K<=2nu C_D sqrt(M1) integral(Zu+Zb), for fixed delta and one C_D independent of viscosity',
        'obstruction':'same smooth datum and fixed original S0: left >=c0>0, right ->0 as nu->0',
        'analytic_input':'uniform local high-Sobolev NS/Taylor bounds; no mode closure or force',
        'scope':'rejects discarding the compensating square for this clock; signed coupling and full-data allowance OPEN'}


def observe(model,u,t,delta):
    bh,r2,work,Dold,_,_=reflection_observation(model,u,t,delta)
    b=model.ifft(bh);wh=-cross(model.k,bh)
    eta=model.decode_vector(wh,model.vorticity_parities)
    rho2=delta**2+r2;a=1.5/rho2**.25
    L=cross(b,eta);K=a*(2-r2/(2*rho2))*np.sum(L*L,axis=0)
    curlf=np.zeros_like(eta);D=np.zeros_like(r2);square=np.zeros_like(r2)
    for j in range(3):
        d=[]
        for i in range(3):
            parity=list(model.vorticity_parities[i]);sign=1 if parity[j] else -1;parity[j]=1-parity[j]
            d.append(model.decode(sign*model.k[j]*wh[i],tuple(parity)))
        d=np.array(d);dot=np.sum(eta*d,axis=0)
        Hd=a*(d-eta*dot/(2*rho2))
        ej=np.zeros((3,1,1,1));ej[j]=1
        curlf+=cross(ej,Hd)
        D+=a*(np.sum(d*d,axis=0)-dot*dot/(2*rho2))
        shift=d-cross(L,ej)/model.viscosity
        shift_dot=np.sum(eta*shift,axis=0)
        square+=a*(np.sum(shift*shift,axis=0)-shift_dot*shift_dot/(2*rho2))
    lambpair=np.sum(L*curlf,axis=0);volume=model.area
    R=float(volume*np.sum(work));RL=float(volume*np.sum(lambpair));DD=float(volume*np.sum(D))
    positive=float(volume*np.sum(K)/(2*model.viscosity))
    negative=float(.5*model.viscosity*volume*np.sum(square))
    residual=RL-.5*model.viscosity*DD-positive+negative
    if abs(residual)>1e-10*max(1,positive,negative):
        raise ArithmeticError('pointwise completed-square quadrature does not close')
    if np.max(abs(D-Dold))>1e-10*max(1,float(np.max(Dold))):
        raise ArithmeticError('same full critical diffusion must be retained')
    Zu=float(volume*np.sum(model.ksq*np.sum(u*u,axis=0)))
    Zb=float(volume*np.sum(model.ksq*np.sum(bh*bh,axis=0)))
    return {'time':t,'Rself':R,'Rself_weak_cross_pair':RL,'weak_identity_quadrature_residual':RL-R,
        'Deta':DD,'half_excess':R-.5*model.viscosity*DD,'unsigned_completion_price':positive,
        'compensating_square':negative,'algebraic_completion_residual':residual,
        'cancelled_fraction':negative/positive if positive else None,
        'unsigned_price_over_sqrt10_source_clock':positive/(np.sqrt(10)*(Zu+Zb)),
        'signed_price_over_sqrt10_source_clock':(R-.5*model.viscosity*DD)/(np.sqrt(10)*(Zu+Zb)),
        'generated_cross_energy':float(volume*np.sum(L*L)),
        'scope':'one fixed Galerkin field; weak identity residual is quadrature, not a PDE error bound'}


def snapshot(path,delta):
    with np.load(path,allow_pickle=False) as data:
        cfg=json.loads(str(data['configuration']));t=float(data['time']);u=data['velocity'].copy()
    if cfg.get('backend')!='reflections':raise ValueError('existing reflection snapshot required')
    m=ReflectionFlow(cfg['n'],cfg['viscosity'],[])
    if u.shape!=m.initial.shape:raise ValueError('snapshot shape')
    out=observe(m,u,t,delta);out.update({'n':cfg['n'],'delta_original':delta,'viscosity':cfg['viscosity'],'resolution':m.resolution(u)})
    return out


def check():
    exact=exact_check();m=ReflectionFlow(48,.001,[])
    u=m.initial+.1*(m.rhs(m.initial)[0]+m.viscosity*m.ksq*m.initial)
    calibration=observe(m,u,.3,10.)
    if abs(calibration['weak_identity_quadrature_residual'])>1e-8:
        raise ArithmeticError('independent weak critical work fixture')
    return {'exact':exact,'spatial_calibration':calibration,
        'calibration_scope':'tangent field is an operator fixture, not an evolved NS solution'}


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--check',action='store_true')
    p.add_argument('--checkpoint');p.add_argument('--delta',type=float,default=10.);p.add_argument('--output')
    a=p.parse_args()
    if not np.isfinite(a.delta) or a.delta<=0:p.error('positive finite regularizer required')
    if a.check:out=check()
    elif a.checkpoint:out=snapshot(a.checkpoint,a.delta)
    else:p.error('supply --check or --checkpoint')
    raw=json.dumps(out,indent=2,sort_keys=True,allow_nan=False)+'\n'
    if a.output:Path(a.output).write_text(raw)
    else:print(raw,end='')
