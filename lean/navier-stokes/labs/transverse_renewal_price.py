"""Uniform transverse tilt prices and a compatible snapshot diagnostic.

The norm payments are analytic, not new Lean certificates. Snapshot mode
reads one existing Galerkin field and its original datum. It neither
evolves Navier--Stokes nor reconstructs a missing time integral.
"""
import argparse
import hashlib
import json
import numpy as np
import sympy as s
import mixed_parent_action as f
from full_history import cross


def exact_prices():
    R, delta = s.symbols('R delta', positive=True)
    a = s.Rational(3, 2)/(delta**2+R**2)**s.Rational(1, 4)
    f.zero((a*R)**4-s.Rational(81, 16)*R**4/(delta**2+R**2),
           'the fourth-power test is bounded by 81 R^2/16')
    f.zero((a*R**2)**s.Integer(4)-s.Rational(81, 16)*R**8/(delta**2+R**2),
           'the tensor test is bounded by 3 R^(3/2)/2')
    f.zero(s.Rational(81,16)*R**2-(a*R)**4
           -s.Rational(81,16)*delta**2*R**2/(delta**2+R**2),
           'the fourth-power vector deficit is explicitly nonnegative')
    f.zero(s.Rational(81,16)*R**6-(a*R**2)**4
           -s.Rational(81,16)*delta**2*R**6/(delta**2+R**2),
           'the fourth-power tensor deficit is explicitly nonnegative')
    M0, M1, E, nu, spent = s.symbols('M0 M1 E nu spent', positive=True)
    coeff = 3*s.sqrt(2*M0)
    bank = coeff*(2*E/nu-spent)
    f.zero(s.diff(bank, spent)+coeff, 'the uniform tilt fee uses the same original spent clock')
    f.zero(coeff.subs(M0, 2*M1)-6*s.sqrt(M1), 'the bound M0<=2 M1 gives coefficient six')
    lam = s.symbols('lambda', positive=True)
    original_fee = bank.subs(spent, 0)
    scaled_fee = original_fee.subs({M0:lam**2*M0,E:E/lam}, simultaneous=True)
    f.zero(scaled_fee-original_fee, 'the new tilt allowance has the required whole-space scaling')
    f.zero(lam**s.Rational(5,4)*lam**s.Rational(3,4)*lam**(-2)-1,
           'the complete joint L4 price has critical whole-space scaling')
    return {
        'uniform_delta_test': '||a_h r||4<=3||r||2^(1/2)/2 and ||a_h r r^T||_(4/3)<=3||r||2^(3/2)/2',
        'compatible_derivative': '||partial_3 bh_h||2<=||r||2 for the SAME solenoidal bh and curl',
        'normal_clip': 'n=clip(full eta3,[-2M0,2M0]), q=eta3-n; clip BEFORE P=I-exp(sigma Delta)',
        'uniform_bounded_tilt': '|Tlow|<=3sqrt(2M0) Zeta for EVERY delta>0 and actual prefix',
        'original_fee': '6sqrt(2M0) E0/nu, charged once; no delta^(-1/2)',
        'best_existing_price': 'Ctilt=min(6M0/sqrt(delta),3sqrt(2M0)); use Jtilt=Ctilt(2E0/nu-integral Zeta)',
        'original_strain_bound': 'coefficient<=6sqrt(M1) when M0<=2M1',
        'overflow_price': '|Q|<=3(C_curl4+1)sqrt(||q||infinity) Zeta; C_curl4 is the fixed horizontal Hcurl L4 tensor norm',
        'joint_price': '|M+Q|<=3(||sym Hcurl(Pq)-Hdiv(eH)||4+||Pq||4)||r||2^(3/2)/2',
        'unpaid': 'the original-data integral of this joint price minus nu Dperp/2; energy alone does not supply it',
        'scope': 'exact algebra plus stated analytic Holder, heat-contraction and multiplier estimates; no new regularity theorem'}


def observe(m, state, time, delta, sigma, reflection):
    if min(delta, sigma) <= 0 or not np.isfinite(delta+sigma+time):
        raise ValueError('finite positive original scales required')
    b = state-m.initial*np.exp(-m.viscosity*time*m.ksq)
    P = -np.expm1(-sigma*m.ksq)
    decode = (lambda h, parity: m.decode(h, parity)) if reflection else (lambda h, parity: m.ifft(h).real)
    def derivative(h, parity, j):
        if not reflection:
            return decode(1j*m.k[j]*h, None)
        target=list(parity); sign=1 if target[j] else -1; target[j]=1-target[j]
        return decode(sign*m.k[j]*h, tuple(target))
    wh = -cross(m.k,b) if reflection else 1j*cross(m.k,b)
    wp = [(0,1,1),(1,0,1),(1,1,0)]
    vp = [(1,0,0),(0,1,0),(0,0,1)]
    eta = np.array([decode(wh[i],wp[i]) for i in range(3)])
    v = np.array([decode(P*wh[i],wp[i]) for i in range(3)])
    bh = P*b
    kx,ky,kz=m.k; kh2=kx*kx+ky*ky
    inv=np.divide(1.,kh2,out=np.zeros_like(kh2),where=kh2>0)
    # The original Kida datum has exactly ||omega0_3||infinity=8.
    nraw=np.clip(eta[2],-16.,16.)
    nh=m.encode(nraw,wp[2]) if reflection else m.fft(nraw)
    if not reflection:
        nh[np.any(np.abs(m.k)==m.n/2,axis=0)]=0
    nback=decode(nh,wp[2])
    lost=float(np.linalg.norm(nback-nraw)/max(np.linalg.norm(nraw),1e-300))
    pn=decode(P*nh,wp[2]); pq=v[2]-pn
    qraw=eta[2]-nraw
    qhat=P*(wh[2]-nh)
    def hc(h):
        xx=decode((1 if reflection else -1)*kx*ky*inv*h,(0,0,0))
        xy=decode(.5*(kx*kx-ky*ky)*inv*h,(1,1,0))
        return xx,xy,-xx
    ehat=kz*bh[2] if reflection else 1j*kz*bh[2]
    ee=(decode(kx*kx*inv*ehat,(0,0,0)),
        decode((-1 if reflection else 1)*kx*ky*inv*ehat,(1,1,0)),
        decode(ky*ky*inv*ehat,(0,0,0)))
    cq=hc(qhat); cn=hc(P*nh)
    p,q=v[:2]; r2=p*p+q*q; a=1.5/(delta*delta+r2)**.25
    contraction=lambda T:a*(p*p*T[0]+2*p*q*T[1]+q*q*T[2])
    dh=[derivative(bh[i],vp[i],2) for i in range(2)]
    tilt=a*(p*dh[0]+q*dh[1])
    M=-contraction(ee); Qc=contraction(cq); Qt=pq*tilt; Tl=pn*tilt
    pure=np.zeros_like(r2)
    for i in range(2):
        for j in range(3):
            pure+=a*v[i]*v[j]*derivative(bh[i],vp[i],j)
    pieces=contraction(cn)+M+Qc+Qt+Tl
    error=float(np.max(np.abs(pieces-pure)))
    D=np.zeros_like(r2)
    for j in range(3):
        dr=[derivative(P*wh[i],wp[i],j) for i in range(2)]
        D+=a*(dr[0]**2+dr[1]**2-(p*dr[0]+q*dr[1])**2/(2*(delta*delta+r2)))
    integral=(lambda x:float(m.area*np.sum(x))) if reflection else (lambda x:float((2*np.pi)**3*np.mean(x)))
    norm4=lambda x:integral(x*x*x*x)**.25
    tensor4=lambda T:integral((T[0]**2+2*T[1]**2+T[2]**2)**2)**.25
    rr=integral(r2)**.5; ze=integral(np.sum(eta*eta,axis=0))
    dd=integral(dh[0]**2+dh[1]**2)**.5
    ee2=integral(decode(ehat,(0,0,0))**2)**.5
    joint=tuple(cq[i]-ee[i] for i in range(3))
    price=1.5*(tensor4(joint)+norm4(pq))*rr**1.5
    separate=1.5*(tensor4(cq)+tensor4(ee)+norm4(pq))*rr**1.5
    Mv,Qcv,Qtv,Tv,Dv=map(integral,[M,Qc,Qt,Tl,D])
    Zu=float(m.area*np.sum(m.ksq*np.sum(state*state,axis=0))) if reflection else integral(np.sum(np.array([decode((1j if not reflection else 1)*cross(m.k,state)[i],wp[i]) for i in range(3)])**2,axis=0))
    scale=max(1.,float(np.max(np.abs(pure))))
    if error>1e-9*scale or dd>rr*(1+1e-10) or ee2>.5*rr*(1+1e-10):
        raise ArithmeticError('joint reconstruction or compatible L2 multiplier failed')
    if abs(Mv+Qcv+Qtv)>price+1e-8*max(1.,price):
        raise ArithmeticError('measured joint Holder price failed')
    return {'sigma_original':sigma,'delta_original':delta,'time':time,
        'meridional':Mv,'overflow_curl':Qcv,'overflow_tilt':Qtv,'bounded_normal_tilt':Tv,
        'residual_M_plus_Q':Mv+Qcv+Qtv,'own_transverse_diffusion':Dv,
        'residual_half_excess':Mv+Qcv+Qtv-.5*m.viscosity*Dv,
        'joint_L4_price':price,'separate_L4_price':separate,
        'joint_over_separate_price':price/separate if separate else 1.,
        'new_uniform_bounded_tilt_price':12.*ze,
        'old_bounded_tilt_price':48.*ze/np.sqrt(delta),
        'generated_enstrophy':ze,'full_gradient_energy':Zu,
        'residual_half_excess_over_upper_clock':(Mv+Qcv+Qtv-.5*m.viscosity*Dv)/(np.sqrt(10)*(Zu+ze)) if Zu+ze else 0.,
        'normal_overflow_max':float(np.max(np.abs(qraw))),
        'horizontal_high_curl_max':float(np.max(np.sqrt(r2))),
        'reconstruction_max_error':error,'clipping_representation_relative_L2_loss':lost,
        'scope':'one frozen Galerkin field; original scales and heat retained; NOT a complete-prefix payment or continuum enclosure'}


def calibration():
    from kida_pelz_symmetry import ReflectionFlow
    from kida_pelz_history import KidaPelzFlow
    reports=[]
    for cls,reflection in [(ReflectionFlow,True),(KidaPelzFlow,False)]:
        m=cls(48,.001,[])
        state=m.initial+5*(m.rhs(m.initial)[0]+m.viscosity*m.ksq*m.initial)
        if not reflection:
            phase=np.exp(1j*np.sum(m.k,axis=0)*np.pi/m.n)
            m.initial=m.initial*phase;state=state*phase
        reports.append(observe(m,state,.3,10.,.0001,reflection))
    keys=['meridional','overflow_curl','overflow_tilt','bounded_normal_tilt',
          'residual_M_plus_Q','own_transverse_diffusion','joint_L4_price',
          'separate_L4_price','generated_enstrophy','full_gradient_energy']
    errors={k:abs(reports[0][k]-reports[1][k]) for k in keys}
    if any(errors[k]>1e-8*max(1.,abs(reports[0][k])) for k in keys):
        raise ArithmeticError('independent complex and reflection operators disagree')
    return {'independent_operator_errors':errors,'reflection_fixture':reports[0],
            'fixture_scope':'solenoidal spatial fixture; not an evolved history'}


def checkpoint(path):
    from kida_pelz_symmetry import ReflectionFlow
    # Read a coherent atomic replacement once; never modify a live checkpoint.
    with np.load(path,allow_pickle=False) as data:
        cfg=json.loads(str(data['configuration']))
        state=data['velocity'].copy();original=data['original_initial'].copy()
        time=float(data['time']);source=str(data['source_sha256'])
    if cfg['n']<48 or cfg['n']%2 or source!='692ec38e4af20be18e64db93fe91abb5a1b0ca96679b3f4aa50e26b5cdd1901a':
        raise ValueError('identified original critical Kida recorder required')
    if not np.isfinite(time+cfg['viscosity']) or time<0 or cfg['viscosity']<=0:
        raise ValueError('nonnegative time and positive viscosity required')
    m=ReflectionFlow(cfg['n'],cfg['viscosity'],[])
    off=original*(m.ksq!=11)
    if state.shape!=m.initial.shape or np.linalg.norm(off)>1e-12*np.linalg.norm(original) or not np.all(np.isfinite(state)):
        raise ValueError('original shell, shape or finite state failed')
    reference=m.initial*(m.ksq==11)
    if np.linalg.norm(original-reference)>1e-12*np.linalg.norm(reference):
        raise ValueError('checkpoint original datum differs from the stated Kida datum')
    m.initial=original
    report=observe(m,state,time,10.,m.viscosity/10.,True)
    report.update({'n':cfg['n'],'viscosity':m.viscosity,'original_strain_bound':10.,
        'original_strain_bound_scope':'valid original upper bound, NOT an assertion ||grad u0||op,infinity=10',
        'recorder_source_sha256':source,'velocity_sha256':hashlib.sha256(state.tobytes()).hexdigest(),
        'new_NS_evolution':False,'complete_prefix_transverse_integral_available':False})
    return report


if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--checkpoint')
    args=ap.parse_args()
    out={'exact':exact_prices(),'calibration':calibration()}
    if args.checkpoint:
        out['existing_history_snapshot']=checkpoint(args.checkpoint)
    print(json.dumps(out,indent=2,sort_keys=True,allow_nan=False))
