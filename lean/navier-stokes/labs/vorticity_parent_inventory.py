"""Physical vorticity forecasts with an enstrophy parent inventory.

For an actual smooth unforced NS prefix ending by H, set tau=2H-t,
a=tau/H, omega=curl u, s=(grad u)omega and psi=omega+tau*s. Then

    V=||psi||_2^2+a||omega||_2^2 >= ||omega||_2^2,
    D=||grad psi||_2^2+a||grad omega||_2^2,
    Vprime+2nu*D=V/H-c_parent+S_pressure-4nu*tau^2*M1,

where c_parent=(a+2)||omega||_2^2/H+tau^2||s||_2^2/H is nonnegative.
The original heat pressure has a homogeneous relative coefficient at
most 2H||P_heat||_infinity; generated pressure and the signed mixed
viscous term M1 remain in the complete history price. A finite bound
for that price from arbitrary original data is OPEN.

The whole-field M0 cancellation uses Evan Miller's strain-vorticity
identity, arXiv:2407.02691v2, already represented in the project's
LocalWeightedCurlCancellation module. All fields use the same physical
velocity, canonical pressure and positive viscosity. The centered label
2H is algebraic and assumes no future NS solution there.

This checker certifies finite algebra, complete Fourier NS tangents,
coercivity, parent generation and exact NS scaling. It retains a
three-forecast comparison and a periodic fast-history stress test.
The local PDE remainder, continuum estimates and continuation adapters
are analytic arguments, not Lean certificates produced by this file.
No global regularity or automatic history payment is claimed.

Run: python3 lean/navier-stokes/labs/vorticity_parent_inventory.py
"""
import importlib.util
import json
from pathlib import Path
import sympy as s


def require(ok,label):
    if not ok:
        raise ArithmeticError(label)


def zero(value,label):
    entries=list(value) if isinstance(value,s.MatrixBase) else [value]
    residual=[s.factor(s.expand(v)) for v in entries]
    require(all(v==0 for v in residual),(label,residual))


def universal_completion():
    H=s.symbols('H',positive=True)
    t=s.symbols('t',real=True)
    w=s.Matrix(s.symbols('w:3',real=True))
    r=s.Matrix(s.symbols('r:3',real=True))
    taus=[j*H-t for j in [1,2,3]]
    T1=sum(taus)/3;T2=sum(q*q for q in taus)/3
    a=T1/H;Z=w.dot(w);R=r.dot(r);S=w.dot(r)
    psi=[w+q*r for q in taus]
    J=sum(p.dot(p) for p in psi)/3
    V=J+a*Z
    zero(T2-T1*T1-s.Rational(2,3)*H*H,'fixed three-probe variance')
    zero(V-Z-s.Rational(2,3)*H*H*R-((w+T1*r).dot(w+T1*r)+(a-1)*Z),
         'pointwise parent and stretch coercivity without determinant inventory')
    extra=-Z/H+2*a*S
    parent=(a+2)*Z/H+T2*R/H
    zero(extra-(V/H-parent),'exact enstrophy-attachment completion and nonnegative parent credits')
    x=s.symbols('x',real=True)
    ax=2-x
    zero(s.Rational(7,3)*ax-(ax*ax+s.Rational(2,3))-x*(s.Rational(5,3)-x),
         'pressure coefficient ratio is uniformly bounded on the full horizon')
    J0,Z0=s.symbols('J0 Z0',nonnegative=True)
    A=s.symbols('A',positive=True)
    zero((J0+A*Z0)**2-4*A*J0*Z0-(J0-A*Z0)**2,
         'the homogeneous pressure price requires no additive allowance')
    beta,nu,ap,source,visc,D,credit,slack=s.symbols(
        'beta nu ap source visc D credit slack',real=True)
    value=s.symbols('value',real=True)
    rate=(1/H+ap)*value+source+visc-2*nu*D-credit-slack
    discounted=beta*(rate-(1/H+ap)*value)
    bill=beta*(source+visc-nu*D-credit-slack)
    zero(discounted+nu*beta*D-bill,'one full diffusion budget and exact signed-history bill')
    center_J=(w+T1*r).dot(w+T1*r)
    center_V=center_J+a*Z
    center_parent=(a+2)*Z/H+T1*T1*R/H
    zero(extra-(center_V/H-center_parent),'one central forecast has the same exact completion')
    remainder=(a-1)*(6*a*a+3*a+1)/(6*(a+s.Rational(1,2)))
    square=(a+s.Rational(1,2))*(w+(a/(a+s.Rational(1,2)))*H*r).dot(w+(a/(a+s.Rational(1,2)))*H*r)
    zero(center_V-Z/2-H*H*R/3-square-remainder*H*H*R,
         'one central forecast and enstrophy retain both physical quantities')
    zero(T1*T1/a-H*H*a,'single-forecast pressure coefficient is Hsqrt(a)<=sqrt2 H')
    return dict(stock='V=mean||omega+tau_j Bomega||2^2+(T1/H)||omega||2^2',
                horizon='tau_j=jH-t,0<=t<=H,T1=2H-t,T2=T1^2+(2/3)H^2',
                coercivity='V>=Z+(2/3)H^2||Bomega||2^2; D>=Pal+(2/3)H^2||grad(Bomega)||2^2',
                pressure_price='|S_M|<=sqrt(T2/a)||M||op,infty V<=2H||M||op,infty V',
                parent_credit='(a+2)Z/H+(T2/H)||Bomega||2^2, a=T1/H in[1,2]',
                source='Vprime+2nu D=V/H-c_parent+S_Ph+S_Pg-4nu T2 M1',
                discounted_balance='beta V+nu int beta D=V0+C_V',
                center_inventory=dict(stock='V=||omega+tau Bomega||2^2+aZ, tau=2H-t,a=tau/H',
                    diffusion='D=||grad(omega+tau Bomega)||2^2+a Pal',
                    coercivity='V>=Z and V>=Z/2+H^2||Bomega||2^2/3; same gradient completion',
                    pressure_price='|S_M|<=Hsqrt(a)||M||op,infty V<=sqrt2 H||M||op,infty V',
                    parent_credit='(a+2)Z/H+(tau^2/H)||Bomega||2^2',
                    source='Vprime+2nu D=V/H-c_parent+S_Ph+S_Pg-4nu tau^2 M1',
                    role='main smaller candidate; three forecasts above retained as an exact diagnostic'),
                unpaid='original-data upper bound for complete generated-pressure/mixed-viscous C_V')


def kernel():
    spec=importlib.util.spec_from_file_location('actual_source',
        str(Path(__file__).with_name('pressure_history_source.py')))
    f=importlib.util.module_from_spec(spec);spec.loader.exec_module(f)
    return f


def sine(f,k):
    return {k:-f.II/2,tuple(-v for v in k):f.II/2}


def physical_case(kind):
    f=kernel()
    nu,H=f.QQ_I(2)/7,f.QQ_I(1)
    if kind=='existing-pressure':
        u=f.fixture()
    elif kind in ['existing-RS','old-contraction-counter']:
        base=[sine(f,tuple(1 if i==axis else 0 for i in range(3))) for axis in [1,2,0]]
        f.equal(f.tensor_pressure(f.tensor(base,base)),{},'accepted RS reference remains unchanged')
        N=[f.scale(-1,f.adv(base,v)) for v in base]
        amp=-16 if kind=='existing-RS' else 128
        u=[f.scale(amp,f.add(v,f.scale(f.QQ_I(1)/4,n))) for v,n in zip(base,N)]
    else:
        require(kind in ['rank-null-sine','rank-null-rescaled'],'no unregistered seed')
        S=[sine(f,tuple(1 if i==axis else 0 for i in range(3))) for axis in range(3)]
        u=[f.add(S[1],S[2]),f.add(S[0],f.scale(-1,S[2])),f.scale(-1,f.add(S[0],S[1]))]
        if kind=='rank-null-rescaled':
            u=[{tuple(2*v for v in k):2*c for k,c in field.items()} for field in u]
            H=f.QQ_I(1)/4
    mean=lambda a,b:sum((v*b.get(tuple(-x for x in k),f.ZERO) for k,v in a.items()),f.ZERO)
    inner=lambda v,w:sum((mean(v[i],w[i]) for i in range(3)),f.ZERO)
    va=lambda *vs:[f.add(*(v[i] for v in vs)) for i in range(3)]
    vs=lambda c,v:[f.scale(c,q) for q in v]
    vmatrix=lambda M,v:f.matvec(M,v)
    B=f.jac(u);f.equal(f.trace(B),{},'actual full datum remains solenoidal')
    p=f.green(f.trace(f.matmul(B,B)));P=f.hess(p)
    N=[f.scale(-1,f.add(f.adv(u,u[i]),f.grad(p)[i])) for i in range(3)]
    ut=[f.add(f.scale(nu,f.lap(u[i])),N[i]) for i in range(3)]
    Bt=f.jac(ut);f.equal(f.trace(Bt),{},'complete actual NS tangent is solenoidal')
    w=f.curl(u);wt=f.curl(ut)
    stretch=vmatrix(B,w)
    st=va(vmatrix(Bt,w),vmatrix(B,wt))
    Cs=[[[f.diff(v,k) for v in row] for row in B] for k in range(3)]
    As=[[f.diff(v,k) for v in w] for k in range(3)]
    mixed=va(*(vmatrix(Cs[k],As[k]) for k in range(3)))
    Pw=vmatrix(P,w)
    Z=inner(w,w);Pal=sum((inner(v,v) for v in As),f.ZERO)
    Sr=inner(w,stretch);W2=inner(stretch,stretch)
    Zt=2*inner(w,wt)
    require(Zt+2*nu*Pal==2*Sr,'complete physical enstrophy evolution')
    require(Z==sum((mean(v,v) for row in B for v in row),f.ZERO),
            'global solenoidal Hodge retains full parent gradient energy')
    M0=inner(w,mixed);M1=inner(stretch,mixed)
    require(M0==f.ZERO,'the old whole-field Miller cancellation is retained')
    Js=rate=Ds=pressure=f.ZERO
    individual=[]
    for j in [1,2,3]:
        tau=f.QQ_I(j)*H
        psi=va(w,vs(tau,stretch))
        psit=va(wt,vs(-1,stretch),vs(tau,st))
        Lpsi=[f.add(psit[i],f.adv(u,psi[i]),f.scale(-nu,f.lap(psi[i]))) for i in range(3)]
        wanted=va(vs(-tau,Pw),vs(-2*nu*tau,mixed))
        for i in range(3):
            f.equal(Lpsi[i],wanted[i],('every complete actual NS forecast coefficient',kind,j,i))
        Jj=inner(psi,psi);ratej=2*inner(psi,psit)
        Dj=sum((inner([f.diff(v,k) for v in psi],[f.diff(v,k) for v in psi]) for k in range(3)),f.ZERO)
        Pj=-2*tau*inner(psi,Pw)
        individual.append((Jj,ratej,Dj,Pj))
        Js+=Jj/3;rate+=ratej/3;Ds+=Dj/3;pressure+=Pj/3
    T1=2*H;T2=f.QQ_I(14)*H*H/3;a=T1/H
    V=Js+a*Z;D=Ds+a*Pal
    Vt=rate+a*Zt-Z/H
    parent=(a+2)*Z/H+T2*W2/H
    require(Vt+2*nu*D==V/H-parent+pressure-4*nu*T2*M1,
            'complete parent-inventory balance, without dropping pressure or viscosity')
    lower=Z+f.QQ_I(2)*H*H*W2/3
    require((V-lower).y==0 and (V-lower).x>=0,'full current parent and actual stretching remain observable')
    grad_stretch=[[f.diff(v,k) for v in stretch] for k in range(3)]
    gradW2=sum((inner(v,v) for v in grad_stretch),f.ZERO)
    lowD=Pal+f.QQ_I(2)*H*H*gradW2/3
    require((D-lowD).y==0 and (D-lowD).x>=0,'complete diffusion controls both physical gradients')
    mbar=sum((abs(c.x)+abs(c.y) for row in P for field in row for c in field.values()),f.QQ_I.zero.x)
    ap=2*H*f.QQ_I(mbar)
    slack=ap*V-pressure
    require(slack.y==0 and slack.x>=0,'original full heat pressure has its homogeneous relative price')
    Jc,ratec,Dc,Pc=individual[1]
    Vc=Jc+a*Z;Vct=ratec+a*Zt-Z/H;Dcenter=Dc+a*Pal
    ccenter=(a+2)*Z/H+T1*T1*W2/H
    require(Vct+2*nu*Dcenter==Vc/H-ccenter+Pc-4*nu*T1*T1*M1,
            'one central physical forecast has the full actual NS balance')
    stock_margin=Vc-Z/2-H*H*W2/3
    diffusion_margin=Dcenter-Pal/2-H*H*gradW2/3
    require(stock_margin.y==0 and stock_margin.x>=0 and diffusion_margin.y==0 and diffusion_margin.x>=0,
            'single-forecast stock and diffusion are jointly coercive')
    center_slack=ap*Vc-Pc
    require(center_slack.y==0 and center_slack.x>=0,'homogeneous pressure price for the main single forecast')
    return dict(case=kind,nu=str(nu),H=str(H),velocity_modes=[len(v) for v in u],
                full_NS_tangent_modes=[len(v) for v in ut],probes=3,
                Z=str(Z),actual_stretch_norm_squared=str(W2),forecast_stock=str(Js),
                inventory=str(V),inventory_rate=str(Vt),complete_diffusion=str(D),
                parent_credit=str(parent),full_pressure_work=str(pressure),M0=str(M0),M1=str(M1),
                original_pressure_sup_upper=str(mbar),original_pressure_coefficient_upper=str(ap),
                original_pressure_slack=str(slack),parent_coercivity_margin=str(V-lower),
                diffusion_coercivity_margin=str(D-lowD),
                center=dict(inventory=str(Vc),inventory_rate=str(Vct),complete_diffusion=str(Dcenter),
                    pressure_work=str(Pc),parent_credit=str(ccenter),pressure_slack=str(center_slack),
                    stock_coercivity_margin=str(stock_margin),diffusion_coercivity_margin=str(diffusion_margin)),
                scope='complete actual NS source; no viscous-absorption or full-payment assumption')


def actual_fast_history():
    f=kernel()
    S=[sine(f,tuple(1 if i==axis else 0 for i in range(3))) for axis in range(3)]
    u=[f.add(S[1],S[2]),f.add(S[0],f.scale(-1,S[2])),f.scale(-1,f.add(S[0],S[1]))]
    mean=lambda a,b:sum((v*b.get(tuple(-x for x in k),f.ZERO) for k,v in a.items()),f.ZERO)
    inner=lambda v,w:sum((mean(v[i],w[i]) for i in range(3)),f.ZERO)
    dot=lambda M,N:sum((mean(M[i][j],N[i][j]) for i in range(3) for j in range(3)),f.ZERO)
    ma=lambda *Ms:[[f.add(*(M[i][j] for M in Ms)) for j in range(3)] for i in range(3)]
    ms=lambda c,M:[[f.scale(c,v) for v in row] for row in M]
    I=[[{f.ORIGIN:f.QQ_I(1)} if i==j else {} for j in range(3)] for i in range(3)]
    mf=lambda c,M:[[f.mul(c,v) for v in row] for row in M]
    B=f.jac(u);BB=f.matmul(B,B);q=f.trace(BB)
    adjB=ma(BB,ms(-f.QQ_I(1)/2,mf(q,I)))
    f.equal(f.trace(f.matmul(B,adjB)),{},'the full embedded rank-null velocity has zero determinant')
    p=f.green(q);P=f.hess(p)
    N=[f.scale(-1,f.add(f.adv(u,u[i]),f.grad(p)[i])) for i in range(3)]
    target=[sine(f,(0,1,1)),f.scale(-1,sine(f,(1,0,1))),sine(f,(1,1,0))]
    for i in range(3):
        f.equal(N[i],target[i],('full actual nonlinear/Leray parent',i))
    BN=f.jac(N)
    detN=f.trace(f.matmul(adjB,BN))
    rP=f.trace(f.matmul(adjB,P))
    f.equal(detN,f.scale(-1,rP),'actual pressure generates the first determinant parent')
    w=f.curl(u);stretch=f.matvec(B,w)
    P0=inner(w,f.matvec(P,w));P1=inner(stretch,f.matvec(P,w))
    require(P0==P1==f.ZERO,'physical vorticity pressure work vanishes initially for the test family')
    values=dict(Z=dot(B,B),Q=dot(BB,BB),qnorm=mean(q,q),Snorm=inner(stretch,stretch),
                detNnorm=mean(detN,detN),qdetN=mean(q,detN))
    for key,want in [('Z',3),('Q',3),('qnorm',3),('Snorm',f.QQ_I(3)/2),
                     ('detNnorm',f.QQ_I(21)/16),('qdetN',f.QQ_I(3)/2)]:
        if isinstance(want,int):
            want=f.QQ_I(want)
        require(values[key]==want,('exact actual-history coefficient',key))
    require(inner(u,N)==f.ZERO,'nonlinear kinetic energy exchange is zero')
    # The next generated parent is retained in the PDE remainder, not closed away.
    p1=f.scale(2,f.green(f.trace(f.matmul(B,BN))))
    nextN=[f.scale(-1,f.add(f.adv(u,N[i]),f.adv(N,u[i]),f.grad(p1)[i])) for i in range(3)]
    outside=[len(set(nextN[i])-set(u[i])-set(N[i])) for i in range(3)]
    require(any(n>0 for n in outside),'the true mode-generation tree is not replaced by a closed pair')
    theta=s.symbols('theta',real=True)
    rational=lambda v:s.Rational(str(v))
    F=s.Rational(14,3)*rational(values['Q'])-24*theta*rational(values['qdetN'])+98*theta**2*rational(values['detNnorm'])
    zero(F-(14-36*theta+s.Rational(1029,8)*theta**2),'actual cofactor fast-history profile')
    physical=s.Rational(14,3)*rational(values['Snorm'])
    zero(physical-7,'original vorticity forecast and parent-inventory profile have no leading false pulse')
    center_physical=4*rational(values['Snorm'])
    zero(center_physical-6,'the main single-forecast inventory has a constant physical leading profile')
    inventory_correction=F-physical
    vertex=s.Rational(48,343)
    zero(s.diff(F,theta).subs(theta,vertex),'exact fast-history minimum')
    zero(F.subs(theta,vertex)-s.Rational(3938,343),'positive minimum cofactor stock')
    zero(inventory_correction.subs(theta,vertex)-s.Rational(1537,343),
         'all excess leading pulse lies in the added invariant inventory')
    cofactor_heat0=cofactor_heat1=f.ZERO
    for j in [1,2,3]:
        G0=ms(-j,BB);G1=ms(j*j,mf(detN,I));Rlead=ms(-j*j,mf(rP,I))
        cofactor_heat0+=2*dot(G0,Rlead)/3
        cofactor_heat1+=2*dot(G1,Rlead)/3
    zero(rational(cofactor_heat0)+theta*rational(cofactor_heat1)-s.diff(F,theta),
         'original heat pressure pays the full leading cofactor pulse on the SAME generated state')
    return dict(initial_velocity='U=(sin y+sin z,sin x-sin z,-sin x-sin y)',
                actual_nonlinear_parent='N=(sin(y+z),-sin(x+z),sin(x+y))',
                later_parent_modes=[len(v) for v in nextN],later_parent_modes_outside_pair=outside,
                determinant_parent_modes=len(detN),coefficients={k:str(v) for k,v in values.items()},
                actual_NS_expansion='u_A(theta/A^2)=A U+theta N+O(1/A), uniformly C1 for fixed bounded theta',
                cofactor_normalized_profile=str(s.expand(F)),vorticity_inventory_normalized_profile=str(physical),
                single_center_inventory_normalized_profile=str(center_physical),
                normalized_gradient_energy_limit='3',minimum_theta='48/343',minimum_stock='3938/343',
                cofactor_pressure_normalized_rate=str(s.diff(F,theta)),
                original_heat_pressure_rate=str(rational(cofactor_heat0)+theta*rational(cofactor_heat1)),
                generated_pressure_and_viscosity='lower order on this fixed fast window; no all-time payment claim',
                PDE_scope='uniform local Sobolev remainder is analytic; finite checks do not construct the full trajectory',
                unpaid_scale='comparable interacting parents at t~1/A and subsequent renewal; not covered by the fast expansion')



def main():
    algebra=universal_completion()
    cases=[physical_case(k) for k in ['existing-pressure','existing-RS','old-contraction-counter',
                                    'rank-null-sine','rank-null-rescaled']]
    for key,power in [('Z',4),('inventory',4),('forecast_stock',4),('inventory_rate',6),
                      ('complete_diffusion',6),('parent_credit',6),('full_pressure_work',6),
                      ('original_pressure_coefficient_upper',2),('original_pressure_slack',6),
                      ('actual_stretch_norm_squared',8)]:
        zero(s.Rational(cases[4][key])-2**power*s.Rational(cases[3][key]),
             ('exact full NS rescaling of the new physical stock',key))
    for key,power in [('inventory',4),('inventory_rate',6),('complete_diffusion',6),
                      ('pressure_work',6),('parent_credit',6),('pressure_slack',6)]:
        zero(s.Rational(cases[4]['center'][key])-2**power*s.Rational(cases[3]['center'][key]),
             ('exact full NS rescaling of the main single forecast',key))
    print(json.dumps(dict(universal=algebra,actual_cases=cases,fast_history=actual_fast_history(),
        status='physical parent inventory and original heat-pressure price established analytically; complete generated-pressure/mixed-viscous payment OPEN'),
        indent=2,sort_keys=True))


if __name__ == "__main__":
    main()
