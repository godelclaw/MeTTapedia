#!/usr/bin/env python3
"""Actual unforced NS activation of a complete frozen-transport stock.

The analytic parameter-integral argument proves that some A in
(1024,65536) gives BOTH Mprime>0 and Gprime>A^2>0 for the actual datum
 u0=(A sin y,0,1024[cos(4x+4y)-cos(4x+5y)]), viscosity1.
G=M+(1/2)integral C_u(exp(-s A_u)u)=M/2+nu integral L_f is the
ENTIRE auxiliary forecast stock, not a finite-model or initial-age value.
A is proved to exist in the stated interval; no numerical value is located.
On the normalized period-2pi torus, Lambda=(-Delta)^0.5,
 M=||Lambda^0.5 u||2^2, L=||Lambda^1.5 u||2^2,
 A_u=nu(-Delta)+Pi(u.grad), C_u(f)=-2<Lambda f,Pi(u.grad f)>.
Pi is the full solenoidal projection.

The full invariant NS equations are retained, with exactly zero pressure
and no forcing. This is a classical two-space-variable, three-component
family. Receiver frequencies are not truncated. Its autonomous parent
also yields an explicit original-data payment for the complete G history,
at every finite amplitude. Thus stock activation does NOT refute payment,
the proposed geometric mechanism, or regularity. Reciprocal-parent control remains OPEN.

More generally EVERY fixed weight 0<=kappa<1 in
 R_kappa=M+kappa integral C=(1-kappa)M+2kappa nu integral L_f
admits an activation in such a family at sufficiently high finite frequency
and amplitude. Reweighting this uniformly coercive interpolation cannot
make it universally monotone. No endpoint kappa=1 coercivity theorem is
inferred. The physical conclusions are analytic, NOT Lean-certified.

Analytic proof of the complete-stock activation: with E(psi)=1 write
 g_A=M(psi)/2+nu integral L(T_A(s)psi),
 T_A=exp[s(nu Delta-A sin y partial_x)]. Then
 M(psi)/2<=g_A<=M(psi)+A/(2nu).
Composition gives D_psi g_A[nu Delta psi-A sin y psi_x]
 =-2nu L(psi)+C_A(psi)/2. Actual parent decay a_t=-nu a adds
 -nu A partial_A g_A; hence Gprime=-nu A^2+B^2 Q_nu(A),
 Q_nu=A c/2-2nu l-nu A partial_A g_A, c=C_1(psi),l=L(psi).
At nu1, integrate Q_1(A)/A over [1024,65536]. The caps on g and the
exact c>7/5,m<7,l<222 give integral>97229/10>64512/8.
Thus some A has Q_1(A)>A/8. Since 1024^2/8=2*65536,
Gprime>A^2>0. The exact full critical rate is positive on that interval.
For every fixed kappa<1 choose receiver frequency K>4/(1-kappa):
 c_K>K/4, so (1-kappa)c_K-kappa>0. The same parameter integral grows
linearly with its upper amplitude, defeating logarithmic terms. A finite
receiver amplitude then makes both full physical rates positive.

The all-prefix payment is separate: for nu>0 and smooth mean-zero periodic
U0(y),W0(x,y), let u=(U(y,t),0,W(x,y,t)). Then
 S0=nu^(-1)sum|U0hat(n)|/|n| bounds integral ||U_y||inf.
Energy, Zprime+2nu D2<=||U_y||inf Z and the scalar maximum principle give
 Zcap=Z0 exp(S0), Ucap=sqrt(||U0||inf^2+||W0||inf^2),
 Gcap=sqrt(E0 Zcap)+Ucap E0/(2nu),
 Qcap=(1/2)sqrt(E0[Z0+S0 Zcap])>=nu integral L.
Thus integral bill<=Gcap+Qcap+nu integral L for EVERY actual prefix,
where bill=Gprime+2nu L. Original resources are not reset at activation.
These classical shear bounds do not pay reciprocal-parent regeneration.

The exact checks below cover full Fourier identities, rational radical
bounds, the calculus identities and the contradiction margin. They do not
kernel-certify infinite semigroups, the integral MVT, or PDE wellposedness.
Classical 2D3C background: Biferale--Buzzicotti--Linkmann,
Phys.Fluids29,111101(2017), sectionII, https://arxiv.org/abs/1706.02371 .
"""
import json
from math import isqrt

import sympy as s
import frozen_transport_reserve as fr
from cyclic_pressure_history import velocity_time_jets
from signed_forecast_gramian import enclosure,profile_pair,pair


def require(ok,label):
    if not ok:raise ArithmeticError(label)


def zero(value,label):
    require(s.simplify(s.expand(value))==0,(label,value))


def fields(K=4):
    p=fr.h.waves([((0,1,0),(1,0,0),False)])
    v=fr.h.waves([((K,K,0),(0,0,1),True),((K,K+1,0),(0,0,-1),True)])
    return p,v


def scalar_matrix_identities():
    x,y,z,t,nu=s.symbols('x y z t nu',real=True)
    U=s.Function('U')(t,y);W=s.Function('W')(t,x,y)
    q=s.Matrix([U,0,W]);coords=[x,y,z]
    adv=s.Matrix([sum(q[j]*s.diff(q[i],coords[j]) for j in range(3)) for i in range(3)])
    residual=q.diff(t)+adv-nu*s.Matrix([sum(s.diff(q[i],a,2) for a in coords) for i in range(3)])
    require(residual==s.Matrix([s.diff(U,t)-nu*s.diff(U,y,2),0,
        s.diff(W,t)+U*s.diff(W,x)-nu*(s.diff(W,x,2)+s.diff(W,y,2))]),
        'the literal unforced vector NS equation reduces to the coupled scalar equations')
    require(sum(s.diff(q[i],coords[i]) for i in range(3))==0,'physical incompressibility')
    require(sum(s.diff(adv[i],coords[i]) for i in range(3))==0,'canonical pressure source identically zero')
    # Integrate this exact pointwise decomposition over the periodic domain:
    # the two transport derivatives integrate to zero; -2 U_y W_x W_y remains.
    wx,wy=s.diff(W,x),s.diff(W,y)
    differentiated=-2*(wx*s.diff(U*wx,x)+wy*s.diff(U*wx,y))
    flux=-U*s.diff(wx**2+wy**2,x)
    zero(differentiated-flux+2*s.diff(U,y)*wx*wy,'complete signed enstrophy transfer')
    return dict(unforced_equation_identified=True,canonical_pressure='0',
                generated_receiver_modes_truncated=False,parent_receives_receiver_feedback=False)


def full_fourier_fixture():
    p,v=fields();N,P=fr.c.nonlinear(fr.add(p,v))
    for a,b in [(p,p),(v,v),(v,p)]:
        fr.equal(fr.transport(a,b)[0],[{},{},{}],'all other actual advective positions vanish geometrically')
    require(not P and len(fr.modes(N))==8,'full eight-mode nonlinear output and zero canonical pressure')
    adv=fr.transport(p,v)[0]
    fr.equal(fr.scale(-1,adv),N,'full advective source, no averaged nonlinearity')
    require(all(k[2]==0 for k in fr.modes(N)) and not N[0] and not N[1],
            'the actual parent receives no artificial external feedback')
    E=pair(v,v);Z=pair(v,v,2)
    m=fr.hr.sobolev_pair(v,v);l=fr.hr.sobolev_pair(v,v,3);c=fr.C(p,v)
    require(E==1 and Z==s.Rational(73,2),'exact receiver kinetic and gradient energies')
    zero(m-(2*s.sqrt(2)+s.sqrt(41)/2),'full critical norm')
    zero(l-(64*s.sqrt(2)+41*s.sqrt(41)/2),'complete critical dissipation')
    zero(c-(2*s.sqrt(41)-8*s.sqrt(2)),'positive full critical production, both shared phases retained')
    mlo,mhi=enclosure(profile_pair([v],[v],s.ones(1)))
    llo,lhi=enclosure(profile_pair([v],[v],s.ones(1),3))
    clo,chi=enclosure({41:s.Integer(2),2:s.Integer(-8)})
    require(clo>s.Rational(7,5) and mhi<7 and lhi<222,
            'outward integer-square radical bounds for the analytic contradiction')
    A=s.Integer(1024);B=s.Integer(1024);u=fr.add(fr.scale(A,p),fr.scale(B,v))
    NN,PP=fr.c.nonlinear(u)
    fr.equal(NN,fr.scale(A*B,N),'full source amplitude, without a closed receiver projection')
    require(not PP,'full physical pressure remains zero at the large-amplitude state')
    zero(pair(u,u)-(A**2/2+B**2),'full finite original kinetic energy')
    zero(fr.hr.sobolev_pair(u,u)-(A**2/2+B**2*m),'componentwise orthogonal critical observation')
    tangent=fr.add(fr.lap(u),NN)
    zero(2*pair(u,tangent)+2*pair(u,u,2),'actual kinetic energy strictly falls while stock may activate')
    zero(2*fr.hr.sobolev_pair(u,tangent)-(-A**2+B**2*(A*c-2*l)),
         'actual full NS critical derivative, including parent decay')
    jets,pressures=velocity_time_jets(u,s.Integer(1),3)
    for j,jet in enumerate(jets):
        require(not jet[1] and all(k[2]==0 for k in fr.modes(jet)),
                'actual changing geometry stays in the stated invariant family')
        fr.f.equal(jet[0],fr.f.scale((-1)**j,u[0]),'actual heat parent, not a reset parent')
    require(all(not pp for pp in pressures),'all retained actual pressure jets checked')
    require(any(fr.modes(jets[-1])-fr.modes(u)),'new receiver frequencies are actually generated')
    dilate=lambda field,amplitude:[{tuple(2*x for x in k):amplitude*value for k,value in row.items()}
                                     for row in field]
    doubled=dilate(u,2);source2,pressure2=fr.c.nonlinear(doubled)
    fr.equal(source2,dilate(NN,8),'full actual nonlinear source under u=2v(2x,4t)')
    require(not pressure2,'the doubled full pressure source is still zero')
    zero(fr.hr.sobolev_pair(doubled,doubled)-8*fr.hr.sobolev_pair(u,u),
         'critical observation has the actual normalized-torus scaling')
    zero(fr.C(doubled,doubled)-32*fr.C(u,u),
         'the signed full physical production survives the same full problem')
    return dict(receiver_E='1',receiver_Z='73/2',receiver_M=str(m),receiver_L=str(l),
                receiver_C=str(c),full_source_modes=8,pressure_modes=0,
                actual_jet_mode_counts=[len(fr.modes(j)) for j in jets],
                finite_mode_NS_evolution_used=False,full_physical_doubling_checked=True)


def activation_margin():
    a=s.Integer(1024);b=s.Integer(65536);B=s.Integer(1024)
    # log(b/a)=6log2<6 follows from log2<1, not a floating quadrature.
    require(b/a==64 and s.expand_log(s.log(b/a),force=True)==6*s.log(2),
            'the exact parameter interval logarithm')
    lower=s.Rational(7,10)*(b-a)-2*222*6-s.Rational(7,2)-b/2
    threshold=(b-a)/8
    require(lower==s.Rational(97229,10) and threshold==8064 and lower>threshold,
            'strict integral contradiction for the ENTIRE forecast functional')
    require(B**2/8==2*b,'receiver weight turns parameter activation into Gprime>A^2')
    require(2*444<a and B**2/2>b,'the SAME actual full field has positive critical growth')
    A,c,l,ga,gb=s.symbols('A c l ga gb',positive=True)
    g=s.Function('g')(A)
    Q=A*c/2-2*l-A*s.diff(g,A)
    zero(Q/A-s.diff(c*A/2-2*l*s.log(A)-g,A),'whole-parameter FTC identity')
    stock_law=-A**2+B**2*Q
    zero(stock_law-(-A**2+B**2*(-2*l+A*c/2-A*s.diff(g,A))),
         'physical parent variation is NOT discarded')
    return dict(amplitude_interval=[str(a),str(b)],receiver_amplitude=str(B),
                parameter_integral_strict_lower=str(lower),required_mean_threshold=str(threshold),
                margin=str(lower-threshold),exists_A_with_Q_over_A_greater_than='1/8',
                full_physical_Gprime_strict_lower='A^2>0',full_physical_Mprime_positive=True,
                full_physical_Eprime_strictly_negative=True,
                entire_infinite_forecast_used=True,amplitude_numerically_located=False,
                positive_actual_time_interval='analytic local existence and continuity',
                all_positive_viscosities='u_nu(t)=nu u_1(nu t); stock nu^2, physical derivative nu^3')


def fixed_weight_family():
    K=s.symbols('K',positive=True)
    zero((2*K+1)**2-(2*K**2+2*K+1)-2*K*(K+1),
         'positive square gap giving sqrt(2K^2+2K+1)<2K+1')
    zero((K*s.sqrt(2)+1)**2-(2*K**2+2*K+1)-2*K*(s.sqrt(2)-1),
         'strict triangle gap giving c_K<K/2')
    zero(K*(2*K+1)/(2*(4*K+1))-K/4-K/(4*(4*K+1)),
         'c_K>K/4 with a strictly positive rational margin')
    cases=[]
    for kappa in [s.Integer(0),s.Rational(1,4),s.Rational(1,2),s.Rational(3,4),s.Rational(7,8),s.Rational(15,16)]:
        k=int(s.floor(4/(1-kappa)))+1
        alpha=(1-kappa)*s.Rational(k,4)-kappa
        require(alpha>0,'finite frequency defeats each fixed coercive weight')
        p,v=fields(k)
        expected=k*(s.sqrt(2*k*k+2*k+1)-k*s.sqrt(2))/2
        zero(fr.C(p,v)-expected,'full Fourier critical coefficient in the unbounded frequency family')
        # Explicit finite amplitudes for the generic argument, without choosing
        # an unknown future norm or trusting a large-amplitude asymptotic.
        mbar=2*k+s.Rational(1,2);lbar=s.Rational((2*k)**3+(2*k+1)**3,2)
        cbar=s.Rational(k,2);cmin=s.Rational(k,4)
        a=s.ceiling(16*lbar/k)+1
        Cbar=(1-kappa)*cbar*a+kappa*mbar
        T=s.ceiling(2+16*lbar/(alpha*a)+8*Cbar/(alpha*a))+1
        b=a*T*T
        require(a>4*lbar/cmin and T>16*lbar/(alpha*a) and T*T>8*Cbar/(alpha*a),
                'finite prescribed amplitude choices control every remainder')
        lower=alpha*b-(1-kappa)*cbar*a-4*lbar*T-kappa*mbar
        require(lower>(alpha/2)*(b-a),'generic exact parameter integral exceeds the activation threshold')
        squared=2*b*max(2/alpha,1/cmin)
        B=isqrt(int(squared.p)//int(squared.q))+1
        require(B*B>squared,'finite receiver makes both full physical derivatives positive')
        cases.append(dict(kappa=str(kappa),frequency=k,strict_gap_lower=str(alpha),
                          amplitude_interval=[str(a),str(b)],receiver_amplitude=B,
                          actual_amplitude_located=False))
    kappa,c,l,nu,A=s.symbols('kappa c l nu A',real=True);g=s.Function('g')(A)
    Q=(1-kappa)*A*c-2*nu*l-nu*A*s.diff(g,A)
    zero(Q/A-s.diff((1-kappa)*c*A-2*nu*l*s.log(A)-nu*g,A),
         'general fixed-weight parameter-integral identity')
    return dict(uniformly_coercive_weights='0<=kappa<1',
                stock='R_kappa=(1-kappa)M+2kappa nu integral L_f',
                c_K_strict_lower='K/4',choice='integer K>4/(1-kappa)',
                no_universal_monotonicity_for_any_fixed_weight='analytic parameter-integral argument',
                fixtures=cases,endpoint_kappa_one_coercivity_claimed=False)


def original_history_payment():
    E,Z,nu,S,U=s.symbols('E0 Z0 nu S0 Ucap',positive=True)
    Zcap=Z*s.exp(S);Dcap=(Z+S*Zcap)/(2*nu)
    Qcap=s.sqrt(E*(Z+S*Zcap))/2
    zero(nu**2*(E/(2*nu))*Dcap-Qcap**2,'complete critical dissipation interpolation')
    Gcap=s.sqrt(E*Zcap)+U*E/(2*nu)
    gs,g0,q=s.symbols('Gs G0 nu_integral_L',nonnegative=True)
    bill=gs-g0+2*q
    zero((bill-q)-(gs-g0+q),'same signed ledger with resources already spent')
    return dict(parent_resource='S0=nu^(-1) sum_(n!=0)|U0hat(n)|/|n|',
                original_Z_cap=str(Zcap),original_G_cap=str(Gcap),
                original_nu_integral_L_cap=str(Qcap),original_allowance='K0=Gcap+Qcap',
                every_prefix_contract='integral bill<=K0+nu integral L',delta='1',
                history_paid='classical periodic shear-plus-receiver family, all finite amplitudes',
                arbitrary_reciprocal_parent_history_paid=False,new_regular_class_claimed=False)


def main():
    print(json.dumps(dict(equations=scalar_matrix_identities(),fourier=full_fourier_fixture(),
        activation=activation_margin(),fixed_weights=fixed_weight_family(),
        complete_history=original_history_payment(),
        scope=dict(PDE_and_semigroup_arguments='analytic with exact finite identities',
                   new_Lean_declarations=0,new_axioms=0,NS_blowup_constructed=False,
                   arbitrary_data_R3_T3_regularity='OPEN',new_finite_energy_R3_counterexample=False,
                   current_G_coercivity_refuted=False,current_G_payment_refuted=False,
                   universal_current_G_monotonicity_refuted=True)),indent=2,sort_keys=True))


if __name__=='__main__':main()
