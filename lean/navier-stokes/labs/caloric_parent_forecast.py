#!/usr/bin/env python3
"""A heat-evolved parent removes thermal renewal, retaining nonlinear birth.

For the SAME smooth solenoidal current u on R3 or the mean-zero torus,
 a_s=H_s u, H_s=exp(nu s Delta),
 partial_s f=nu Delta f-Pi(a_s.grad f), f0=u,
 Rc(u)=2nu integral_0^infinity ||Lambda^1.5 f||2^2 ds.
This is a globally defined LINEAR nonautonomous forecast, not the unknown
nonlinear future. Time ordering and its full Leray pressure are retained.
The earlier finite cap and coercivity apply at every amplitude:
 0<=Rc<=M+||u||inf E/nu, M<=2Rc+S_D^6 Rc^2/nu^2.
Heat contracts the coefficient's critical norm; its initial receiver is
the same u. The continuum estimates are analytic, not new Lean proofs.

Along ACTUAL unforced NS, h=nu Delta u+N(u), N(u)=-Pi(u.grad u), set
 n_s=H_s N(u), z=Df[h]-partial_s f.
Then z0=0 and z_s=nu Delta z-Pi(a_s.grad z)-Pi(n_s.grad f).
With C_a(b,c)=-2<Lambda b,Pi(a.grad c)>, the complete signed law is
 Rcprime+2nu L=integral Delta_c,
 Delta_c=C_n(f,f)+C_a(z,f)+C_a(f,z).
Thermal parent variation cancels EXACTLY. Both receiver variations,
every generated parent, pressure and shared phase remain. On R3 the
infinite-age derivation uses energy, critical interpolation and H^-1
sensitivity bounds, not a nonexistent spectral gap.

On the period2pi torus, in the actual triangular class (U(y),0,W(x,y)),
N is vertical and all forecasts are independent of z. Therefore B_(H_sN)f=0, z=0 and
 Rcprime+2nu L=0 at EVERY amplitude and through changing parent shape.
The previous thermal counterexample no longer creates renewal of Rc.
This is a benchmark in a known regular class, not arbitrary-data payment.

Nonlinear renewal survives on the period2pi torus. Let
 W=(sin z+sin(x+y+z), sin x-2sin(x+y+z), sin y+sin(x+y+z)).
Its full genuine3D source has18 modes and its pressure12. For epsilon
=1/65536, nu=1, the ACTUAL smooth local NS flow from epsilon W obeys
 epsilon^4/20 < integral Delta_c(s,0)ds < epsilon^4/10.
A convergent nonautonomous Duhamel estimate charges ALL ages and modes.
Its exact leading profile is computed below, not confused with the full
answer. Diffusion dominates this small-data example: Rcprime(0)<0.
Thus discarding nonlinear renewal is false; Rc monotonicity itself and
all finite original-data allowances are NOT refuted by this test.

For a solenoidal force F, retain z0=F, n_s=H_s(N+F) and direct work
2<Lambda u,F>. The same applies to a component's actual internal force.
Zero direct work never removes its forecast sensitivity. A Tao-averaged
equation has the extra initial defect N_avg(u)-N(u); no physical
identification with it is assumed. Heat covariance is reused from
heat_covariance_renewal: H_sN(u)-N(H_su)=-Pi div tau_s. Its positivity
alone does not determine the signed costate work.

At the earlier explicit genuine3D64W, the naive global augmentation
Rc+E(A+A^2) still increases: its right derivative exceeds2^35, using the
COMPLETE nonlinear-only signed response bound. The bare Rc rate there
remains UNDECIDED. Since Rc is nonnegative with the same O(lambda^3)
initial cap, the earlier fixed beta E A^p,p>1 no-go also transports.
No numerical full3D forecast truncation is needed for this bank test.

The OPEN estimate is one finite original K_D(u0,nu,H),delta>0 bounding
integral_t integral_s Delta_c <= K_D+(2-delta)nu integral_t L on EVERY
same-datum prefix. Proper coercivity then supplies the existing order-one
continuation route with its periodic weight conversion. This price and
arbitrary-data unforced R3/T3 regularity are NOT proved here.
Related classical heat/nonlinear separation with retained nonlinear
smallness: Chemin--Gallagher, https://arxiv.org/abs/math/0611044 . Their
result is not asserted to prove the unpaid estimate above.
"""
from math import comb
import json
import sympy as s
import frozen_transport_reserve as fr
import forecast_parent_return as returned
import viscous_forecast_coercivity as old
import heat_covariance_renewal as covariance


def require(ok,label):
    if not bool(ok):raise ArithmeticError(label)


def zero(expr,label):require(s.simplify(s.expand(expr))==0,(label,expr))


def heat(u,q):
    return [{k:z*q**sum(j*j for j in k) for k,z in row.items()} for row in u]


def heat_jets(u,nu,count):
    out=[u]
    for _ in range(count):out.append(fr.scale(nu,fr.lap(out[-1])))
    return out


def forecast_jets(u,nu,count):
    a=heat_jets(u,nu,count);f=[u];pressure=[]
    for j in range(count):
        terms=[];pp={}
        for i in range(j+1):
            b,p=fr.transport(a[i],f[j-i]);terms.append(fr.scale(-comb(j,i),b))
            pp=fr.f.add(pp,fr.f.scale(comb(j,i),p))
        f.append(fr.add(fr.scale(nu,fr.lap(f[j])),*terms));pressure.append(pp)
    return a,f,pressure


def sensitivity(a,f,h,nu,count):
    b=heat_jets(h,nu,count);g=[h]
    for j in range(count):
        terms=[]
        for i in range(j+1):
            terms.append(fr.scale(-comb(j,i),fr.transport(b[i],f[j-i])[0]))
            terms.append(fr.scale(-comb(j,i),fr.transport(a[i],g[j-i])[0]))
        g.append(fr.add(fr.scale(nu,fr.lap(g[j])),*terms))
    return b,g


def source(a,b,c,j):
    return s.expand(sum(comb(j,i)*comb(j-i,k)*fr.C(a[i],b[k],c[j-i-k])
                        for i in range(j+1) for k in range(j-i+1)))


def physical_jets():
    u=fr.mb.seed();nu=s.Rational(1,7);N,P=fr.c.nonlinear(u)
    a,f,pressure=forecast_jets(u,nu,3);h=f[1]
    fr.equal(h,fr.add(fr.scale(nu,fr.lap(u)),N),'actual NS tangent matches forecast at age zero')
    actual,actual_pressure=fr.velocity_time_jets(u,nu,2)
    b,g=sensitivity(a,f,h,nu,2);z=[fr.add(g[j],fr.scale(-1,f[j+1])) for j in range(3)]
    n=heat_jets(N,nu,2)
    fr.equal(z[0],[{},{},{}],'zero initial unforced reconstruction defect')
    missing=fr.scale(-1,fr.transport(N,u)[0])
    fr.equal(fr.add(actual[2],fr.scale(-1,f[2])),missing,
             'the remaining actual second-jet difference is nonlinear, not thermal')
    require(any(missing),'the caloric forecast is not the full nonlinear future')
    for j in range(2):
        fr.equal(fr.add(b[j],fr.scale(-1,a[j+1])),n[j],
                 'all thermal parent derivatives cancel before estimating')
        rhs=fr.add(fr.scale(nu,fr.lap(z[j])),*(fr.scale(-comb(j,i),
                   fr.add(fr.transport(a[i],z[j-i])[0],fr.transport(n[i],f[j-i])[0]))
                   for i in range(j+1)))
        fr.equal(z[j+1],rhs,'complete heated nonlinear parent and both shared receivers')
        derivative=source(b,f,f,j)+source(a,g,f,j)+source(a,f,g,j)
        defect=source(n,f,f,j)+source(a,z,f,j)+source(a,f,z,j)
        zero(derivative-source(a,f,f,j+1)-defect,'exact signed physical-minus-age identity')
        Eage=sum(comb(j+1,i)*fr.hr.sobolev_pair(f[i],f[j+1-i],0) for i in range(j+2))
        Zage=sum(comb(j,i)*fr.hr.sobolev_pair(f[i],f[j-i],2) for i in range(j+1))
        zero(Eage+2*nu*Zage,'nonautonomous forecast retains full kinetic identity')
        Mage=sum(comb(j+1,i)*fr.hr.sobolev_pair(f[i],f[j+1-i]) for i in range(j+2))
        Lage=sum(comb(j,i)*fr.hr.sobolev_pair(f[i],f[j-i],3) for i in range(j+1))
        zero(Mage+2*nu*Lage-source(a,f,f,j),'full critical age equation with changing parent')
    frozen=fr.forecast_jets(u,nu,2)[0]
    require(any(fr.add(f[2],fr.scale(-1,frozen[2]))),
            'time-dependent advection cannot be replaced by the autonomous exponential')
    return dict(input_modes=len(fr.modes(u)),full_source_modes=len(fr.modes(N)),pressure_modes=len(P),
                forecast_modes=[len(fr.modes(v)) for v in f],
                forecast_pressure_modes=[len(pp) for pp in pressure],
                nonlinear_second_jet_difference_modes=len(fr.modes(missing)),
                thermal_parent_variation_cancelled=True,
                full_nonlinear_future_identified=False,time_ordering_retained=True,
                all_source_and_receiver_positions=True,finite_NS_evolution_used=False)


def force_boundary():
    u=fr.mb.seed();N,P=fr.c.nonlinear(u);nu=s.Rational(1,7)
    selected={(6,4,0),(-6,-4,0)}
    F=[{k:-z for k,z in row.items() if k in selected} for row in N]
    a,f,pressure=forecast_jets(u,nu,2);h=fr.add(f[1],F)
    b,g=sensitivity(a,f,h,nu,1);z=fr.add(g[0],fr.scale(-1,f[1]))
    fr.equal(z,F,'external or component force remains the initial age defect')
    fr.equal(fr.add(b[0],fr.scale(-1,a[1])),fr.add(N,F),'the full force also enters the heated coefficient')
    zero(2*fr.hr.sobolev_pair(u,F,0),'zero direct kinetic work does not suppress forcing')
    zero(2*fr.hr.sobolev_pair(u,F),'zero direct critical work does not suppress forcing')
    effect=fr.C(F,u)+fr.C(u,F,u)+fr.C(u,u,F)
    zero(effect-(20-8*s.sqrt(13)),'all three hidden-force positions are retained')
    return dict(force_modes=len(fr.modes(F)),direct_energy_work='0',direct_critical_work='0',
                initial_defect='F',heated_source='H_s(N+F)',
                curve_variation=str(effect),unforced_internal_realization_claimed=False)


def triangular_control():
    u=fr.h.waves([((0,1,0),(2,0,0),False),((0,2,0),(1,0,0),True),
                  ((1,0,0),(0,0,3),True),((1,1,0),(0,0,1),False)])
    nu=s.Rational(2,7);N,P=fr.c.nonlinear(u);a,f,pp=forecast_jets(u,nu,3)
    n=heat_jets(N,nu,2)
    require(not N[0] and not N[1] and not P,'actual triangular nonlinear source is vertical')
    for i in range(3):
        for j in range(4):fr.equal(fr.transport(n[i],f[j])[0],[{},{},{}],
                                 'heated nonlinear source cannot advect a z-independent receiver')
    actual,ap=fr.velocity_time_jets(u,nu,3)
    for j in range(4):fr.equal(actual[j],f[j],'identified triangular actual and caloric forecast jets')
    return dict(arbitrary_amplitude_analytic=True,all_forecast_ages_analytic=True,
                physical_invariant_class='U_t=nu Uyy; W_t+U Wx=nu Delta W',
                source='B_(H_sN)f=0',renewal='0',law='Rcprime+2nu L=0',
                new_Wiener_credit_needed=False,receiver_feedback_to_parent=False,
                arbitrary_reciprocal_parent_price=False)


def heat_profile_C(a,b,c):
    profile={}
    for q in fr.modes(b):
        qq=sum(x*x for x in q);bq=fr.coef(b,q)
        for k in fr.modes(c):
            p=tuple(q[i]-k[i] for i in range(3));av=fr.coef(a,p);cv=fr.coef(c,k)
            dot=sum((k[i]*av[i] for i in range(3)),fr.f.ZERO)
            if not dot:continue
            div=sum((q[i]*cv[i] for i in range(3)),fr.f.ZERO)/qq
            rhs=[fr.f.II*dot*(cv[i]-q[i]*div) for i in range(3)]
            pair=sum(s.Rational(x.x*y.x+x.y*y.y) for x,y in zip(bq,rhs))
            rate=qq+sum(x*x for x in k)+sum(x*x for x in p)
            profile[rate]=profile.get(rate,0)-2*s.sqrt(qq)*pair
    return {k:s.simplify(v) for k,v in profile.items() if s.simplify(v)!=0}


def cube():
    return fr.h.waves([((1,0,0),(0,1,0),False),((0,1,0),(0,0,1),False),
                       ((0,0,1),(1,0,0),False),((1,1,1),(1,-2,1),False)])


def complete_nonlinear_bill():
    w=cube();N,P=fr.c.nonlinear(w);profile=heat_profile_C(N,w,w)
    exact=sum(v/rate for rate,v in profile.items())
    zero(exact-(s.sqrt(3)-1)/10,'entire leading nonlinear renewal, with the heated complete source')
    require(fr.hr.sobolev_pair(w,w,0)==s.Rational(9,2),'full physical initial energy')
    zero(fr.C(w,w),'initial direct cubic critical work is zero')
    require(s.Matrix(list(fr.modes(w))).rank()==3 and len(P)==12 and len(fr.modes(N))==18,
            'complete genuine3D NS source and pressure')
    U=6;V=9;F0=s.Rational(3,2);eps=s.Rational(1,65536)
    Vhi=sum(old.g.sqrt_interval(sum(s.Rational(z.x*z.x+z.y*z.y) for z in fr.coef(N,k)),80)[1]
            for k in fr.modes(N))
    require(Vhi<V and 3+s.sqrt(6)<U,'finite full parent and source infinity bounds')
    r=eps*U;F=F0/(1-r);dF=F-F0;Z=V*F/(1-r)
    error=2*V*dF*(F+F0)+4*eps*U*Z*F
    require(r<1 and error<s.Rational(1,50),'convergent full nonautonomous Duhamel remainder')
    lo,hi=old.g.sqrt_interval(3,80)
    require((lo-1)/10-error>s.Rational(1,20)
            and (hi-1)/10+error<s.Rational(1,10),'strict full infinite-age nonlinear bill')
    L=fr.hr.sobolev_pair(w,w,3)
    require(-2*L*eps**2+eps**4/10<0,'viscosity pays the actual small-data burst')
    return dict(input_modes=8,full_source_modes=18,pressure_modes=12,viscosity='1',epsilon=str(eps),
                leading_profile={str(k):str(v) for k,v in sorted(profile.items())},
                leading_integral=str(s.simplify(exact)),full_Duhamel_error='<1/50',
                actual_entire_bill='epsilon^4/20 < integral Delta_c < epsilon^4/10',
                actual_Rcprime='<0',finite_original_K_proved=False,
                all_forecast_ages_charged=True,all_omitted_modes_charged=True,
                physical_NS_Galerkin_evolution_used=False,nonperturbative_all_data_payment=False)


def covariance_and_large_seed():
    w=cube();N,P=fr.c.nonlinear(w);q=s.Rational(1,2);a=heat(w,q)
    n=heat(N,q);na,pa=fr.c.nonlinear(a)
    tau=[[fr.f.add(heat([fr.f.mul(w[i],w[j])],q)[0],fr.f.scale(-1,fr.f.mul(a[i],a[j])))
          for j in range(3)] for i in range(3)]
    price=fr.scale(-1,covariance.solenoidal(covariance.tensor_divergence(tau)))
    fr.equal(fr.add(n,fr.scale(-1,na)),price,'retained complete heat covariance stress')
    require(any(price),'heating generated parents cannot be replaced by generating cooled parents')
    seed=fr.scale(64,returned.fields(2));nonlinear,pp=fr.c.nonlinear(seed)
    missing=fr.scale(-1,fr.transport(nonlinear,seed)[0])
    require(any(missing),'the mandatory amplitude64 test has nonlinear forecast feedback')
    profile=heat_profile_C(nonlinear,seed,seed)
    require(not profile,'single-shell leading quartic vanishes without removing the full source/costate')
    base=returned.fields(2);Nbase,Pbase=fr.c.nonlinear(base)
    A0=sum(s.sqrt(sum(s.Rational(v.x*v.x+v.y*v.y) for v in fr.coef(base,k))) for k in fr.modes(base))
    Phi=sum(s.sqrt(sum(s.Rational(v.x*v.x+v.y*v.y) for v in fr.coef(Nbase,k))) for k in fr.modes(Nbase))
    zero(A0-s.sqrt(2)-2*s.sqrt(5),'the same full Wiener amplitude as the earlier actual counterexample')
    zero(Phi-s.Rational(8,5)*s.sqrt(5)-s.Rational(12,11)*s.sqrt(11)-3*s.sqrt(3),
         'the same complete physical newborn amplitude')
    alpha,beta,gamma=s.symbols('alpha beta gamma',real=True)
    field=s.Matrix([0,1,-1])*alpha+s.Matrix([1,0,2])*beta+s.Matrix([2,-1,0])*gamma
    require(sum(abs(v) for v in s.Poly(field.dot(field),alpha,beta,gamma).coeffs())==22,
            'the full actual base velocity obeys infinity norm less than5')
    lam,aa,phi=s.symbols('lambda a phi',positive=True)
    E=6*lam**2;Ep=-72*lam**2;A=aa*lam;Ap=-6*aa*lam+phi*lam**2
    bank=Ep*(A+A*A)+E*(1+2*A)*Ap
    Rclower=-72*s.sqrt(6)*lam**2-6*phi*lam**4*(1+10*lam)
    bound=12*phi*(aa-5)*lam**5-144*aa**2*lam**4-108*aa*lam**3-72*s.sqrt(6)*lam**2
    zero(bank+Rclower-bound,'complete nonlinear-only Rc response plus the actual Wiener-bank derivative')
    rt={j:old.g.sqrt_interval(j,80) for j in [2,3,5,6,11]}
    alo=rt[2][0]+2*rt[5][0];ahi=rt[2][1]+2*rt[5][1]
    plo=s.Rational(8,5)*rt[5][0]+s.Rational(12,11)*rt[11][0]+3*rt[3][0]
    amplitude=64
    lower=12*plo*(alo-5)*amplitude**5-144*ahi**2*amplitude**4-108*ahi*amplitude**3-72*rt[6][1]*amplitude**2
    require(lower>2**35,'explicit full caloric-parent global Wiener-bank increase')
    require(amplitude*plo>12*ahi,'positive quadratic-bank derivative preserves fixed unit-torus scaling')
    return dict(heat_covariance_retained=True,covariance_work_sign_inferred=False,
                internally_generated_source='H_sN(u), not N(H_su)',
                amplitude64_source_modes=len(fr.modes(nonlinear)),amplitude64_pressure_modes=len(pp),
                amplitude64_nonlinear_second_jet_difference_modes=len(fr.modes(missing)),
                amplitude64_leading_quartic='0',amplitude64_full_Rc_rate='UNDECIDED',
                amplitude64_global_Wiener_bank='Rc+E(A+A^2)',
                amplitude64_global_bank_right_derivative='>2^35',
                fixed_superlinear_bank_no_go_transports_analytically=True,
                amplitude64_history_payment=False)



def caloric_coercivity_and_consumer():
    data=old.coercivity();data.update(reserve_symbol='R=Rc',
        coefficient_critical_bound='M(H_su)<=M(u)',
        global_linear_auxiliary_forecast=True,unknown_NS_future_used=False)
    consumer=old.consumer();consumer.update(reserve='Rc',
        missing_price='integral_t integral_s Delta_c<=K+(2-delta)nu integral L')
    return data,consumer


def scaling():
    u=fr.mb.seed();nu=s.Rational(1,7)
    dilate=lambda v,c:[{tuple(2*q for q in k):c*z for k,z in row.items()} for row in v]
    u2=dilate(u,2);a,f,pp=forecast_jets(u,nu,2);a2,f2,pp2=forecast_jets(u2,nu,2)
    for j in range(3):
        fr.equal(a2[j],dilate(a[j],2*4**j),'the complete heated parent doubles physically')
        fr.equal(f2[j],dilate(f[j],2*4**j),'time-ordered full forecast doubles physically')
    N,P=fr.c.nonlinear(u);N2,P2=fr.c.nonlinear(u2)
    fr.equal(N2,dilate(N,8),'full physical nonlinear source scaling')
    fr.f.equal(P2,{tuple(2*q for q in k):4*z for k,z in P.items()},'canonical pressure scaling')
    return dict(R3_NS_scaling='M_lambda=M,Rc_lambda=Rc',
                normalized_torus_doubling='M2=8M,Rc2=8Rc,bill2=32bill',
                full_unknown_NS_problem_retained=True)

def main():
    coercivity,consumer=caloric_coercivity_and_consumer()
    report=dict(coercivity=coercivity,consumer=consumer,scaling=scaling(),physical=physical_jets(),forced=force_boundary(),
                triangular=triangular_control(),nonlinear_bill=complete_nonlinear_bill(),
                covariance=covariance_and_large_seed(),
                scope=dict(new_forecast='caloric parent Rc, preserving the frozen R',
                           full_history_price='OPEN',arbitrary_data_R3_T3_regularity='OPEN',
                           new_Lean_declarations=0,new_axioms=0,physical_NS_numerical_runs=0,
                           R3_counterexample_claimed=False))
    print(json.dumps(report,indent=2,sort_keys=True),flush=True)


if __name__=='__main__':main()
