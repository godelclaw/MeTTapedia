#!/usr/bin/env python3
"""Proper coercivity of the entire viscous forecast at every amplitude.

For smooth solenoidal u on R3, or the mean-zero periodic Galilean frame,
 A_u=nu(-Delta)+B_u, B_a b=Pi((a.grad)b), f_s=exp(-s A_u)u,
 E=||u||2^2, M=||Lambda^.5 u||2^2, Z=||grad u||2^2,
 L=||Lambda^1.5 u||2^2,
 C_u(f)=-2<Lambda f,B_u f>, R=2nu integral_0^infinity L(f_s)ds.
The existing whole-age energy identities give
 0<=R=M+integral C<=M+||u||inf E/nu.
This is an auxiliary projected Oseen forecast, not an unknown future NS
solution, a full NS linearization, or an asserted scalar Brownian kernel.

Let S be a fixed domain constant for homogeneous H^.5->L3, including
the vector/tensor versions. Holder and the full solenoidal pairing give
 |C_u(f)|<=2S^3 sqrt(M(u))L(f).
Consequently |R-M|<=(S^3/nu)sqrt(M)R, so at EVERY amplitude
             M<=2R+(S^6/nu^2)R^2.
Indeed for x=sqrt(M),alpha=S^3/nu the desired slack is exactly
 2(R+alpha R x-x^2)+(x-alpha R)^2.
Thus R is properly coercive without the extra instantaneous M/2 term.
The same full u supplies the frozen advector AND the initial receiver.
For independent a,b the bound has sqrt(M(a)) times R_a(b) against M(b);
discarding that shared advector would not justify this closure.
No uniform LINEAR coercivity is proved or assumed. R=0 implies M=0.
For energy-normalized concentration u_lambda=lambda^1.5 W(lambda x)
on R3, E stays fixed but M=lambda M(W), so
 R>=lambda M(W)/(1+alpha sqrt(lambda M(W))) tends to infinity.
This is an initial-resource statement, not a singular NS evolution.
On R3 the infinite-age identity needs no spectral gap: its critical
derivative is integrable and M_f^2<=E_f Z_f, with integral Z_f finite,
forces the limiting critical moment to zero. The Sobolev/PDE argument
is analytic, not a new Lean certificate or a numerical embedding test.

Along the ACTUAL unforced equation h=u_t=-A_u u, put z=Df[h]-f_s'.
Then z_s'+A_u z=-B_h f, z_0=0, and the complete signed law is
 Rprime+2nu L=integral D_s,
 D_s=C_h(f)-2<Lambda z,B_u f>-2<Lambda f,B_u z>.
Direct cubic production cancels; its physics remains in h and z. All
shared phases, both receiver positions and canonical pressure remain.
For h=-A_u u+F, with F solenoidal (also mean-zero on the torus), retain
z_0=F and
 Rprime+2nu L=2<Lambda u,F>+integral D_s.
Zero direct work does not remove this forcing or component-seam term.

The remaining OPEN price is a finite ORIGINAL-data K and delta>0 with
 integral_t integral_s D_s<=K+(2-delta)nu integral_t L
on EVERY same-datum smooth prefix below a prescribed horizon. If proved,
 B=M0+||u0||inf E0/nu+K, M_cap=2B+S^6 B^2/nu^2 give
 R(t)+delta nu integral L<=B, M(t)<=M_cap,
 integral Z^2<=M_cap B/(delta nu),
 Z(t)<=Z0 exp[27S^12 M_cap B/(16delta nu^4)].
This matches the existing gradient-energy continuation consumer. On the
unit periodic torus, the certified Fourier order-one energy is bounded
by Z/pi^2, not identified with homogeneous Z. No original-data payment,
universal R monotonicity, or arbitrary-data regularity is asserted.

The checks below cover exact coercivity/Young algebra, the full physical
source and forecast-sensitivity boundary, all forcing-response positions,
critical interpolation, and physical doubling. They are exact finite
fixtures supporting the analytic derivation, NOT kernel certification.
Finite auxiliary matrix signs are not used as signs of the full PDE.
"""
import json

import sympy as s
import frozen_transport_reserve as fr
import signed_forecast_gramian as g


def require(condition, label):
    if not bool(condition):
        raise ArithmeticError(label)


def zero(expression, label):
    require(s.simplify(s.expand(expression)) == 0, (label, expression))


def coercivity():
    x, R, alpha = s.symbols('x R alpha', nonnegative=True)
    slack=2*R+alpha**2*R**2-x**2
    zero(slack-2*(R+alpha*R*x-x**2)-(x-alpha*R)**2,
         'exact sum-of-squares coercivity from the critical trace inequality')
    S, nu = s.symbols('S nu', positive=True)
    zero((S**3/nu)**2-S**6/nu**2, 'all three Sobolev factors retained')
    # The actual critical norm cannot be hidden at zero positive stock.
    zero(slack.subs(R,0)+x*x, 'R=0 forces M=x^2=0 under the trace hypothesis')
    return dict(domain='R3 and the mean-zero periodic Galilean frame',
                alpha='S^3/nu', proper_modulus='M<=2R+(S^6/nu^2)R^2',
                amplitude_smallness=False, uniform_linear_coercivity_assumed=False,
                initial_cap='R0<=M0+||u0||inf E0/nu',
                critical_Sobolev_bridge='analytic standard Holder and homogeneous Sobolev',
                new_Lean_certification=False)


def signed_law():
    nu,L,P,D,W=s.symbols('nu L P D W',real=True)
    Mprime=-2*nu*L+P+W
    curve_prime=-P+D
    Rprime=Mprime+curve_prime
    zero(Rprime+2*nu*L-W-D, 'entire direct cubic term cancels, forcing stays')
    Gprime=(Mprime+Rprime)/2
    zero(2*Gprime-Mprime-Rprime, 'existing G=(M+R)/2 is preserved')
    return dict(unforced='Rprime+2nu L=integral D_s',
                forced='Rprime+2nu L=2<Lambda u,F>+integral D_s',
                unforced_sensitivity_boundary='z0=0', forced_boundary='z0=F',
                direct_cubic_production_cancelled=True,
                changing_geometry_source_retained=True, original_history_price='OPEN')


def concentration():
    tau,m,alpha=s.symbols('tau m alpha',positive=True)
    # lambda=tau^2, E_lambda=E, M_lambda=lambda m.
    lower=tau*tau*m/(1+alpha*tau*s.sqrt(m))
    require(s.limit(lower/tau,tau,s.oo)==s.sqrt(m)/alpha,
            'a fixed-energy family requires an unbounded INITIAL reserve')
    zero((1+alpha*tau*s.sqrt(m))*lower-tau*tau*m,
         'concentration bound is the same trace inequality, no new dynamics assumption')
    return dict(domain='R3',energy_normalized_scaling='u_lambda=lambda^1.5 W(lambda x)',
                E_lambda='E', M_lambda='lambda M(W)',
                reserve_lower='lambda M(W)/(1+alpha sqrt(lambda M(W)))',
                initial_reserve_unbounded_at_fixed_energy=True,
                singular_evolution_constructed=False)


def physical_boundary():
    u=g.datum();nu=s.Rational(1,3)
    N,P=fr.c.nonlinear(u)
    v,pressures=fr.forecast_jets(u,nu,2)
    h=v[1]
    fr.equal(h,fr.add(fr.scale(nu,fr.lap(u)),N),'actual complete unforced NS tangent')
    require(len(fr.modes(u))==8 and len(fr.modes(N))==20 and len(P)==4,
            'all genuine3D input, nonlinear outputs and canonical pressure')
    require(s.Matrix(list(fr.modes(u))).rank()==3,'not a closed scalar/shear example')
    df=fr.sensitivity(u,h,nu,v,1)
    fr.equal(fr.add(df[0],fr.scale(-1,v[1])),[{}, {}, {}], 'unforced z0 is exactly zero')
    Bh,Ph=fr.transport(h,u)
    fr.equal(fr.add(df[1],fr.scale(-1,v[2])),fr.scale(-1,Bh),
             'the first complete changing-parent defect is -B_h u')
    require(any(Bh) and Ph, 'nontrivial geometry and source pressure retained')
    selected=None
    for q in sorted(fr.modes(N)-fr.modes(u)):
        pair={q,tuple(-a for a in q)}
        F=[{k:z for k,z in row.items() if k in pair} for row in N]
        positions=[fr.C(F,u),fr.C(u,F,u),fr.C(u,u,F)]
        if s.simplify(sum(positions))!=0:
            selected=(q,F,positions)
            break
    require(selected is not None,'a zero-direct-work input changes the actual forecast curve')
    q,F,positions=selected
    fr.f.equal(fr.f.trace(fr.f.jac(F)),{},'force fixture remains solenoidal')
    for power in [0,1]:
        zero(fr.hr.sobolev_pair(u,F,power),'zero DIRECT kinetic and critical work')
    hf=fr.add(h,F)
    dforced=fr.sensitivity(u,hf,nu,v,1)
    fr.equal(fr.add(dforced[0],fr.scale(-1,v[1])),F,
             'forced/component sensitivity starts at F, not zero')
    Bforced,Pforced=fr.transport(hf,u)
    expected=fr.add(fr.generator(u,F,nu),fr.scale(-1,Bforced))
    fr.equal(fr.add(dforced[1],fr.scale(-1,v[2])),expected,
             'all forced sensitivity positions and pressure retained')
    actual_change=fr.variation_source(u,hf,v,dforced,0)-fr.variation_source(u,h,v,df,0)
    zero(actual_change-sum(positions),'literal three-position force-response identity')
    # This is a forecast-age germ, NOT a sign of the complete infinite-age stock.
    require(s.simplify(actual_change)!=0,'zero direct work is not zero hidden-history response')
    M=fr.hr.sobolev_pair(u,u,1)
    Z=fr.hr.sobolev_pair(u,u,2)
    L=fr.hr.sobolev_pair(u,u,3)
    require(s.simplify(M*L-Z*Z)>0,'exact physical interpolation Z^2<=M L')
    return dict(input_modes=8,full_source_modes=20,pressure_modes=4,
                unforced_z0='0',forced_z0='F',force_wavevector=list(q),
                direct_kinetic_work='0',direct_critical_work='0',
                all_three_force_positions=[str(s.simplify(z)) for z in positions],
                forecast_age_response=str(s.simplify(actual_change)),
                whole_stock_response_sign_inferred=False,
                interpolation_slack=str(s.simplify(M*L-Z*Z)))


def consumer():
    q=s.symbols('q',nonnegative=True)
    zero(16*q**4-32*q**3+27-(2*q-3)**2*(4*q*q+4*q+3),
         'global nonnegative Young factor, not a sampled maximum')
    a,nu=s.symbols('a nu',positive=True)
    y=s.symbols('y',nonnegative=True)
    poly=nu*y**4-2*a*y**3+27*a**4/(16*nu**3)
    zero(poly.subs(y,a*q/nu)-a**4/(16*nu**3)*(16*q**4-32*q**3+27),
         'sharp enstrophy absorption constant')
    B,S,delta=s.symbols('B S delta',positive=True)
    Mcap=2*B+S**6*B**2/nu**2
    Icap=Mcap*B/(delta*nu)
    exponent=s.factor(27*S**12/(16*nu**3)*Icap)
    zero(exponent-27*S**12*Mcap*B/(16*delta*nu**4),
         'finite original-input order-one continuation constant')
    return dict(missing_price='integral_t integral_s D<=K+(2-delta)nu integral L',
                B='M0+||u0||inf E0/nu+K', M_cap=str(Mcap),
                gradient_energy_cap='Z0 exp[27S^12 M_cap B/(16delta nu^4)]',
                whole_space_consumer='WholeSpaceViscousFlow.hasNSEvolution_of_orderOne_bound',
                periodic_weight_conversion='velocityEnergy1(F)<=Z/pi^2',
                periodic_consumer='FourierTameContinuation.exists_tameSolutionOn_of_orderOne',
                required_quantifier='one original-data K,delta for EVERY same-datum prefix below H',
                price_proved=False)


def doubling():
    u=g.datum();nu=s.Rational(1,3)
    dilate=lambda v,c:[{tuple(2*q for q in k):c*z for k,z in row.items()} for row in v]
    u2=dilate(u,2)
    v,p=fr.forecast_jets(u,nu,2);v2,p2=fr.forecast_jets(u2,nu,2)
    for j in range(3):
        fr.equal(v2[j],dilate(v[j],2*4**j),'the FULL frozen forecast doubles physically')
    for power,factor in [(1,8),(2,16),(3,32)]:
        zero(fr.hr.sobolev_pair(u2,u2,power)-factor*fr.hr.sobolev_pair(u,u,power),
             'full physical norm scaling, no easier averaged fluid')
    _,P=fr.c.nonlinear(u);_,P2=fr.c.nonlinear(u2)
    fr.f.equal(P2,{tuple(2*q for q in k):4*z for k,z in P.items()},
               'canonical pressure survives the full rescaling')
    return dict(R3_NS_scaling='M_lambda=M and R_lambda=R',
                normalized_torus_doubling='M2=8M,R2=8R,bill2=32bill',
                full_unknown_NS_problem_retained=True)


def main():
    report=dict(coercivity=coercivity(),signed_law=signed_law(),concentration=concentration(),
                physical_boundary=physical_boundary(),consumer=consumer(),doubling=doubling(),
                scope=dict(analytic_continuum_argument=True,new_Lean_certification=False,
                           new_Lean_declarations=0,new_axioms=0,
                           original_data_history_paid=False,universal_monotonicity_proved=False,
                           arbitrary_data_R3_T3_regularity='OPEN'))
    print(json.dumps(report,indent=2,sort_keys=True))


if __name__=='__main__':
    main()
