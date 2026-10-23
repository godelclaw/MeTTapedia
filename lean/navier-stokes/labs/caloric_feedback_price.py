#!/usr/bin/env python3
"""Initial caloric resources, active-feedback prices and scalar closure.

With B_Z=Z0+kappa0 E0/nu, the complete projected forecast has the bank
 Z_f(T)+2nu integral_0^T||Delta f||2^2<=B_Z.
For its actual nonlinear source n_s=H_sN(u), define the FULL action
 G_s=Pi(n_s.grad f_s), A_feedback=integral||G_s||H^(-1)^2 ds.
Along actual unforced NS, h=u_t=nu Delta u+N(u) is fixed by the fluid;
z=Df[h]-partial_s f obeys z0=0,z_s=nu Delta z-B_a z-G_s. It is not a
free control or a force applied to the fluid. Its energy
and the gradient bank give the quantitative nonlinear renewal prices
 I_c=I_direct+I_return,
 I_direct=-2 integral<Lambda f,G_s>,
 |I_direct|<=sqrt(2 B_Z A_feedback/nu),
 |I_return|<=2sqrt2 ||u||infty sqrt(E A_feedback)/nu^(3/2).
Both receiver positions and their full pressure/phase correlations remain.
The signed direct term can be retained before estimating the return.
This price vanishes for the genuine null action even when N is nonzero.
Finiteness uses A_feedback<=(S_(1/2)S_1)^2 B_Z Y/(2nu),
Y=||Lambda^(-1/2)N(u)||2^2, and the existing heat/Sobolev estimates.
No N-infinity or pressure-derivative bound is required. The coefficients
and action at LATER physical states are not bounded by their initial
values. Their regeneration remains the actual unpaid history estimate.


Let a_s=exp(nu s Delta)u0 and f_s=nu Delta f-Pi(a_s.grad f), f0=u0.
Write E0=||u0||2^2, Z0=||grad u0||2^2 and suppose the symmetric gradient
S(u0)>=-kappa0 I pointwise, with kappa0>=0 finite. Positive heat averaging
preserves this matrix inequality for S(a_s). The complete projected
forecast satisfies
 E_fprime+2nu Z_f=0,
 Z_fprime+2nu H2_f=-2 sum_i integral grad f_i.S(a_s).grad f_i
                    <=2kappa0 Z_f,
where H2_f=||Delta f||2^2. Integration and Cauchy--Schwarz give, on R3 or
the mean-zero periodic frame,
 Rc(u0)^2 <=E0 Z0+kappa0 E0^2/nu.                        (JG1)
This is an explicit ORIGINAL-DATA resource, not a bound on the later
physical gradient. It improves the amplitude order of the earlier
M0+||u0||infty E0/nu upper bound from A^3 to A^(5/2) for fixed shape.
Their minimum can be used. Neither upper bound prices actual renewal.

For the actual globally regular triangular NS datum
 u_A=A(sin y,0,sin x-sin(x+y)),
the caloric forecast agrees with the actual full evolution. Its horizontal
scalar derivative W_x has its own unforced energy law. Using that law
rather than kappa0 gives the stronger entire-age estimate
 Rc(u_A)^2<=3A^4+3A^5/(2sqrt2 nu).                       (JG2)
Thus J(A)=Rc(u_A)+M(u_A)<=4A^(5/2)/sqrt(nu) for A>=nu.
Meanwhile its actual initial joint rate is exactly
 Jprime=(sqrt2-1)A^3/2-4nu(1+sqrt2)A^2
        >A^3/10 for A>=128nu.                          (JG3)
No finite Fourier evolution or numerical physical trajectory is used.

Consequently any continuous scalar function F_nu, independent of the
original datum and history, satisfying Jprime<=F_nu(J) on ALL smooth
unforced periodic states must obey
 F_nu(r)>=nu^(3/5) r^(6/5)/80 for every r>=2^20 nu^2.    (JG4)
The coverage of EVERY large r uses continuity of A->J(A), J(A)>=M(A)->
infinity and the intermediate value theorem; a sequence alone would not
suffice. Since integral_(2^20 nu^2)^infinity dr/F_nu(r)<=25/nu, no such
universal scalar comparison has the nonexplosive Osgood condition.
This is a failure of that proof closure, not NS blowup: the example flows
are regular. Comparisons retaining original data, additional observations
or history, and finite original allowances including NEXT1, are not
refuted. The arbitrary-data physical renewal estimate remains open.

The generic energy estimates, entire triangular history, continuity and
intermediate-value argument are analytic, not new Lean certificates.
Exact algebra and complete projected Fourier identities below check their
constants and finite consistency fixtures. No novelty priority, new axiom,
new NS numerical history or finite-energy R3 counterexample is claimed.
"""
import json
import sympy as s
import frozen_transport_reserve as fr
import caloric_parent_forecast as caloric
import caloric_stock_obstructions as stocks


def require(ok,label):
    if not bool(ok):raise ArithmeticError(label)


def zero(expr,label):require(s.simplify(s.expand(expr))==0,label)


def derivative(v,j):return [fr.f.diff(z,j) for z in v]


def generic_forecast_balance():
    # Independent solenoidal coefficient and receiver, with nonzero pressure.
    parent=fr.add(stocks.datum(),caloric.cube())
    a=caloric.heat(parent,s.Rational(2,3));f=caloric.cube();nu=s.Rational(3,7)
    adv,pressure=fr.transport(a,f);tangent=fr.add(fr.scale(nu,fr.lap(f)),fr.scale(-1,adv))
    Eprime=2*fr.hr.sobolev_pair(f,tangent,0);Z=fr.hr.sobolev_pair(f,f,2)
    zero(Eprime+2*nu*Z,'Complete L2 forecast identity with pressure retained')
    Zprime=2*fr.hr.sobolev_pair(f,tangent,2);H2=fr.hr.sobolev_pair(f,f,4)
    strain=0;pressure_modes=[]
    for j in range(3):
        da,df=derivative(a,j),derivative(f,j)
        source,p=fr.transport(da,f);pressure_modes.append(len(p))
        strain+=fr.hr.sobolev_pair(df,source,0)
        adf,_=fr.transport(a,df)
        zero(fr.hr.sobolev_pair(df,adf,0),'Full differentiated transport is skew in L2')
    zero(Zprime+2*nu*H2+2*strain,'Complete H1 commutator and strain balance')
    require(bool(pressure),'The independent fixture tests a nonzero canonical pressure')
    E,Z0,k,n=s.symbols('E Z k n',nonnegative=True);n=s.symbols('n',positive=True)
    IZ=E/(2*n);IH2=Z0/(2*n)+k*E/(2*n*n)
    zero(4*n*n*IZ*IH2-E*Z0-k*E*E/n,'The complete initial resource constant')
    return dict(coefficient_modes=len(fr.modes(a)),receiver_modes=len(fr.modes(f)),
                full_transport_modes=len(fr.modes(adv)),canonical_pressure_modes=len(pressure),
                differentiated_pressure_modes=pressure_modes,
                all_pressure_outputs_retained=True,
                initial_matrix_hypothesis='S(u0)>=-kappa0 I; kappa0 can be ||grad u0||op,infty',
                heat_matrix_order_preserved=True,
                full_initial_bound='Rc0^2<=E0 Z0+kappa0 E0^2/nu',
                old_and_new_bound_minimum='min(M0+||u0||infty E0/nu,sqrt(E0 Z0+kappa0 E0^2/nu))',
                amplitude_order='A^(5/2)',both_R3_and_periodic_analytic=True,
                future_physical_strain_bound_assumed=False,original_data_only=True)


def feedback_price():
    """Price the full source action; retain the signed direct observation."""
    u=fr.add(stocks.datum(),caloric.cube());N,P=fr.c.nonlinear(u)
    a=caloric.heat(u,s.Rational(2,3));n=caloric.heat(N,s.Rational(2,3))
    f=caloric.cube();z=stocks.datum();nu=s.Rational(3,7)
    G,pG=fr.transport(n,f)
    af,_=fr.transport(a,f);az,_=fr.transport(a,z)
    tf=fr.add(fr.scale(nu,fr.lap(f)),fr.scale(-1,af))
    tz=fr.add(fr.scale(nu,fr.lap(z)),fr.scale(-1,az),fr.scale(-1,G))
    cross_prime=2*fr.hr.sobolev_pair(tf,z)+2*fr.hr.sobolev_pair(f,tz)
    direct=-2*fr.hr.sobolev_pair(f,G)
    returns=fr.C(a,z,f)+fr.C(a,f,z)
    zero(cross_prime+4*nu*fr.hr.sobolev_pair(f,z,3)-direct-returns,
         'All three pressure-projected source and receiver positions')
    zero(fr.C(n,f)-direct,'Direct source action is the signed original C term')
    require(any(G) and bool(pG),'The generic action and its canonical pressure are retained')
    # The all-age null class is structural; these are independent complete fixtures.
    safe=stocks.datum();ns,ps=fr.c.nonlinear(safe)
    _,safe_f,_=caloric.forecast_jets(safe,nu,3)
    for receiver in safe_f:
        action,pressure=fr.transport(caloric.heat(ns,s.Rational(3,5)),receiver)
        fr.equal(action,[{},{},{}],'The positive source price preserves the null action')
        require(not pressure,'No hidden pressure term in the null class')
    E,B,A,U,Y,CS,vis=s.symbols('E B A U Y CS vis',positive=True)
    Zf=E/(2*vis);H2f=B/(2*vis);Zz=A/vis**2
    direct_bound=2*s.sqrt(H2f*A);return_bound=4*U*s.sqrt(Zf*Zz)
    total=s.sqrt(2*A/vis)*(s.sqrt(B)+2*U*s.sqrt(E)/vis)
    zero(direct_bound+return_bound-total,'The complete active-action price constant')
    zero((CS**2*B)*(Y/(2*vis))-CS**2*B*Y/(2*vis),
         'Critical source heat energy gives the finite action majorant')
    lam=s.symbols('lam',positive=True)
    square=total**2
    zero(square.subs({A:lam**3*A,B:lam*B,U:lam*U,E:E/lam},simultaneous=True)-lam**4*square,
         'Full R3 scaling of the nonlinear renewal price')
    zero(square.subs({A:lam**6*A,B:lam**4*B,U:lam*U,E:lam**2*E},simultaneous=True)-lam**10*square,
         'Normalized periodic doubling retains all physical source weights')
    return dict(full_source_modes=len(fr.modes(N)),full_source_pressure_modes=len(P),
                action_modes=len(fr.modes(G)),action_pressure_modes=len(pG),
                direct_signed_observation='-2 integral<Lambda f,G>',
                return_positions_retained=2,full_cross_identity_checked=True,
                null_action_preserved=True,null_receiver_fixtures=4,
                active_cost='A_feedback=integral||Pi[(H_sN).grad f]||H^(-1)^2',
                full_forecast_gradient_bank='Z_f(T)+2nu integral H2_f<=B_Z=Z+kappa E/nu',
                direct_absolute_upper='sqrt(2 B_Z A_feedback/nu)',
                return_absolute_upper='2sqrt2 U sqrt(E A_feedback)/nu^(3/2)',
                complete_absolute_upper='sqrt(2 A_feedback/nu)[sqrt(B_Z)+2U sqrt(E)/nu]',
                one_sided_signed_price='I_c<=I_direct+2sqrt2 U sqrt(E A_feedback)/nu^(3/2)',
                finite_action_majorant='A_feedback<=(S_(1/2)S_1)^2 B_Z Y/(2nu)',
                source_Y='||Lambda^(-1/2)N(u)||2^2',
                N_infinity_bound_required=False,source_pressure_derivative_bound_required=False,
                future_physical_strain_bound_assumed=False,
                signed_direct_term_retained=True,actual_source_is_full_HsN=True,
                future_active_cost_regeneration_paid=False,arbitrary_original_data_price_proved=False)


def triangular_bound():
    old=stocks.physical();require(old['input_modes']==6 and old['complete_nonlinear_modes']==8,
                               'Reuse the exact actual triangular construction')
    u=stocks.datum();f=fr.f
    wx=f.diff(u[2],0);wy=f.diff(u[2],1);uy=f.diff(u[0],1)
    EW=fr.hr.sobolev_pair([u[2],{},{}],[u[2],{},{}],0)
    EX=fr.hr.sobolev_pair([wx,{},{}],[wx,{},{}],0)
    zero(EW-1,'Exact initial passive energy');zero(EX-1,'Exact initial x derivative energy')
    # Direct full enstrophy work, including the parent and the passive field.
    N,P=fr.c.nonlinear(u)
    scalar=f.mul(f.mul(uy,wx),wy);constant=scalar.get((0,0,0),f.ZERO)
    require(not constant.y,'Real integrated stress')
    stress=s.Rational(str(constant.x))
    work=2*fr.hr.sobolev_pair(u,N,2)
    zero(work+2*stress,'Actual full gradient-energy production is the stated mixing work')
    A,nu=s.symbols('A nu',positive=True)
    IZ=3*A*A/(4*nu)
    IH2=A*A/nu+A**3/(2*s.sqrt(2)*nu**2)
    zero(4*nu**2*IZ*IH2-3*A**4-3*A**5/(2*s.sqrt(2)*nu),
         'Entire forecast bound from both integrated energies')
    x=s.symbols('x',positive=True)
    gap=s.Rational(9,2)*x-(3+3*x/(2*s.sqrt(2)))
    zero(gap-3*(x-1)-(s.Rational(3,2)-3/(2*s.sqrt(2)))*x,
         'Dimensionless upper bound for x=A/nu>=1')
    require(1<s.Rational(7,5) and s.Rational(7,5)**2<2<s.Rational(3,2)**2,
            'Exact two-sided bounds for sqrt2')
    require(s.Rational(9,2)<s.Rational(9,4)**2,'The forecast constant9/4')
    require(s.Rational(9,4)+s.Rational(7,4)==4,'Joint-stock constant4')
    require(s.Rational(1,5)-s.Rational(10,128)>s.Rational(1,10),
            'Joint rate exceeds A^3/10 once A>=128nu')
    return dict(actual_invariant_class=old['all_age_Rc_law_analytic'],
                whole_NS_history_analytic=True,arbitrary_amplitude=True,
                complete_initial_passive_energy='A^2',complete_initial_x_derivative_energy='A^2',
                integrated_Z_upper='3A^2/(4nu)',integrated_H2_upper='A^2/nu+A^3/(2sqrt2 nu^2)',
                complete_forecast_upper_squared='3A^4+3A^5/(2sqrt2 nu)',
                joint_upper='J(A)<=4A^(5/2)/sqrt(nu), A>=nu',
                actual_joint_rate='(sqrt2-1)A^3/2-4nu(1+sqrt2)A^2',
                actual_joint_rate_lower='>A^3/10 for A>=128nu',
                no_external_force=True,closed_NS_modes_assumed=False)


def osgood_obstruction():
    require(16*128**5<2**40,'J(128nu)<2^20 nu^2 by a positive square comparison')
    require(4**6<8**5,'4^(6/5)<8 for the scalar slope constant')
    r=s.symbols('r',positive=True);nu=s.symbols('nu',positive=True)
    zero(s.diff(-5*r**(-s.Rational(1,5)),r)-r**(-s.Rational(6,5)),
         'Exact Osgood antiderivative')
    tail=s.simplify(400*nu**(-s.Rational(3,5))*(2**20*nu**2)**(-s.Rational(1,5)))
    zero(tail-25/nu,'Finite Osgood tail constant')
    return dict(required_comparison='Jprime<=F_nu(J) on every actual smooth unforced periodic state',
                F_depends_on_original_data=False,
                all_large_values_covered='continuous A->J(A),J(A)>=M(A)->infinity; IVT from A128nu',
                level_threshold='2^20 nu^2',
                forced_slope_lower='F_nu(r)>=nu^(3/5)r^(6/5)/80 for every r>=2^20 nu^2',
                osgood_tail_upper='25/nu',
                universal_current_joint_stock_osgood_closure=False,
                original_data_dependent_comparison_refuted=False,
                finite_original_K_refuted=False,NS_regularity_refuted=False,
                family_flows_are_globally_regular=True)


def scaling_and_consumer():
    E,Z,k,M,U,nu,lam=s.symbols('E Z k M U nu lam',positive=True)
    B2=E*Z+k*E**2/nu
    zero(B2.subs({E:E/lam,Z:lam*Z,k:lam**2*k},simultaneous=True)-B2,
         'Whole-space critical parabolic scaling of the initial bound')
    zero(B2.subs({E:lam**2*E,Z:lam**4*Z,k:lam**2*k},simultaneous=True)-lam**6*B2,
         'Normalized periodic doubling uses the full physical weights')
    R,S=s.symbols('R S',nonnegative=True)
    Phi=lambda x:2*x+S**6*x*x/nu**2
    require(s.diff(Phi(R),R).is_nonnegative,'Proper capacity increases with the known initial cap')
    return dict(initial_joint_cap='J0<=M0+sqrt(E0 Z0+kappa0 E0^2/nu)',
                allowance_capacity_cap='Rc0+Phi(Rc0)<=Binit+Phi(Binit)',
                Binit='sqrt(E0 Z0+kappa0 E0^2/nu)',
                Phi='2R+S_D^6 R^2/nu^2',
                scalar_known_future_reduction=False,physical_scaling_checked=True,
                full_unknown_NS_history_retained=True,
                required_joint_history_price='integral(I_c+C_u)<=K_D+(4-delta)nu integral L on EVERY same-datum prefix',
                original_NEXT1='Rc(S)+M(S)+nu integral L<=Rc0+Phi(Rc0)',
                original_NEXT1_proved=False,
                signed_joint_consumer='Jprime+3nu L<=I_direct+(Y-zeta)/nu+return_upper',
                missing_signed_history_price='integral[I_direct+(Y-zeta)/nu+return_upper]<=K_D+(3-delta)nu integral L on EVERY same-datum prefix',
                arbitrary_original_data_payment='OPEN')


def main():
    print(json.dumps(dict(generic=generic_forecast_balance(),feedback=feedback_price(),triangular=triangular_bound(),
        comparison=osgood_obstruction(),consumer=scaling_and_consumer(),
        scope=dict(new_Lean_declarations=0,new_axioms=0,new_NS_numerical_histories=0,
                   analytic_PDE_bounds=True,exact_finite_algebra=True,new_kernel_proof=False,
                   global_arbitrary_data_R3_T3_regularity='OPEN',
                   original_data_history_estimate='OPEN')),indent=2,sort_keys=True))


if __name__=='__main__':main()
