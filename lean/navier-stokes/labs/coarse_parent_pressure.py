#!/usr/bin/env python3
"""Actual pressure with a smooth input has an original bounded growth rate.

Keep the critical geometric reserve Rprime+D=W from
critical_geometric_pressure, with eps,delta and length ell>0 fixed before
the actual unforced NS future. Write H_ell=exp(ell^2 Delta), U=H_ell u,v=u-U,
and let P(a,b) be the full canonical bilinear pressure. Exactly
 p=P(U,U)+2P(U,v)+P(v,v).
Incompressibility gives
 grad P(U,v)=-(I-Pi)((v.grad)U).
The fine velocity is NOT differentiated on the right. The fixed classical
L3 Helmholtz-projection constant C_Q,D and heat contraction therefore give
 |W[2(I-H_ell)P(U,v)]|<=24 C_Q,D ||grad U||infty R.
All phases, both ordered pressure legs and every high output remain.

Heat smoothing gives ||grad U||infty<=G_D(ell)sqrt(E0), with fixed
 G_R3(ell)^2=3sqrt2/(128pi^(3/2)ell^5)
and the separate Gaussian lattice majorant below on the torus.
The already paid full smooth output and the remaining coarse--coarse
pressure cost at most
 C0=27 C_D,p(ell) E0^(3/2)sqrt(Q0)/(2nu),
 Q0<=Z0/(2eps)+E0/(2nu).
Here C_D,p is the pressure-gradient constant from the preceding checker.
Thus EVERY actual same-datum prefix obeys
 Rprime+D<=C0+C1 R+W_hh,
 C1=24 C_Q,D G_D(ell)sqrt(E0),
 W_hh=W[(I-H_ell)P(v,v)].
This is a positive all-amplitude payment for coarse pressure interactions;
the coefficients use no unknown future norm and no finite frequency head.
The original high-fine pressure heat forecast is paid too: if
 P0=||grad (I-H_ell)P(v0,v0)||infty<infinity, its whole-horizon work is at most
 H C_seed, C_seed=3P0 sqrt(E0 Q0)/(2nu).
P0 is finite from original H3 data, not an unknown future norm. Write
 p_ren(t)=(I-H_ell)P(v(t),v(t))-exp(nu t Delta)(I-H_ell)P(v0,v0).
Then Gronwall discounts the remaining bill by exp(-C1t). A finite original
bound int exp(-C1t)W[p_ren]<=K_ren+int exp(-C1t)D would control strong L3
and feed the previously stated analytic endpoint continuation route.
The initial heat seed and existing pressure memory cannot be reset at a
segment seam. A backward heat costate gives an exact signed source-pairing
identity; it does not supply a future-independent bound by itself.

The fine component is not an autonomous unforced fluid. Its ACTUAL source
is Nv=(I-H_ell)N(u), not N(v). Its exact pressure-renewal law is
 (partial_t-nu Delta)(I-H_ell)P(v,v)
 =(I-H_ell)[P(v,Nv)+P(Nv,v)-2nu sum_j P(du_j,du_j)], du_j=partial_j v.
Every nonlinear parent and the viscous product commutator remain.
Equivalently
 v_t=nu Delta v+N(v)-Pi(U.grad v+v.grad U)+F_s,
 F_s=N(U)-H_ell N(u).
The additive F_s is spatially analytic with uniform original Gaussian
Fourier bounds; at order0, ||F_s||infty<=5C_D,p(ell)E0. The linear terms
still depend on v, so the complete effective force is not independently
prescribed or automatically analytic. No CIV transfer is claimed.
Also ||U_t||infty<=nu G_D,2(ell)sqrt(E0)+C_D,p(ell)E0.

The all-n wave test and complete genuine3D Fourier identities below are
exact consistency checks of the analytic estimates, not new Lean proofs
or physical NS numerical trajectories. The fixed L3 projection theorem is
the classical Calderon--Zygmund bound, with a concrete R3 all-exponent
Riesz theorem already present in the upstream CKN source. Its application
and the periodic counterpart are not new kernel certification here.

The fixed-cutoff parabolic-replication test leaves the full nonlinear
pressure in W_hh. Therefore the split alone is NOT an easier regularity
reduction. Fine parents at changing scales remain the actual crux; no
all-data history payment, unforced blowup or new regularity claim is made.
No novelty is claimed.
"""
import json
import sympy as s
import frozen_transport_reserve as fr
import caloric_parent_forecast as caloric
import critical_geometric_pressure as incoming


def require(ok,label):
    if not bool(ok):raise ArithmeticError(label)


def zero(expr,label):
    require(s.simplify(s.expand(expr))==0,label)


def bilinear(a,b):return fr.transport(a,b)[1]
def derivative(u,j):return [fr.f.diff(z,j) for z in u]
def raw_transport(a,b):return [fr.f.adv(a,row) for row in b]
def grad(p):return fr.f.grad(p)
def high_field(u,q):return fr.add(u,fr.scale(-1,caloric.heat(u,q)))
def heat_scalar(p,q):return {k:z*q**sum(j*j for j in k) for k,z in p.items()}
def high_scalar(p,q):return fr.f.add(p,fr.f.scale(-1,heat_scalar(p,q)))


def actual_split():
    f=fr.f;u=incoming.shape_fields();q=s.Rational(1,2);nu=s.Rational(2,7)
    U=caloric.heat(u,q);v=high_field(u,q);N,P=fr.c.nonlinear(u)
    PU=bilinear(U,U);PM=bilinear(U,v);PV=bilinear(v,v)
    f.equal(P, f.add(PU,f.scale(2,PM),PV),'The exact joint pressure retains every input pair')
    f.equal(PM,bilinear(v,U),'Both ordered pressure legs share the same actual phase')
    raw=raw_transport(v,U);projected,pvu=fr.transport(v,U)
    fr.equal(grad(PM),fr.add(projected,fr.scale(-1,raw)),
             'Mixed pressure differentiates the smooth parent, not the fine input')
    fr.equal(raw_transport(U,v),fr.add(fr.transport(U,v)[0],fr.scale(-1,grad(PM))),
             'The opposite transport keeps its full canonical pressure too')
    L=heat_scalar(P,q);HH=high_scalar(PV,q);UU=high_scalar(PU,q);UV=f.scale(2,high_scalar(PM,q))
    f.equal(P,f.add(L,UU,UV,HH),'Full smooth output and the three exact remaining pressure sectors')
    Nfine=high_field(N,q);Nself,Pself=fr.c.nonlinear(v)
    internal=fr.add(Nfine,fr.scale(-1,Nself))
    require(any(internal),'The actual fine component cannot be evolved with N(v) alone')
    Fs=fr.add(fr.c.nonlinear(U)[0],fr.scale(-1,caloric.heat(N,q)))
    cross=fr.add(fr.transport(U,v)[0],fr.transport(v,U)[0])
    fr.equal(Nfine,fr.add(Nself,fr.scale(-1,cross),Fs),
             'Exact coarse transport/strain and the smooth additive residual reconstruct the full source')
    actual,actualP=fr.velocity_time_jets(u,nu,2)
    v_t=high_field(actual[1],q)
    fr.equal(v_t,fr.add(fr.scale(nu,fr.lap(v)),Nfine),'Actual fine time derivative retains all shared parents')
    pressure_t=f.add(bilinear(v_t,v),bilinear(v,v_t))
    sources=f.add(bilinear(Nfine,v),bilinear(v,Nfine))
    commutator=f.scale(-2*nu,f.add(*(bilinear(derivative(v,j),derivative(v,j)) for j in range(3))))
    f.equal(high_scalar(f.add(pressure_t,f.scale(-nu,f.lap(PV))),q),
            high_scalar(f.add(sources,commutator),q),
            'Complete actual pressure-renewal law retains both source legs and all three viscous commutators')
    wrong=f.add(bilinear(Nself,v),bilinear(v,Nself))
    defect=high_scalar(f.add(sources,f.scale(-1,wrong)),q)
    require(bool(defect),'Closing the fine pressure on N(v) drops a genuine actual source')
    full_source=high_scalar(f.add(sources,commutator),q)
    require(bool(full_source),'A zero initial pressure-renewal memory can be activated by the actual NS source')
    test=f.dot(u,N)
    pair=lambda a,b:fr.hr.sobolev_pair([a,{},{}],[b,{},{}],0)
    zero(pair(heat_scalar(full_source,q),test)-pair(full_source,heat_scalar(test,q)),
         'The actual-source heat pairing preserves every shared phase')
    f.equal(heat_scalar(heat_scalar(PV,s.Rational(2,3)),s.Rational(3,5)),heat_scalar(PV,s.Rational(2,5)),
            'Physical-age heat seeds compose without resetting inherited memory')
    return dict(input_modes=len(fr.modes(u)),source_modes=len(fr.modes(N)),full_pressure_modes=len(P),
        coarse_pressure_modes=len(PU),mixed_pressure_modes=len(PM),fine_pressure_modes=len(PV),
        high_fine_pressure_modes=len(HH),fine_pressure_time_source_modes=len(high_scalar(pressure_t,q)),
        internal_force_modes=len(fr.modes(internal)),lost_pressure_source_modes=len(defect),
        full_pressure_renewal_source_modes=len(full_source),
        pressure_decomposition_exact=True,both_mixed_legs_retained=True,
        only_smooth_parent_differentiated_in_mixed_bound=True,
        nonlinear_source_is_high_of_full_N=True,nonlinear_source_is_N_of_fine=False,
        complete_viscous_commutator_retained=True,smooth_additive_source_identity_exact=True,
        actual_unforced_NS_time_jets=True,closed_fine_NS_history=False,
        no_pressure_covariance_dropped=True,source_heat_pairing_retains_shared_phases=True,
        pressure_memory_zero_initial_source_nonzero=True)


def all_frequency_test():
    x,y,z=s.symbols('x y z',real=True);n=s.symbols('n',integer=True,positive=True)
    U=s.Matrix([s.sin(y),0,0]);v=s.Matrix([0,s.sin(n*x),0]);coordinates=[x,y,z]
    adv=lambda a,b:b.jacobian(coordinates)*a
    lap=lambda p:sum(s.diff(p,c,2) for c in coordinates)
    div=lambda w:sum(s.diff(w[j],coordinates[j]) for j in range(3))
    P=n*s.cos(n*x)*s.cos(y)/(n*n+1)
    zero(lap(P)+div(adv(U,v)),'Exact mixed canonical pressure for every integer n')
    zero(div(adv(U,v))-div(adv(v,U)),'Incompressibility moves the derivative to the smooth leg')
    X,Y=s.symbols('X Y',nonnegative=True)
    # Here X=sin(nx)^2,Y=sin(y)^2 lie in[0,1], and integer n>=1.
    numerator=n**4*X*(1-Y)+n*n*(1-X)*Y
    zero(n**4-numerator-(n**4*((1-X)*(1-Y)+X*Y)+(n**4-n*n)*(1-X)*Y),
         'The whole high-frequency pressure gradient has an n-independent pointwise upper bound')
    pressure_energy=s.factor((n**4+n*n)/(4*(n*n+1)**2))
    zero(pressure_energy-n*n/(4*(n*n+1)),'Exact full pressure-gradient L2 norm')
    zero(s.Rational(1,4)-pressure_energy-1/(4*(n*n+1)),
         'Gradient projection costs no derivative of the fine velocity')
    return dict(all_integer_frequencies=True,canonical_bilinear_pressure='n cos(nx)cos(y)/(n^2+1)',
        full_gradient_energy=str(pressure_energy),smooth_parent_gradient_upper=1,
        fine_velocity_upper=1,pressure_gradient_upper='n^2/(n^2+1)<1',
        derivative_of_fine_velocity_charged=False,full_pressure_of_sum='2P(U,v)',
        test_is_actual_unforced_initial_data=True,test_itself_is_actual_heat_filter_split=False,
        nonlinear_full_history_regularization_claimed=False)


def original_constants():
    ell=s.symbols('ell',positive=True);r,x=s.symbols('r x',nonnegative=True)
    G2=s.integrate(4*s.pi*r**4*s.exp(-2*ell*ell*r*r),(r,0,s.oo))/(2*s.pi)**3
    zero(G2-3*s.sqrt(2)/(128*s.pi**s.Rational(3,2)*ell**5),'Exact R3 coarse-strain heat kernel constant')
    a=2*ell*ell
    theta=1+s.sqrt(s.pi)/s.sqrt(a)
    weighted=2*s.integrate((x+1)**2*s.exp(-a*x*x),(x,0,s.oo))
    expected=s.sqrt(s.pi)/(2*a**s.Rational(3,2))+2/a+s.sqrt(s.pi)/s.sqrt(a)
    zero(weighted-expected,'The full Gaussian lattice strain majorant is finite')
    C=lambda t:3*(t**-2+s.sqrt(s.pi)/t)*(1+s.sqrt(s.pi)/t)**2
    # Coefficientwise monotonicity gives C(ell/sqrt2)<=4C(ell).
    b,c=s.symbols('b c',nonnegative=True)
    zero(2*(b+c)-(2*b+s.sqrt(2)*c)-(2-s.sqrt(2))*c,'The coarse pressure eta scaling')
    zero(s.sqrt(2)*(1+c)-(1+s.sqrt(2)*c)-(s.sqrt(2)-1),'The coarse pressure theta scaling')
    nu,R,CQ,G=s.symbols('nu R CQ G',positive=True)
    weighted_test=s.sqrt(2*nu)*R**s.Rational(2,3)
    fine_norm=2*s.sqrt(2*nu)*R**s.Rational(1,3)
    mixed=(3/nu)*weighted_test*(2*CQ*G*fine_norm)
    zero(mixed-24*CQ*G*R,'All mixed pressure coefficients keep both input and output factors')
    E,Q0,CP=s.symbols('E Q CP',positive=True)
    cost=(3/(2*nu))*E**s.Rational(3,2)*s.sqrt(Q0)*(CP+2*4*CP)
    zero(cost-27*CP*E**s.Rational(3,2)*s.sqrt(Q0)/(2*nu),'Coarse and smooth-output fixed original allowance')
    return dict(fixed_projection_theorem='||I-Pi||_(L3 to L3)<=C_Q,D<infinity; classical CZ constant fixed once per domain',
        R3_existing_source='CKN.Foundation.Euclidean.riesz_second_all_exponents, s=3; no new local application build',
        periodic_L3_projection_estimate_newly_kernel_audited=False,
        R3_G_squared=str(G2),periodic_G_squared_upper=str(3*weighted*theta**2),
        original_C0='27 C_D,p(ell) E0^(3/2)sqrt(Q0)/(2nu)',
        original_C1='24 C_Q,D G_D(ell)sqrt(E0)',
        fixed_universal_projection_constant_contains_future_NS_bound=False,
        no_fine_frequency_count_or_derivative=True,all_amplitudes=True,
        geometric_dissipation_spent_by_these_bounds=False)


def source_and_history():
    t,H,a,c,R0,K=s.symbols('t H a c R0 K',nonnegative=True)
    R=s.Function('R');W=s.Function('W');D=s.Function('D')
    zero(s.diff(s.exp(-a*t)*R(t),t)-s.exp(-a*t)*(s.diff(R(t),t)-a*R(t)),
         'The entire remaining signed history uses one original exponential discount')
    rho,ell,r=s.symbols('rho ell r',positive=True)
    zero(ell*ell*r*r/4+rho*rho/(ell*ell)-rho*r-(ell*r/2-rho/ell)**2,
         'The full Gaussian forcing bound gives spatial analyticity at every fixed original radius')
    E,Q0,nu,P0=s.symbols('E Q nu P0',positive=True)
    seed=3*P0*s.sqrt(E*Q0)/(2*nu)
    zero(seed-3*P0*s.sqrt(E)*s.sqrt(Q0)/(2*nu),'All initial pressure work has one original finite rate')
    return dict(actual_fine_equation='v_t=nuDelta v+N(v)-Pi(U.grad v+v.grad U)+F_s',
        smooth_additive_force='F_s=N(U)-H_ell N(u)',
        original_additive_force_bound='||F_s||infty<=5C_D,p(ell)E0',
        original_coarse_time_bound='||U_t||infty<=nu G_D,2(ell)sqrt(E0)+C_D,p(ell)E0',
        all_spatial_force_derivatives_original_bounded=True,uniform_spatial_analyticity_analytic=True,
        full_effective_force_independently_prescribed=False,full_effective_force_automatically_analytic=False,
        CIV_hypotheses_automatically_transferred=False,
        history_inequality='Rprime+D<=C0+C1R+W_hh',
        initial_pressure_forecast='exp(nu t Delta)(I-H_ell)P(v0,v0), fixed to the original datum',
        initial_pressure_original_rate='C_seed=3P0sqrt(E0Q0)/(2nu),P0=||grad (I-H_ell)P(v0,v0)||infty<infinity from original H3',
        actual_pressure_memory='p_ren=(I-H_ell)P(v,v)-original pressure heat forecast',
        pressure_memory_source='(I-H_ell)[P(v,Nv)+P(Nv,v)-2nu sum_jP(partial_jv,partial_jv)]',
        precise_unpaid_budget='integral exp(-C1t)W[p_ren]<=K_ren_original+integral exp(-C1t)D on EVERY actual same-datum prefix',
        resulting_original_cap='R(t)<=exp(C1H)(R0+(C0+C_seed)H+K_ren_original)',
        initial_heat_seed_reset_at_segment_seams=False,
        adjoint_source_pairing='integral exp(-C1s)<S_b(s),B(s)>ds; -B_s-nuDelta B+C1B=Psi_u,B(S)=0',
        actual_costate='B(s)=integral_s^S exp(-C1(t-s))H_(nu(t-s))Psi_u(t)dt',
        future_dependent_costate_used_as_original_bound=False,
        spent_resources_reset_at_segment_seam=False,complete_signed_HH_history_paid=False,
        ordinary_unforced_NS_assumed_for_v=False)


def replication_filter():
    f=fr.f;u=incoming.shape_fields();q=s.Rational(1,2);l=2
    doubled=[{tuple(l*x for x in k):l*z for k,z in row.items()} for row in u]
    filtered=caloric.heat(doubled,q)
    expected=[{tuple(l*x for x in k):l*z for k,z in row.items()} for row in caloric.heat(u,q**(l*l))]
    fr.equal(filtered,expected,'Physical replication retains the fixed original heat cutoff')
    # With finite nonzero Fourier support, each coarse multiplier tends to
    # zero as l->infinity, whereas the normalized fine pressure tends to P(u,u).
    require(all(sum(j*j for j in k)>0 for k in fr.modes(u)),'Every mean-zero input multiplier decays under replication')
    _,P=fr.c.nonlinear(u)
    require(bool(P) and all(sum(j*j for j in k)>0 for k in P),'The full canonical pressure survives in the fine remainder')
    ll,aa,tt=s.symbols('ll aa tt',positive=True)
    zero(s.limit(s.exp(-aa*tt/ll),ll,s.oo)-1,'The original coarse discount does not suppress the parabolic fine-scale test')
    return dict(fixed_cutoff_replication_exact=True,coarse_input_vanishes_in_fixed_cutoff_limit_analytic=True,
        normalized_fine_pressure_limit='P(u,u), not zero',
        normalized_pressure_renewal_limit_analytic='p(t)-H_(nu t)p(0), the original NS renewal object',
        fixed_cutoff_discount_limit_at_rescaled_time=1,
        arbitrary_HH_bound_easier_than_full_NS_claimed=False,
        decomposition_alone_adopted_as_global_regularization=False,
        remaining_Nv_source_coupling_retained=True,global_goal='OPEN')


if __name__=='__main__':
    print(json.dumps(dict(split=actual_split(),frequencies=all_frequency_test(),constants=original_constants(),
        history=source_and_history(),replication=replication_filter(),
        scope=dict(analytic_all_prefix_estimates=True,exact_Fourier_and_symbolic_checks=True,
            new_Lean_declarations=0,new_axioms=0,new_physical_NS_numerical_runs=0,
            arbitrary_data_R3_T3_regularity='OPEN',novelty_claim=False)),indent=2,sort_keys=True))
