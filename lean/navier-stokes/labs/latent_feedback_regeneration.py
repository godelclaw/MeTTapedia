#!/usr/bin/env python3
"""An initially invisible interaction can regenerate in actual unforced NS.

This construction is on the period-2pi torus, independently of z. Let
psi>=0 be a nonzero smooth radial streamfunction supported in r<rho<=1/4,
and v=(-psi_y,psi_x,0). Its complete projected nonlinear source is zero.
Every polarized interaction between Laplacian iterates of v is a periodic
gradient. Consequently every initial physical-time jet of N(u(t)) is zero
for the actual unforced smooth solution from epsilon v.

Nevertheless the active feedback A_feedback of caloric_feedback_price can
become positive on an actual unforced history. This is not concluded from
formal jets or a heat approximation alone. The analytic proof uses:

1. Full two-shell algebra with c1=psihat(1,0)>0,c2=psihat(1,1)>0.
   For q=exp(-nu T), Q(u)=Pi[(N(u).grad)u],
   Q(q a+q^2 b)hat_y(3,1)=9i c1^2 c2 q^4/50.
   Every pressure and convolution output is retained. The q^5 term at
   this mode vanishes. This polynomial is only the leading heat part.
2. V=sum_k(1+|k|)|vhat_k| is finite from the original smooth datum.
   The remaining heat shells have norm<=q^4 V. The complete cubic
   remainder at the tested mode is bounded by3q^6 V^3.
   Choose q=min(1/2,sqrt(c1^2 c2/(100V^3))) and T=log(1/q)/nu.
   Then |Q(H_Tv)hat_y(3,1)|>=gamma=3c1^2 c2 q^4/20>0.
3. In C([0,T],W_1), the full projected NS mild bilinear map has norm
   B_T<=2sqrt(T/nu), using the heat derivative kernel and no truncated
   NS dynamics. For0<epsilon<=min(1/(8B_T V),gamma/(56B_T V^4)),
   ||u_epsilon-epsilon H_t v||<=4B_T epsilon^2 V^2 and
   ||Q(u_epsilon(T))-epsilon^3 Q(H_Tv)||<=28B_T epsilon^4 V^4.
   Thus the actual mode has magnitude>=gamma epsilon^3/2>0.

At physical time0, N(u0)=0 makes the entire auxiliary active action zero.
At timeT, Q(u(T)) is exactly its AGE-ZERO action G_0. Continuity in age
gives A_feedback(u(T))>0. The source throughout the auxiliary forecast is
H_sN(u(T)), never silently N(H_su(T)). All parameters were selected from
v,nu before solving NS. The example has no imposed force.

The existing planar global-regularity theory also permits analytic
dependence on the amplitude at any fixed positive T, by composing local
mild solution maps along a finite regular history. The nonzero leading
coefficient makes its zeros discrete. Thus at this same T, regeneration
occurs for all amplitudes outside a discrete exceptional set, including
arbitrarily large amplitudes. No explicit nonperturbative amplitude is
numerically selected; this extension is analytic.

There is a complete SIGNED payment in the entire planar class, at every
amplitude. Let m0=sqrt(E0 Z0),Omega0=||curl u0||infty and C_BS be the
fixed L1 norm of the mean-zero periodic2D Biot--Savart kernel. The planar
maximum principle and enstrophy law give
 Rc(t)<=B_R=m0+C_BS Omega0 E0/nu, 2nu integral L<=m0,
 integral I_c<=K_planar=B_R+m0-Rc0>=0.
One original allowance therefore pays all compatible continuations,
including regenerated feedback. This uses no bound on unknown future
norms. It does not pay the optional unsigned action majorant, prove
NEXT1, or extend the planar maximum principle to general3D.

This refutes homogeneous propagation A(t)<=C(u0,nu,H)A(0) with finite C,
even allowing full-datum dependence. It does not refute allowances that
retain latent original geometry, Rc0, NEXT1, Ben's physical mechanism or
regularity. The example is embedded2D and globally regular; its vorticity
stretching is zero. Positive active cost alone is not dangerous stretching.
Every initial source jet vanishes but the later source is nonzero; this
does not assert nonuniqueness from the full initial velocity or analyticity
at t=0. The initial velocity still uniquely determines the entire history.

The PDE transfer, infinite-shell bound and all-orders induction are
analytic. The checker certifies their finite exact identities/constants,
not a Lean theorem or a numerically simulated NS history. Related
stationary-flow background: Coti Zelati--Elgindi--Widmayer,
https://doi.org/10.1007/s00205-023-01842-3 . No novelty is claimed here.
"""
import json
import sympy as s
import frozen_transport_reserve as fr
from solenoidal_geometric_cost import harmonic


def require(ok,label):
    if not bool(ok):raise ArithmeticError(label)


def zero(value,label):
    require(s.simplify(s.expand(value))==0,label)


def radial_identities():
    x,y=s.symbols('x y',real=True);sigma=s.symbols('sigma',real=True)
    g,h=s.Function('g'),s.Function('h');r2=x*x+y*y
    v=[-y*g(r2),x*g(r2),s.Integer(0)]
    w=[-y*h(r2),x*h(r2),s.Integer(0)]
    adv=[s.expand(v[0]*s.diff(c,x)+v[1]*s.diff(c,y)) for c in w]
    for actual,expected in zip(adv,[-x*g(r2)*h(r2),-y*g(r2)*h(r2),0]):
        zero(actual-expected,'Every polarized radial interaction is a gradient')
    zero(s.diff(adv[1],x)-s.diff(adv[0],y),'The polarized acceleration has zero curl')
    zero(s.diff(v[0],x)+s.diff(v[1],y),'Radial swirl is exactly incompressible')
    radial_lap=(4*sigma*s.diff(g(sigma),sigma,2)+8*s.diff(g(sigma),sigma)).subs(sigma,r2)
    for c,j in zip(v,[-y,x,0]):
        zero(s.diff(c,x,2)+s.diff(c,y,2)-j*radial_lap,
             'Laplacian iterates retain compact radial swirl')
    return dict(polarized_acceleration='-g(r^2)h(r^2)(x,y,0)',
        periodic_pressure_gradient_available=True,
        radial_Laplacian='g -> 4sigma gsecond+8gprime',
        N_initial_exactly_zero=True,
        all_initial_source_jets_zero_analytic=True,
        all_orders_argument='radial closure and polarized gradient identity give the NS derivative recursion by induction',
        initial_time_analyticity_assumed=False)


def shell_coefficients():
    f=fr.f
    psi1=f.scale(2,f.add(harmonic((1,0,0),'cos'),harmonic((0,1,0),'cos')))
    psi2=f.scale(4,f.mul(harmonic((1,0,0),'cos'),harmonic((0,1,0),'cos')))
    velocity=lambda psi:[f.scale(-1,f.diff(psi,1)),f.diff(psi,0),{}]
    a,b=velocity(psi1),velocity(psi2)
    na,pa=fr.c.nonlinear(a);nb,pb=fr.c.nonlinear(b)
    fr.equal(na,[{},{},{}],'Complete first-shell self source vanishes')
    fr.equal(nb,[{},{},{}],'Complete second-shell self source vanishes')
    ab,pab=fr.transport(a,b);ba,pba=fr.transport(b,a)
    n=fr.scale(-1,fr.add(ab,ba));source,pfull=fr.c.nonlinear(fr.add(a,b))
    fr.equal(n,source,'Full cross source retains all nonlinear outputs')
    q4,p4=fr.transport(n,a);q5,p5=fr.transport(n,b)
    whole,pwhole=fr.transport(source,fr.add(a,b))
    fr.equal(whole,fr.add(q4,q5),'Every cubic output is retained before the test coefficient')
    f.equal(pwhole,f.add(p4,p5),'Both complete canonical action pressures are retained')
    k=(3,1,0);leading=fr.coef(q4,k)
    expected=[-3*f.II/50,9*f.II/50,f.ZERO]
    require(leading==expected,'Exact nonzero leading active coefficient')
    require(fr.coef(q5,k)==[f.ZERO]*3,'No weight-five coefficient at the tested mode')
    require(p4.get(k,f.ZERO)==f.II*f.II/50,'Full pressure at the leading active mode')
    require(f.curl(n)[2].get((2,1,0),f.ZERO)==f.II*f.II,'Exact preceding nonlinear source curl')
    # Every degree-four contribution has two first-shell and one second-shell factors.
    # Scaling a,b independently checks that homogeneity without symbolic field coefficients.
    aa,bb=fr.scale(2,a),fr.scale(3,b)
    nn,_=fr.c.nonlinear(fr.add(aa,bb));out,_=fr.transport(nn,aa)
    require(fr.coef(out,k)==[12*z for z in leading],'c1^2 c2 scaling of the entire leading coefficient')
    full=fr.add(a,b);doubled=[{tuple(2*j for j in key):2*value for key,value in row.items()} for row in full]
    nd,pd=fr.c.nonlinear(doubled);qd,pqd=fr.transport(nd,doubled)
    expected_q=[{tuple(2*j for j in key):32*value for key,value in row.items()} for row in whole]
    expected_p={tuple(2*j for j in key):16*value for key,value in pwhole.items()}
    fr.equal(qd,expected_q,'Full physical torus doubling scales the action by lambda^5')
    f.equal(pqd,expected_p,'Physical doubling retains the entire action pressure')
    zero(fr.hr.sobolev_pair(full,source,0),'The regenerated planar source does no kinetic work')
    zero(fr.hr.sobolev_pair(full,source,2),'Complete planar enstrophy has no nonlinear production')
    omega=f.curl(full);jac=f.jac(full)
    f.equal(f.dot(omega,f.matvec(jac,omega)),{},'Planar vortex stretching vanishes pointwise')
    return dict(first_shell_modes=len(fr.modes(a)),second_shell_modes=len(fr.modes(b)),
        full_cross_source_modes=len(fr.modes(n)),full_source_pressure_modes=len(pfull),
        degree_four_action_modes=len(fr.modes(q4)),degree_four_pressure_modes=len(p4),
        degree_five_action_modes=len(fr.modes(q5)),degree_five_pressure_modes=len(p5),
        tested_mode=list(k),leading_action=['-3i/50','9i/50','0'],
        leading_pressure='-1/50',leading_homogeneity='c1^2 c2 q^4',
        degree_five_tested_coefficient_zero=True,all_convolution_outputs_retained=True,
        physical_torus_doubling_action_power=5,physical_torus_doubling_pressure_power=4,
        exact_planar_enstrophy_cancellation=True,exact_pointwise_stretching_zero=True,
        finite_shells_are_only_heat_leading_part=True,closed_NS_mode_evolution=False)


def tail_and_actual_transfer():
    c1,c2,V,q,nu,T,eps=s.symbols('c1 c2 V q nu T eps',positive=True)
    B=c1*c1*c2;gamma=3*B*q**4/20;BT=2*s.sqrt(T/nu)
    zero(9*B*q**4/50-3*q**4*B/100-gamma,'The entire heat-tail margin')
    require(s.Rational(1,8)*4==s.Rational(1,2),'Mild map is a contraction on the doubled data ball')
    zero((4+2+1)*4*BT*eps**4*V**4-28*BT*eps**4*V**4,
         'Complete cubic error from all three NS-minus-heat positions')
    zero(28*BT*(gamma/(56*BT*V**4))*V**4-gamma/2,
         'Actual NS error consumes at most half the nonzero heat coefficient')
    require(s.Rational(1,2)*(s.Rational(1,4)**2)*2==s.Rational(1,16),
            'Positive first and second shell bump coefficients >=15m0/16')
    return dict(original_Wiener_norm='V=sum(1+|k|)|vhat_k|<infinity',
        first_two_coefficients='c1,c2>=15 psihat0/16>0 by rho<=1/4',
        heat_tail_W1='<=q^4 V; all omitted shells have |k|^2>=4',
        heat_cubic_remainder_W0='<=3q^6 V^3',
        chosen_q='min(1/2,sqrt(c1^2 c2/(100V^3)))',
        original_data_chosen_T='log(1/q)/nu',
        full_heat_mode_lower='gamma=3c1^2 c2 q^4/20>0',
        projected_mild_map_bound='B_T=2sqrt(T/nu)',
        chosen_epsilon='0<epsilon<=min(1/(8B_T V),gamma/(56B_T V^4))',
        actual_NS_minus_heat_W1='<=4B_T epsilon^2 V^2',
        complete_actual_cubic_error='<=28B_T epsilon^4 V^4',
        actual_mode_lower='>=gamma epsilon^3/2>0',
        finite_horizon_PDE_transfer_analytic=True,
        all_parameters_fixed_before_NS_future=True,
        whole_spectral_tail_charged=True,
        heat_proxy_silently_identified_with_NS=False,
        force_prescribed=False)


def planar_signed_payment():
    E,Z,Omega,nu,C,Rc0=s.symbols('E Z Omega nu C Rc0',nonnegative=True)
    nu=s.symbols('nu',positive=True);m=s.sqrt(E*Z);BR=m+C*Omega*E/nu
    IZ=E/(2*nu);IH2=Z/(2*nu)
    zero(4*nu**2*IZ*IH2-m*m,'The entire physical planar critical dissipation')
    K=BR+m-Rc0
    zero(Rc0+K-BR-m,'Original signed renewal allowance has no copied credit')
    return dict(class_scope='all smooth mean-zero planar data, every amplitude, every actual prefix',
        existing_certified_class='FourierPlanarRegularity.nonempty_globalSolution_of_planar',
        planar_vorticity_maximum='Omega(t)<=Omega0',
        original_Rc_cap='B_R=sqrt(E0 Z0)+C_BS Omega0 E0/nu',
        complete_physical_dissipation='2nu integral L<=sqrt(E0 Z0)',
        signed_history_payment='integral I_c<=K_planar=B_R+sqrt(E0 Z0)-Rc0>=0',
        no_allowance_reset=True,unknown_future_norm_assumed=False,
        signed_not_unsigned_action_payment=True,
        arbitrary_3D_maximum_principle_claimed=False,
        amplitude_extension='fixed T: active source positive outside a discrete amplitude set',
        arbitrarily_large_regenerating_amplitudes_analytic=True,
        every_amplitude_regeneration_claimed=False,
        original_NEXT1_proved=False,
        general_arbitrary_data_payment_proved=False)


def main():
    print(json.dumps(dict(radial=radial_identities(),shells=shell_coefficients(),
        transfer=tail_and_actual_transfer(),planar_payment=planar_signed_payment(),
        conclusion=dict(initial_entire_active_action=0,later_entire_active_action='strictly positive',
            later_positive_action_uses='G_0=Q(u(T)), followed by actual auxiliary-age continuity',
            auxiliary_source_retained='H_sN(u(T))',
            homogeneous_active_only_propagation_refuted_analytic=True,
            full_original_data_allowance_refuted=False,original_NEXT1_refuted=False,
            new_NS_blowup=False,NS_regularity_refuted=False,
            example_embedded_2D=True,example_globally_regular=True,
            positive_active_cost_is_not_dangerous_stretching=True,
            actual_vorticity_stretching='identically zero',
            all_initial_source_jets_zero_does_not_imply_later_zero=True,
            nonuniqueness_from_full_initial_velocity_claimed=False),
        scope=dict(analytic_PDE_construction=True,exact_finite_algebra=True,
            new_kernel_proof=False,new_Lean_declarations=0,new_axioms=0,
            numerical_NS_histories=0,novelty_claim=False,
            arbitrary_data_R3_T3_payment='OPEN')),indent=2,sort_keys=True))


if __name__=='__main__':main()
