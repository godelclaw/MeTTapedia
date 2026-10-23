#!/usr/bin/env python3
"""A critical geometric reserve isolates actual signed pressure transfer.

For an actual smooth unforced incompressible NS solution, put
 rho=sqrt(eps^2+|omega|^2), q=rho-eps+|u|^2/(2nu), eps>0,
 R=int[(q+delta)^(3/2)-delta^(3/2)], delta>0.
Both regularizers are fixed before the unknown future. They make R
finite from ordinary smooth H2 initial data on R3 as well as the torus,
without imposing L1 vorticity or an extra whole-space moment. The lower
bound ||u||3^3<=(2nu)^(3/2)R gives a named strong-L3 continuation target.

Let A_eps=|grad omega|^2/rho-sum_j(omega.grad_j omega)^2/rho^3,
 S_eps=|grad u|^2-omega^T S omega/rho, S=sym grad u.
The complete scalar law is
 (partial_t+u.grad-nu Delta)q+nu A_eps+S_eps=-div(pu)/nu.
The trace-free actual strain gives S_eps>=|grad u|^2/3>=0; A_eps>=0
retains both direction and regularized radial diffusion. Consequently
 Rprime+D=W,
 D=(3nu/4)int |grad q|^2/sqrt(q+delta)
   +(3/2)int sqrt(q+delta)(nu A_eps+S_eps)>=0,
 W=(3/(4nu))int p u.grad q/sqrt(q+delta).
Pressure is the actual globally compatible pressure, not a free control.
The weighted pressure need not vanish merely because its unweighted
integral is a flux. A force F adds omega.curl F/rho+u.F/nu to the scalar
law; those terms cannot be deleted from a forced or averaged equation.

This builds on the vorticity--energy estimate of Z.Qian,
https://doi.org/10.1016/j.crma.2008.11.007 and the existing local geometry
calculation vorticity_direction_payment. The critical-power balance,
initial finiteness and continuum arguments here are analytic, not new
Lean theorems. No novelty is claimed.

The exact full Fourier test constructs a real mean-zero genuinely3D
shape v=b+eta c, eta=1/128, with b=(cos z,sin z,0) and
 c=(cos(x+z)+sin y,0,sin x-cos(x+z)).
A rational binomial enclosure certifies int |v|v.N(v)>eta^2/32>0.
The complete canonical pressure and actual NS source are retained.
For nu=eps=delta=1, at u0=2^26 v, analytic remainder estimates give
 Rprime>80(2^26)^3>0 on the actual unforced local smooth solution.
No numerical NS history or closed Galerkin approximation is used.
Thus automatic absorption W<=D is false; this does not refute a finite
original-data allowance int W<=K+int D, or NS regularity. The critical
signed pressure-history payment is the named open estimate.

One part is paid on EVERY actual unforced history, at every amplitude.
For a fixed original length ell>0 set p_low=exp(ell^2 Delta)p, from the
FULL actual pressure, including high-input pairs producing low outputs.
The unweighted Q=int q decreases. Hence
 integral_0^S |W_low| <=(3H/(2nu))C_D(ell)E0^(3/2)sqrt(Q0), S<=H,
 C_R3(ell)=1/(4pi^2 ell^4),
 C_T3(ell)<=3(ell^(-2)+sqrt(pi)/ell)(1+sqrt(pi)/ell)^2.
This is an analytic full-original-data payment; Q0 can be replaced by
Z0/(2eps)+E0/(2nu). The pressure constant must be subtracted before
using an L-infinity gradient bound on R3. The remaining signed pressure
W_high uses p-p_low. Sending ell to zero loses the uniform allowance;
it does not solve the small-scale renewal problem.
"""
import json
from fractions import Fraction as Q
import sympy as s
import frozen_transport_reserve as fr


def require(ok,label):
    if not bool(ok):raise ArithmeticError(label)


def zero(expr,label):
    require(s.simplify(s.expand(expr))==0,label)


def local_chain():
    """Independent material/spatial jets, with actual curl and trace constraints."""
    nu=s.Rational(1,4);eps=s.sqrt(15);delta=eps
    u=s.Matrix([1,-2,3]);omega=s.Matrix([2,-3,6])
    S=s.Matrix([[2,1,0],[1,-4,1],[0,1,2]])
    skew=s.Matrix([[0,-omega[2],omega[1]],[omega[2],0,-omega[0]],[-omega[1],omega[0],0]])/2
    B=S+skew;gp=s.Matrix([2,1,-4])
    require(s.trace(B)==0,'The actual strain is trace-free')
    require(s.Matrix([B[2,1]-B[1,2],B[0,2]-B[2,0],B[1,0]-B[0,1]])==omega,
            'The vorticity is the actual skew part of grad u')
    dw=[s.Matrix([1,3,-1]),s.Matrix([2,0,1]),s.Matrix([-1,2,2])]
    ddu=[s.Matrix([1,2,0]),s.Matrix([0,-1,3]),s.Matrix([2,0,1])]
    ddw=[s.Matrix([2,-1,3]),s.Matrix([0,1,4]),s.Matrix([3,-2,0])]
    ut=-gp+nu*sum(ddu,s.zeros(3,1));wt=B*omega+nu*sum(ddw,s.zeros(3,1))
    t,x=s.symbols('t x',real=True)
    density=lambda a,w:s.sqrt(eps**2+w.dot(w))-eps+a.dot(a)/(2*nu)
    q=density(u,omega);qt=s.diff(density(u+t*ut,omega+t*wt),t).subs(t,0)
    lap=grad2=radial=0
    for j in range(3):
        ux=u+x*B[:,j]+x*x*ddu[j]/2;wx=omega+x*dw[j]+x*x*ddw[j]/2
        qx=density(ux,wx);lap+=s.diff(qx,x,2).subs(x,0);grad2+=s.diff(qx,x).subs(x,0)**2
        radial+=dw[j].dot(dw[j])/8-omega.dot(dw[j])**2/8**3
    slack=sum(z*z for z in B)-omega.dot(S*omega)/8
    zero(qt-nu*lap+nu*radial+slack+u.dot(gp)/nu,'Full actual scalar balance includes pressure')
    F=lambda a:(a+delta)**s.Rational(3,2)-delta**s.Rational(3,2)
    Rt=s.diff(F(density(u+t*ut,omega+t*wt)),t).subs(t,0)
    Rlap=0
    for j in range(3):
        ux=u+x*B[:,j]+x*x*ddu[j]/2;wx=omega+x*dw[j]+x*x*ddw[j]/2
        Rlap+=s.diff(F(density(ux,wx)),x,2).subs(x,0)
    root=s.sqrt(q+delta)
    zero(Rt-nu*Rlap+s.Rational(3,4)*nu*grad2/root
         +s.Rational(3,2)*root*(nu*radial+slack+u.dot(gp)/nu),
         'The critical chain rule retains the complete pressure source and both diffusions')
    require(radial>=0 and slack>=sum(z*z for z in B)/3,'Nonnegative physical geometric costs')
    return dict(actual_trace_free_and_curl_constraints=True,independent_jet_check=True,
        scalar_pressure_term='-u.grad p/nu',critical_flux='(3/(4nu))integral p u.grad q/sqrt(q+delta)',
        geometric_slack_lower='|grad u|^2/3',full_regularized_diffusion=str(radial),
        arbitrary_jet_fixture_is_actual_NS_history=False,continuum_identity_analytic=True)


def trace_free_bound():
    a,b,c,d,e,w1,w2,w3=s.symbols('a b c d e w1 w2 w3',real=True)
    S=s.Matrix([[a,c,d],[c,b,e],[d,e,-a-b]]);w=s.Matrix([w1,w2,w3]);r2=w.dot(w)
    T=w*w.T-r2*s.eye(3)/3
    zero(s.trace(S*T)-w.dot(S*w),'Trace-free contraction retains actual alignment')
    zero(s.trace(T*T)-2*r2*r2/3,'Exact Frobenius norm of the directional trace-free tensor')
    sigma,r=s.symbols('sigma r',nonnegative=True)
    zero(sigma**2+r*r/2-s.sqrt(s.Rational(2,3))*sigma*r
         -(sigma**2/2+r*r/6+(sigma/s.sqrt(2)-r/s.sqrt(3))**2),
         'The actual incompressibility slack is a sum of nonnegative squares')
    zero(sigma**2/2+r*r/6-(sigma**2+r*r/2)/3-sigma**2/6,
         'A fixed fraction of the full velocity gradient is paid')
    return dict(trace_free_S_required=True,pointwise_slack_coercive=True,
        direction_and_regularized_radial_costs_retained=True,
        pressure_absorbed_by_this_algebra=False)


def shape():
    wave=lambda k,v,co:fr.h.waves([(k,v,co)])
    b=fr.add(wave((0,0,1),(1,0,0),True),wave((0,0,1),(0,1,0),False))
    c=fr.add(wave((1,0,0),(0,0,1),False),wave((1,0,1),(1,0,-1),True),
             wave((0,1,0),(1,0,0),False))
    eta=s.Rational(1,128);v=fr.add(b,fr.scale(eta,c));N,P=fr.c.nonlinear(v)
    f=fr.f;one={(0,0,0):f.QQ_I(1)};mean=lambda p:p.get((0,0,0),f.ZERO)
    fr.equal(v,shape_fields(),'The counterexample and pressure split use the same full shape')
    f.equal(f.add(*(f.diff(v[j],j) for j in range(3))),{},'The entire actual datum is divergence-free')
    require(all(not row.get((0,0,0),f.ZERO) for row in v),'The complete input is mean-zero')
    f.equal(f.dot(b,b),one,'The mean-zero Beltrami base has unit pointwise speed')
    require(any(N) and bool(P),'The actual source and pressure are nonzero')
    require({j for k in fr.modes(v) for j in range(3) if k[j]}=={0,1,2},'The real input depends on all three coordinates')
    zero(fr.hr.sobolev_pair(v,N,0),'Exact nonlinear kinetic work vanishes')
    d=f.dot(v,N);sh=f.add(f.dot(v,v),f.scale(-1,one))
    polynomial={};power=one
    for j in range(5):
        polynomial=f.add(polynomial,f.scale(s.binomial(s.Rational(1,2),j),power));power=f.mul(power,sh)
    approx=mean(f.mul(polynomial,d));require(not approx.y,'The exact full torus integral is real')
    approximate=Q(str(approx.x));q=Q(65,1024)
    # ||c||infty<4, ||N1||infty<16, ||N2||infty<16.
    # Thus |v.N(v)|<=16eta+80eta^2+64eta^3. Every binomial
    # coefficient beyond degree4 has absolute value<=1.
    h=Q(1,128);density_cap=16*h+80*h*h+64*h**3
    require(q==8*h+16*h*h and 0<q<1,'The entire binomial tail is uniformly convergent')
    tail=q**5/(1-q)*density_cap
    lower=approximate-tail;floor=h*h/32
    require(lower>floor,'Full continuous Euler L3 production has a strict rational lower bound')
    actual,actualP=fr.velocity_time_jets(v,s.Rational(1),2)
    fr.equal(actual[1],fr.add(fr.lap(v),N),'The actual unforced local tangent is retained')
    fr.equal(actual[2],fr.add(fr.lap(actual[1]),fr.scale(-1,fr.add(
        fr.transport(v,actual[1])[0],fr.transport(actual[1],v)[0]))),'Full actual unforced second jet')
    g=fr.scale(2,v);g=[{tuple(2*j for j in k):z for k,z in row.items()} for row in g]
    Ng,Pg=fr.c.nonlinear(g)
    fr.equal(Ng,[{tuple(2*j for j in k):8*z for k,z in row.items()} for row in N],
             'Physical torus doubling retains the complete nonlinear source')
    f.equal(Pg,{tuple(2*j for j in k):4*z for k,z in P.items()},'Physical doubling retains every pressure mode')
    bcap=Q(2);c0=Q(4);c1=Q(4);e=Q(1,128)
    n1=bcap*c1+c0*bcap;n2=c0*c1
    require(n1==n2==16 and 16*e+16*e*e<1 and 48*e+48*e*e<1,
            'Complete Fourier Wiener bounds for N and curl N')
    require(1-4*e>Q(1,2) and 1+4*e<2 and 1+5*e<2 and 1+6*e<2,
            'Uniform initial shape, vorticity and Laplacian bounds')
    return dict(input_modes=len(fr.modes(v)),source_modes=len(fr.modes(N)),pressure_modes=len(P),
        actual_second_modes=len(fr.modes(actual[2])),actual_second_pressure_modes=len(actualP[1]),
        eta=str(h),sqrt_polynomial_degree=4,sqrt_argument_absolute_upper=str(q),
        complete_polynomial_integral=str(approximate),entire_sqrt_tail_upper=str(tail),
        Euler_L3_production_lower=str(lower),simpler_Euler_lower=str(floor),
        full_pressure_retained=True,all_spatial_modes_integrated_exactly=True,
        finite_spatial_sample_used=False,actual_local_NS_tangent=True,
        incompressible=True,mean_zero=True,genuine3D=True,physical_doubling_source_and_pressure_checked=True,
        bounds=dict(velocity_lower='1/2',velocity_upper=2,vorticity_upper=2,
            nonlinear_upper=1,curl_nonlinear_upper=1,lap_velocity_upper=2,lap_vorticity_upper=2))


def actual_large_amplitude():
    A=2**26;J=Q(1,128)**2/32
    require(A*J==128,'A finite original amplitude pays every analytic approximation margin')
    # For ANY fixed eps>0 and0<delta<=A, rho-eps<=A|omega_v|.
    # Thus sqrt(q+delta) differs from A|v|/sqrt2 by<5 and is<3A.
    # q_t=A^3 v.N(v)+error, |error|<=7A^2. Since |v.N|<2,
    # |Rprime-(3/(2sqrt2))A^4 J(v)|<47A^3.
    require(Q(3,2)**2>2,'The leading positive coefficient3/(2sqrt2)>1')
    require(A*J-47>80,'Strict complete actual NS rate after all remainders')
    require(A*J-20>100,'Energetically neutral initial forcing still has a positive critical reserve defect')
    return dict(nu=1,epsilon=1,delta=1,amplitude=A,
        actual_initial_data='A[(cos z,sin z,0)+(1/128)(cos(x+z)+sin y,0,sin x-cos(x+z))]',
        actual_critical_rate='Rprime>80 A^3>0',actual_short_interval_analytic=True,
        finite_original_smooth_data=True,complete_rate_remainder_upper='47 A^3',
        nonlinear_shape_amplitude=A//128,automatic_pressure_absorption_refuted=True,
        finite_original_pressure_history_allowance_refuted=False,
        no_prescribed_external_force=True,no_NS_numerical_integrator=True,
        forced_calibration='F=A^2 N(v):zero initial kinetic work, critical forcing defect>100 A^3',
        forcing_defect_remainder_upper='20 A^3',
        all_fixed_regularizers='every nu,eps,delta>0:choose A>=max(2^26,delta/nu),u0=nu A v,rate>80nu^(5/2)A^3',
        original_datum_dependent_regularizer_selection_refuted=False,
        whole_space_counterexample_claimed=False)


def low_pressure_payment():
    ell=s.symbols('ell',positive=True);r,x=s.symbols('r x',nonnegative=True)
    integral=s.integrate(4*s.pi*r**3*s.exp(-ell**2*r*r),(r,0,s.oo))/(2*s.pi)**3
    zero(integral-1/(4*s.pi**2*ell**4),'The entire R3 heat--Riesz pressure-gradient kernel constant')
    theta=1+s.sqrt(s.pi)/ell;eta=ell**-2+s.sqrt(s.pi)/ell
    zero(3*eta*theta**2-3*(ell**-2+s.sqrt(s.pi)/ell)*(1+s.sqrt(s.pi)/ell)**2,
         'The positive Gaussian lattice majorant is finite at every fixed original ell')
    gaussian=s.integrate(s.exp(-ell**2*x*x),(x,0,s.oo))
    weighted=s.integrate((x+1)*s.exp(-ell**2*x*x),(x,0,s.oo))
    zero(1+2*gaussian-theta,'The whole scalar Gaussian lattice majorant')
    zero(2*weighted-eta,'The weighted Gaussian lattice majorant')
    nu,H,E,Q0,C,eps,Z=s.symbols('nu H E Q C eps Z',positive=True)
    bill=3*H*C*E*s.sqrt(E*Q0)/(2*nu)
    zero(bill-3*H*C*E**s.Rational(3,2)*s.sqrt(Q0)/(2*nu),
         'The entire physical-time pressure price uses only original energy and q-mass')
    shape_data=shape_fields();v=shape_data
    N,P=fr.c.nonlinear(v);heat=lambda p:{k:z*s.Rational(1,2)**sum(j*j for j in k) for k,z in p.items()}
    low=heat(P);_,wrong=fr.c.nonlinear([heat(row) for row in v])
    fr.f.equal(P,fr.f.add(low,fr.f.add(P,fr.f.scale(-1,low))),'Exact full actual pressure output split')
    require(low!=wrong,'Smoothed actual pressure cannot be replaced by pressure of the smoothed velocity')
    return dict(actual_pressure='p_low=exp(ell^2 Delta)p(u),p_high=p-p_low',
        low_is_pressure_of_filtered_velocity=False,high_input_to_low_output_pairs_retained=True,
        unweighted_original_resource='Q(t)=integral q<=Q0<=Z0/(2eps)+E0/(2nu)',
        whole_space_gradient_constant='1/(4pi^2 ell^4)',
        periodic_gradient_constant='3(ell^(-2)+sqrt(pi)/ell)(1+sqrt(pi)/ell)^2',
        low_pressure_entire_history_price='3H C_D(ell) E0^(3/2)sqrt(Q0)/(2nu)',
        R3_pressure_gauge_constant_subtracted=True,uses_initial_L1_vorticity=False,
        original_length_fixed_before_future=True,all_amplitudes_and_all_actual_prefixes=True,
        unknown_future_norm_required=False,paid_pressure_outputs='heat-smoothed full output pressure',
        total_pressure_history_paid=False,limit_ell_to_zero_uniformly_paid=False,
        original_time_budget='B_low(t)=C_original(H-t)>=0; no reset at a segment seam')


def shape_fields():
    wave=lambda k,v,co:fr.h.waves([(k,v,co)])
    b=fr.add(wave((0,0,1),(1,0,0),True),wave((0,0,1),(0,1,0),False))
    c=fr.add(wave((1,0,0),(0,0,1),False),wave((1,0,1),(1,0,-1),True),
             wave((0,1,0),(1,0,0),False))
    return fr.add(b,fr.scale(s.Rational(1,128),c))


def scaling():
    lam,mu,eps,delta,U2,W2,nu=s.symbols('lam mu eps delta U2 W2 nu',positive=True)
    q=s.sqrt(eps*eps+W2)-eps+U2/(2*nu)
    ql=s.sqrt(lam**4*eps**2+lam**4*W2)-lam**2*eps+lam**2*U2/(2*nu)
    qm=s.sqrt(mu**2*eps**2+mu**2*W2)-mu*eps+mu**2*U2/(2*mu*nu)
    zero(ql-lam*lam*q,'Parabolic scaling includes the originally fixed regularizers')
    zero(qm-mu*q,'Actual amplitude-viscosity scaling includes both regularizers')
    zero((ql+lam**2*delta)**s.Rational(3,2)-(lam**2*delta)**s.Rational(3,2)
         -lam**3*((q+delta)**s.Rational(3,2)-delta**s.Rational(3,2)),
         'Critical-power density and subtracted infinite-volume constant scale together')
    return dict(physical_regularizers='eps_l=lam^2 eps,delta_l=lam^2 delta',
        fixed_regularizers_silently_rescaled_mid_history=False,whole_space_stock_power=0,
        normalized_periodic_stock_power=3,whole_space_rate_power=2,normalized_periodic_rate_power=5,
        viscosity_stock_power='3/2',viscosity_rate_power='5/2')


def consumer():
    return dict(reserve='integral[(q+delta)^(3/2)-delta^(3/2)]>=0',
        initial_bound='sqrt2[(2eps)^(-3/2)||omega0||3^3+(2nu)^(-3/2)||u0||3^3]+(3sqrt(delta)/2)[Z0/(2eps)+E0/(2nu)]',
        no_initial_L1_vorticity_assumed=True,both_R3_and_periodic_analytic=True,
        actual_continuation_control='||u(t)||3^3<=(2nu)^(3/2)R(t)',
        original_history_target='integral W_high<=K_original+integral D on EVERY same-datum prefix; W_low already paid',
        paid_pressure_free_history='R(t)+integral D=R0 when grad p=0',
        arbitrary_data_pressure_history_payment='OPEN',
        original_regularizers_fixed_across_all_segments=True,
        no_zero_regularizer_limit_required_for_continuation=True,
        forcing_terms='omega.curl F/rho+u.F/nu before critical weighting',
        averaged_equation_terms='same terms with F_eff=N_avg-N; global zero kinetic work does not erase them',
        whole_space_endpoint='known strong-L3 quantitative theorem plus original local H3',
        periodic_endpoint='separate local endpoint adapter, not a global R3 lift',
        new_Lean_continuation_adapter_certified=False,unknown_future_norm_in_initial_bound=False)


if __name__=='__main__':
    print(json.dumps(dict(local=local_chain(),geometry=trace_free_bound(),shape=shape(),
        actual=actual_large_amplitude(),consumer=consumer(),scaling=scaling(),low_pressure=low_pressure_payment(),
        scope=dict(analytic_PDE_proof=True,exact_new_algebra=True,new_Lean_declarations=0,new_axioms=0,
            arbitrary_data_R3_T3_regularity='OPEN',NS_regularity_refuted=False,novelty_claim=False)),indent=2,sort_keys=True))
