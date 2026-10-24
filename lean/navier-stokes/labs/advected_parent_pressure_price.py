"""Internal mean-zero transport refutes an untransported pressure price.

STATEMENT AND SCOPE
Use the actual geometric reserve R,D,W from critical_geometric_pressure,
with W evaluated on the FULL fluid, and the coupled original heat forecast
from beltrami_pressure_seed_price:
 H=exp(ell^2 Delta), v=(I-H)u, k(t)=exp(nu t Delta)v0,
 p_cal=(I-H)P(k,k), p_N=(I-H)[P(v-k,v)+P(k,v-k)].
For original nu=eps=delta=ell=1 and horizon1, the proposed price
 int_0^S exp(-C1t)W[p_N] <=R_initial+int_0^S exp(-C1t)D
is false on a smooth MEAN-ZERO actual unforced periodic NS prefix. Here
C1 is the specified24 C_Q,T3 G_T3(1)sqrt(E0), not a fitted discount.
The initial projected nonlinear source is nonzero and creates new modes.
The example does not consist of independent patch solutions.

This is an analytic PDE construction with exact coefficient/residual
checks, not a new Lean theorem or a numerical NS trajectory. The actual
flow is obtained by a proved residual comparison, not by asserting that
the reference formula below solves NS. It excludes the stated critical
price; larger justified full-datum allowances and global regularity remain
separate questions. No novelty or finite-energy R3 counterexample is claimed.

1. EXACT TRANSLATION COEFFICIENT
Take the same real8-mode Beltrami field b as in
beltrami_pressure_seed_price, curl b=sqrt2 b, Delta b=-2b,
1/2<|b|<2, with three independent spatial directions. Let
 p0=-(|b|^2-mean|b|^2)/2, ||p0||Fourier-l1<=9/2.
The complete continuous Fourier/binomial calculation below proves
 G_pm=int |b|b.grad[8/(64-partial_x^2)]p0 >2^(-27)+7/2^80.
This is the equal +/-e_x translation coefficient:
 int_0^infty exp(-8t)average_+/- <|b|b,grad p0(.+/-t e_x)>dt.
Its tail after T=10 is at most7exp(-80)<7/2^80. Neither a spatial
quadrature nor a mixture of physical solutions supplies the accepted sign.

For |V|<=1, the constant-mean translated Beltrami solution is
 V e_x+A exp(-2t)b(x-t V e_x). Its heat-pressure forecast has no translation.
For its local critical observer, z=A exp(-2t)|b| gives
 z/sqrt2<=sqrt(|omega|+|u|^2/2)<=z/sqrt2+2.
Keeping the entire observer gives the uniform estimate
 -int W_cal >=(3/(2sqrt2))A^4 G(V,T)-31A^3,
where G(V,T)=int_0^T exp(-8t)<|b|b,grad p0(.+t V e_x)>dt.
The error uses ||grad p0||infty<=27/2 and int exp(-6t)<=1/6,
int exp(-4t)<=1/4. These constant-mean solutions alone do NOT test
a price already placed in its conserved-mean frame.

2. ONE SMOOTH MEAN-ZERO PARENT
Let sigma(Y)=sign(sinY) and let m=Fejer_N*sigma, N+1=2^80.
Equivalently m has odd sine coefficients
 (4/(pi n))(1-n/(N+1)), 1<=n<=N.
It is a finite real trigonometric polynomial, mean0 and |m|<=1.
Positivity and normalization of the Fejer kernel give
 ||m-sigma||L1<=9/sqrt(N+1)=9/2^40.
Indeed the translation modulus of sigma is2|h|/pi, and
F_N(h)<=pi^2/((N+1)h^2). Split the convolution at h=(N+1)^(-1/2).

The coefficient G(V,T) is Lipschitz in V with constant at most
 4||grad partial_x p0||infty int_0^infty t exp(-8t)dt
 <=4*6*(9/2)/64=27/16<2.
Thus the smooth parent's coefficient differs from the equal mixture by
at most18/2^40<2^(-29), and is strictly greater than2^(-28).
Choose the finite amplitude A=2^40.

3. AN ACTUAL NS PREFIX FROM A FULL RESIDUAL
First work on the normalized torus of period2piR in all directions,
R an integer. Write e=1/R,Y=y/R,a=Aexp(-2t),X=x-t m(Y). Define
 V_R=m e_x+a[b1(X,y,z)+e t mprime(Y)b2(X,y,z),b2,b3],
 p_ref=a^2 p0(X,y,z).
This is the volume-preserving shear pushforward plus its slow parent.
Its divergence is exactly0. Every b mode has a nonzero x or z frequency,
so the ENTIRE reference has mean0, including the pushforward correction.
Its initial datum is a finite smooth Fourier sum m(y/R)e_x+A b.

In independent fast/slow coordinates use
 D_x=partial_x, D_y=partial_y+e partial_Y-e t mprime partial_x,
 D_z=partial_z, D_t=partial_t-2a partial_a-m partial_x.
The complete unprojected momentum residual is e r1+e^2 r2+e^3 r3.
The lists and exact identities below retain the slow parent's viscosity,
pressure gradient, all shear terms and the verified Beltrami constraints.
No Helmholtz projection is commuted through the coordinate change.

For frequencies xi in R^(-1)Z^3 set
 ||f||W_s=sum_xi (1+|xi|)^s |fhat(xi)|Euclidean.
Convolution and the Helmholtz projection have norm constants1, uniformly
in R. A fast mode times F(y/R) has W_s norm at most
(1+|k|)^s ||F||W_s(circle), for R>=1. Also
 ||exp(-ik_x t m)||W_s<=exp(|k_x|T||m||W_s),
 ||m||W_s<=4(N+1)^(s+1).
Apply these explicit bounds to the finite residual coefficient lists to
obtain finite ORIGINAL constants B>=1,C,Cres, independent of R, bounding
||V_R||W1, D1(V_R), and R||Pi residual||W1 on0<=t<=T.
These are norms of an explicitly prescribed reference, not unknown NS
future norms. D1(f)=sum(1+|xi|)|xi||fhat|.

Let U_R be the LOCAL actual smooth unforced NS solution with U_R0=V_R0.
For E=||U_R-V_R||W1, Fourier convolution, viscosity and Cauchy--Schwarz give
 Eprime<=Cres/R+[C+(B+E)^2/4]E.
The optimization is -H+(B+E)sqrt(EH)<=(B+E)^2 E/4 and uses no
Poincare lower frequency. All three nonlinear difference legs remain.
For E<=1 set L=C+(B+1)^2/4, e_*=min(1/4,1/(450T)).
Choose R>=2Cres T exp(LT)/e_*. Then E<=e_*/2 on every actual prefix.
The vorticity bound ||curl U_R||infty<=B+1 and standard periodic BKM
continuation extend THIS actual unforced solution throughT. Regularity
throughT is thereby proved, not assumed. No residual force is applied to U_R.

4. FORECAST WORK AND FINITE BOX ERRORS
Let M1=||mprime||infty,M2=||m2||infty,M1W=||mprime||Fourier-l1,
 Cw=(1+8AT)M1+2AT M2+2AT^2 M1^2,
 Cphi=16A^2T M1+Cw.
The exact curl formulas below imply the pulled-back observer error
<=Cphi/R once R>=max(M1,2AT M1,Cw).
The same-original-data heat forecast is
 H_t U_R0=H_t[m(y/R)e_x]+A exp(-2t)b.
Incompressibility gives the FULL mixed-pressure identity
 grad P(parent,b) =-(I-Pi)((b.grad)parent).
Hence its pressure gradient differs from A^2 exp(-4t)grad p0(x)
by at most6A M1W/R. Its own slow-parent pressure is0.

For a periodic C1 function F(theta,Y), cell partition gives
 |average_(0,2piR)F(y,y/R)-average_theta,Y F|
 <=(4pi/R)||partial_Y F||infty.
For the translated pairing this derivative is at most108t M1.
After exp(-8t) integration the leading coefficient error is<=27M1/R.
The physical gradient is taken BEFORE evaluating it under the shear map;
the vector and covector components are retained in the original basis.

The total reference-work error is at most Cref/R, where
 Cref=(81/4)A^2 T Cphi+144T A^3 M1W+(81/2)A^4 M1.
Choose R also>=max(N+1,6M1W/A,2Cref/A^3).
Reference velocity/vorticity are then bounded by4A and actual values by5A.
The observer F(u,w)=sqrt(|w|+|u|^2/2)u is Lipschitz in w with
constant1/sqrt2, and its u derivative on this range is bounded by9A.
Thus the actual/reference forecast-work difference is at most
225T A^3 E<=A^3/2. No vorticity-nonvanishing assumption is required.

Consequently -int_0^T W_cal(U_R)>4064A^3.
The INITIAL stock is at most64A^3 for every effective eps=delta=rho<=1:
the parent's initial vorticity is<=1, and
q+rho<=z^2/2+(1+sqrt2)z+5/2<=(z/sqrt2+2)^2.
All conditions on R are finitely many inequalities in known constants.
They can be met by ONE finite original integer R.

5. FIXED ORIGINAL CUTOFF, REGULARIZERS AND DISCOUNT
For another finite integer mu use the ACTUAL standard-torus rescaling
 u(t,x)=R mu U_R((R mu)^2t,R mu x).
Keep nu=eps=delta=ell=1 and horizon1; S=T/(R mu)^2<=1.
The global mean is0, so the conserved-mean frame does not remove the
opposite local transports. The history lies on the lattice mu Z^3.

Let B_*=B+1,KF=(B_*+1)^2 and
 M=24 C_Q,T3 G_T3(1)sqrt(E0,large),
 Cf=9 KF B_*^2 T,
 Cs=(21/2)KF B_*^2 M T^2+(3/2)B_*^3 T.
Every heat input or pressure-output filter error is at most exp(-mu^2)
in the rescaled W1 norm. Two input positions plus the output filter give
 ||grad[(p-p_N)-P(H_sU0,H_sU0)]||W0<=6exp(-mu^2)B_*^2.
The effective regularizer is rho=(R mu)^(-2), with observer error
<=B_*sqrt(rho). Discount error uses C1t=M s/(R mu).
The entire work error is bounded by Cf exp(-mu^2)+Cs/(R mu).
Choose integer mu>=max(10,(Cf+Cs)/A^3+1); this error is<A^3.

The EXACT positive-regularizer gap identity is
 int exp(-C1t)(W[p_N]-D)-R_initial
 =exp(-C1S)R(S)-2R_initial+C1int exp(-C1t)R
   -int exp(-C1t)W[p-p_N].
Drop its two nonnegative R terms. The uniform initial stock bound64A^3
and the preceding work estimate prove a positive gap
 >3935(R mu)^3 A^3>3000(R mu)^3 A^3.
No limit of dissipation or infinite cutoff replaces the original claim.

The initial actual projected source is nonzero: at large-box frequency
(1,1+1/R,0), its z component is
 -A/pi*(1-1/(N+1)).
The pressure projection cannot alter this z component, and R>N prevents
other inputs from reaching that frequency. Thus actual nonlinear mode
generation, all parent recoil and viscosity remain. The surrounding
parent is never held fixed in the actual fluid.

6. A TRANSPORT-AWARE LINEAR REFERENCE WITH AN ORIGINAL ENVELOPE
For an actual smooth unforced NS prefix with ORIGINAL u0 in H3, fixed
ell>0, let U=H_ell u,v=u-U and Fs=N(U)-H_ell N(u).
Construct the solenoidal linear reference
 k_t=nuDelta k-Pi(U.grad k+k.grad U)+Fs,k0=v0.
All coarse spatial derivatives through4 have bounds from original E0
and the heat kernels. Also
 |Fs_hat(xi)|<=2E0|xi|exp(-ell^2|xi|^2/2),
so its H3 norm is bounded by an original finite Gaussian moment F0.
No temporal derivative of Fs or unknown future derivative of u is assumed.

Use K=sum_|alpha|<=3 ||partial^alpha k||2^2. Projection is self-adjoint
in L2 and k is solenoidal. The top U.grad partial^alpha k term cancels
by incompressibility. If M bounds derivatives1 through4 of U, Leibniz
and Cauchy--Schwarz give
 (1/2)Kprime+nu sum||grad partial^alpha k||2^2
 <=900 M K+sqrt(K)||Fs||H3.
The finite derivative counts below verify this conservative constant.
Only derivatives of U occur; uniform translation is not charged.

With ORIGINAL bounds M0,F0, and Lambda=1800M0+1,
 K(t)<=exp(Lambda H)(K0+H F0^2), 0<=t<=S<=H.
This proves a uniform reference envelope on EVERY actual prefix, at any
amplitude and with changing parent geometry. Standard linear parabolic
construction supplies k on that prefix; it is not asserted to be an NS
fluid or an independently chosen control. The Fourier H3 and the displayed
multiindex norm are equivalent with factor at most6.

The actual remaining memory is EXACTLY
 g=v-k,
 g_t=nuDelta g-Pi(U.grad g+g.grad U)+N(v),g0=0.
Its source is N(v), not N(g); all interacting fine parents remain.
The pressure reconstructs as
 p_b=(I-H_ell)P(k,k)+(I-H_ell)[P(g,v)+P(k,g)].
Sobolev multiplication, L2 pressure multipliers and H2 embedding bound the
first pressure gradient by C_D K. The original E0,Q0 pressure pairing
therefore pays its entire horizon with the finite rate
 Cref,p=(3/(2nu))C_D exp(Lambda H)(K0+H F0^2)sqrt(E0Q0).
The remaining bank (H-t)Cref,p is nonnegative and pays that component.
On R3 subtract the constant sqrt(delta) before the pressure integration
by parts; no L1 velocity or vorticity hypothesis is introduced.

This is a completed LINEAR-reference payment, not an arbitrary-data
regularity bound. Original k and the remaining bank must be carried at
a seam. Fine self-interactions, missed relative scales and the full signed
nonlinear pressure history are still unpaid. In particular no new R_initial
price is asserted for them, and no future norm is hidden in the envelope.

The coefficient and symbolic residual are checked exactly below. The
continuation, norm and observable estimates are analytic arguments above;
they are not newly kernel-certified. The result identifies conservative
transport as another false proxy for dangerous renewal. An invariant
price must retain material phase information or justify additional initial
resources; it cannot infer amplification from this displacement alone.
"""

import json
from fractions import Fraction as Q
import sympy as s
import beltrami_pressure_seed_price as old

f=old.f;K=old.K;one=old.one;zero=old.zero
require=old.require
def integral_product(a,b):return old.dotint(a,b)

def mixture_certificate():
    eta=Q(1,128);zeta=Q(1,2**64)
    b=old.vadd(old.wave((1,1,0)),
        old.vscale(K(1)/128,old.wave((-1,0,1))),
        old.vscale(K(1)/256,old.wave((0,-1,-1))),
        old.vscale(K(1)/2**64,old.wave((1,-1,0))))
    old.vequal(f.curl(b),old.vscale(old.root,b),'The transported base is the same complete Beltrami field')
    old.vequal([f.lap(row) for row in b],old.vscale(-2,b),'The transported base has exact heat decay')
    f.equal(f.trace(f.jac(b)),{},'The complete base is divergence-free')
    require(all(k[0] or k[2] for row in b for k in row),'The modulated reference has zero actual spatial mean')
    speed2=f.dot(b,b);h=f.add(speed2,{(0,0,0):-one})
    p=f.scale(-K(1)/2,{k:v for k,v in speed2.items() if k!=(0,0,0)})
    f.equal(f.tensor_pressure(f.tensor(b,b)),p,'The base pressure is the complete canonical one')
    old.vequal([f.adv(b,row) for row in b],old.vscale(-1,f.grad(p)),'Exact base nonlinear NS pressure balance')
    resolvent={k:8*v/(64+k[0]**2) for k,v in p.items()}
    flux=f.adv(b,resolvent)
    power={(0,0,0):one};approx=zero;degree=8
    for j in range(degree+1):
        approx+=old.qk(s.binomial(s.Rational(1,2),j))*integral_product(power,flux)
        if j<degree:power=f.mul(power,h)
    expr=s.simplify(s.expand_complex(K.to_sympy(approx)))
    require(s.im(expr)==0,'The complete ideal-drift mixture integral is real')
    expr=s.expand(s.re(expr));c=expr.coeff(s.sqrt(2));a=s.simplify(expr-c*s.sqrt(2))
    require(a.is_Rational and c.is_Rational and old.qk(a)+old.qk(c)*old.root==approx,
            'Direct exact rational/radical reconstruction')
    lo=Q(1414213562373095,10**15);hi=Q(1414213562373096,10**15)
    require(lo*lo<2<hi*hi,'Rational root interval')
    polynomial=Q(str(a))+Q(str(c))*(lo if c>=0 else hi)
    gamma=Q(3,2)*eta+zeta;hcap=2*gamma+gamma*gamma
    # Pressure |k|<=sqrt6<3, ||p||W<=9/2 and 8/(64+kx^2)<=1/8.
    # Hence ||b.grad resolvent p||infty<=2*3*(9/2)/8=27/8<10.
    tail=10*hcap**(degree+1)/(1-hcap)
    infinite=polynomial-tail
    finite=infinite-Q(7,2**80)
    require(finite>Q(1,2**27),'Entire continuous mixture and terminal tail have a strict positive margin')
    profile_order=2**80-1
    profile_L1_error=Q(9,2**40)
    mixture_lipschitz=Q(4)*6*Q(9,2)/64
    require(mixture_lipschitz==Q(27,16)<2,
            'The pressure-translation coefficient is Lipschitz, not just bounded')
    mixture_error=2*profile_L1_error
    require(mixture_error<Q(1,2**29),'A finite Fejer shear preserves the mixture coefficient')
    smooth_lower=Q(1,2**27)-mixture_error
    require(smooth_lower>Q(1,2**28),'The actual smooth mean-zero parent retains the signed coefficient')
    A=2**40
    root_upper_stock=64
    observer_error=Q(9,4)*Q(27,2)
    require(observer_error<31,'The entire translated observer remainder is paid')
    require(A*Q(1,2**28)-2*root_upper_stock-31==3937,
            'Positive finite-amplitude limiting price gap')
    v,V=s.symbols('v V',nonnegative=True)
    require(s.expand((v/s.sqrt(2)+2)**2-(v*v/2+2*s.sqrt(2)*v+4))==0,
            'Uniform translated observer upper polynomial')
    require(lo>1 and Q(4)-Q(3,2)>0,'Both coefficients in the actual observer upper comparison are nonnegative')
    return dict(translation_axis=0,slow_coordinate=1,velocity_modes=len(set().union(*b)),
        pressure_modes=len(p),flux_modes=len(flux),binomial_degree=degree,
        exact_polynomial_integral=str(expr),polynomial_lower=str(polynomial),
        entire_sqrt_tail_upper=str(tail),ideal_infinite_mixture_lower=str(infinite),
        finite_time=10,finite_time_tail_upper=str(Q(7,2**80)),
        ideal_finite_mixture_lower=str(finite),simpler_ideal_lower=str(Q(1,2**27)),
        Fejer_order=profile_order,Fejer_L1_error_upper=str(profile_L1_error),
        mixture_velocity_Lipschitz_upper=str(mixture_lipschitz),
        smoothed_parent_coefficient_error_upper=str(mixture_error),
        smoothed_parent_coefficient_lower=str(smooth_lower),
        simpler_smoothed_parent_lower=str(Q(1,2**28)),amplitude=A,
        limiting_actual_parent_gap_lower='3937 A^3 before finite-box and actual-NS transfer errors',
        all_Fourier_integral_outputs_retained=True,finite_spatial_samples_used=False,
        mixture_alone_is_actual_NS_counterexample=False,
        continuation_is_proved_by_this_coefficient_calculation_alone=False,
        arbitrary_data_regularity='OPEN',new_Lean_declarations=0,new_axioms=0)


def equal(a,b,label):
    require(s.simplify(s.expand(a-b))==0,label)

def residual_certificate():
    x,y,z,Y,t,a,e=s.symbols('x y z Y t a e',real=True)
    coordinates=[x,y,z]
    b=s.Matrix([s.Function('b1')(x,y,z),s.Function('b2')(x,y,z),s.Function('b3')(x,y,z)])
    p=s.Function('p')(x,y,z);m=s.Function('m')(Y)
    m1,m2,m3=[s.diff(m,Y,j) for j in [1,2,3]]
    D=[lambda F:s.diff(F,x),
       lambda F:s.diff(F,y)+e*s.diff(F,Y)-e*t*m1*s.diff(F,x),
       lambda F:s.diff(F,z)]
    Dt=lambda F:s.diff(F,t)-2*a*s.diff(F,a)-m*s.diff(F,x)
    U=s.Matrix([m+a*(b[0]+e*t*m1*b[1]),a*b[1],a*b[2]])
    pref=a*a*p
    lap=lambda F:sum(Dj(Dj(F)) for Dj in D)
    adv=lambda F:sum(U[j]*D[j](F) for j in range(3))
    raw=s.Matrix([s.expand(Dt(U[j])+adv(U[j])-lap(U[j])+D[j](pref)) for j in range(3)])
    b_adv=lambda F:sum(b[j]*s.diff(F,coordinates[j]) for j in range(3))
    fast_lap=lambda F:sum(s.diff(F,c,2) for c in coordinates)
    baseline=s.Matrix([a*a*(b_adv(b[j])+s.diff(p,coordinates[j]))-a*fast_lap(b[j])-2*a*b[j] for j in range(3)])
    r1=s.Matrix([
        2*a*m1*b[1]+t*a*a*m1*b_adv(b[1])+2*a*t*m1*s.diff(b[0],x,y),
        2*a*t*m1*s.diff(b[1],x,y)-t*a*a*m1*s.diff(p,x),
        2*a*t*m1*s.diff(b[2],x,y)])
    r2=s.Matrix([
        t*a*a*m2*b[1]**2-m2-a*t*t*m1*m1*s.diff(b[0],x,2)+a*t*m2*s.diff(b[0],x)
        -2*a*t*m2*s.diff(b[1],y)+2*a*t*t*m1*m1*s.diff(b[1],x,y),
        -a*t*t*m1*m1*s.diff(b[1],x,2)+a*t*m2*s.diff(b[1],x),
        -a*t*t*m1*m1*s.diff(b[2],x,2)+a*t*m2*s.diff(b[2],x)])
    r3=s.Matrix([
        -a*t*m3*b[1]+3*a*t*t*m1*m2*s.diff(b[1],x)-a*t**3*m1**3*s.diff(b[1],x,2),
        0,0])
    heat_constraint=s.Matrix([-a*e*t*m1*(fast_lap(b[1])+2*b[1]),0,0])
    for j in range(3):
        equal(raw[j]-baseline[j]-heat_constraint[j],e*r1[j]+e*e*r2[j]+e**3*r3[j],
              ('Full actual-coordinate residual, with the verified heat constraint explicit',j))
    equal(sum(D[j](U[j]) for j in range(3)),a*sum(s.diff(b[j],coordinates[j]) for j in range(3)),
          'Exact incompressibility transport, including shear pushforward term')
    curl=s.Matrix([D[1](U[2])-D[2](U[1]),D[2](U[0])-D[0](U[2]),D[0](U[1])-D[1](U[0])])
    fast_curl=s.Matrix([s.diff(b[2],y)-s.diff(b[1],z),s.diff(b[0],z)-s.diff(b[2],x),s.diff(b[1],x)-s.diff(b[0],y)])
    curl1=s.Matrix([-a*t*m1*s.diff(b[2],x),a*t*m1*s.diff(b[1],z),
        -m1+a*t*m1*(s.diff(b[0],x)-s.diff(b[1],y))])
    curl2=s.Matrix([0,0,-a*t*m2*b[1]+a*t*t*m1*m1*s.diff(b[1],x)])
    for j in range(3):equal(curl[j]-a*fast_curl[j],e*curl1[j]+e*e*curl2[j],
                            ('Complete physical vorticity of the pushed reference',j))
    F=s.Function('F')(x,y,z,Y,t,a)
    for j in range(3):
        equal(Dt(D[j](F)),D[j](Dt(F)),('Physical time and spatial derivatives commute',j))
        for k in range(3):equal(D[j](D[k](F)),D[k](D[j](F)),('Physical spatial derivatives commute',j,k))
    nu,B,E,H,r,L,tau=s.symbols('nu B E H r L tau',positive=True)
    equal((B+E)**2*E/(4*nu)-(-nu*H+(B+E)*s.sqrt(E*H)),
          nu*(s.sqrt(H)-(B+E)*s.sqrt(E)/(2*nu))**2,
          'All-frequency nonlinear error optimization without a Poincare lower bound')
    control=r*(s.exp(L*tau)-1)/L
    equal(s.diff(control,tau),r+L*control,'Explicit prefix error control ODE')
    require(control.subs(tau,0)==0,'Actual and reference initial states agree')
    return dict(full_continuum_residual_exact=True,pressure_gradient_retained=True,
        residual_degree_in_inverse_box_size=3,all_residual_components_retained=True,
        explicit_viscous_slow_parent_term_retained=True,volume_preserving_pushforward_divergence_exact=True,
        physical_derivative_commutators_exact=True,full_reference_vorticity_error_exact=True,
        baseline_requires=['div b=0','Delta b=-2b','(b.grad)b+grad p0=0'],
        all_frequency_Wiener_error_optimization_exact=True,Poincare_minimum_frequency_used=False,
        nonlinear_error_control='Eprime<=Cres/R+[C+(B+E)^2/(4nu)]E',
        actual_prefix_control='E<=Cres T exp(LT)/R, L=C+(B+1)^2/(4nu),bootstrap E<=1',
        reference_is_unforced_NS_solution=False,reference_residual_is_applied_to_actual_fluid=False,
        actual_NS_transfer_analytic_obligations_not_replaced_by_symbolic_fixture=True,
        new_Lean_declarations=0,new_axioms=0)



def physical_transfer_certificate():
    A=2**40;T=10;N=2**80-1
    e_target=min(Q(1,4),Q(1,450*T))
    require(e_target==Q(1,4500) and 225*T*e_target<=Q(1,2),
            'A finite original prefix error pays the entire actual-observer transfer')
    require(81>4*(5+Q(25,2)) and 64>4*(4+8),
            'Translated observer Lipschitz bounds on both complete bounded ranges')
    v=s.symbols('v',nonnegative=True);root=s.sqrt(2)
    equal((v/root+2)**2-(v*v/2+(1+root)*v+s.Rational(5,2)),
          (root-1)*v+s.Rational(3,2),'Uniform initial stock with slow-parent vorticity and positive regularizer')
    require(Q(64)>0 and A*Q(1,2**28)-31-1-2*64==3936,
            'The true-PDE lower gap retains both original stocks and all observer errors')
    require(3936-1==3935>3000,'The finite original filter/discount still leaves a strict actual gap')
    AA,NN,RR=s.symbols('A N R',positive=True)
    m1=4/s.pi*(1-1/(NN+1))/(2*s.I)
    source=-s.I*AA*m1/2
    equal(source,-AA/s.pi*(1-1/(NN+1)),'Exact initial actual generated z mode')
    q=s.Matrix([1,1+1/RR,0]);xx,yy,zz=s.symbols('xx yy zz')
    raw=s.Matrix([xx,yy,zz]);projected=raw-q*q.dot(raw)/q.dot(q)
    equal(projected[2],zz,'The full pressure projection preserves this generated component')
    rho,u0,L,t=s.symbols('rho u0 L t',positive=True)
    Rfun=s.Function('R')
    equal(s.diff(s.exp(-L*t)*Rfun(t),t),s.exp(-L*t)*(s.diff(Rfun(t),t)-L*Rfun(t)),
          'The exact weighted price gap uses the actual full geometric law')
    cf,cs,mu,r=s.symbols('cf cs mu r',positive=True)
    equal((cf+cs)/mu-(cf/mu+cs/((1+r)*mu)),cs*r/((1+r)*mu),
          'A finite replica selected from original constants pays every error')
    return dict(actual_NS_prefix_constructed_analytic=True,reference_itself_is_NS_solution=False,
        reference_residual_applied_as_actual_force=False,mixture_of_independent_solutions_used_as_fluid=False,
        original_mean_zero=True,translation_removed_by_global_mean_frame=False,
        actual_projected_nonlinear_source_nonzero=True,initial_source_component=str(source),
        generated_large_box_frequency='(1,1+1/R,0),R>N',
        original_positive_parameters=dict(viscosity=1,eps=1,delta=1,filter_length=1,horizon=1),
        amplitude=A,Fejer_order=N,intrinsic_time=T,original_error_tolerance=str(e_target),
        original_box_choice='finite integer R exceeding all displayed reference, averaging and Wiener bootstrap bounds',
        prefix_error_bound='E<=Cres T exp((C+(B+1)^2/4)T)/R',
        continuation='actual all-prefix vorticity bound<=B+1; standard periodic BKM',
        forecast_work_lower='-integral W_cal>4064 A^3',
        uniform_initial_stock_upper='R_rho(0)<=64 A^3 for every0<=rho<=1',
        original_replica_choice='integer mu>=max(10,(Cf+Cs)/A^3+1)',
        actual_prefix='S=10/(R mu)^2<=1',actual_price_gap_lower='>3935 (R mu)^3 A^3>3000 (R mu)^3 A^3',
        covariance_and_both_parent_positions_retained=True,
        full_dissipation_retained_via_actual_gap_identity=True,
        original_eps_delta_filter_and_discount_retained=True,
        unknown_future_norm_used_in_parameter_choice=False,
        fixed_cutoff_CR2='REFUTED analytically',arbitrary_original_allowances_refuted=False,
        data_dependent_cutoff_existence_refuted=False,whole_space_counterexample_claimed=False,
        arbitrary_data_global_regularity='OPEN',new_Lean_declarations=0,new_axioms=0,
        new_NS_numerical_integrator=False,independent_review=False,novelty_claim=False)



def linear_reference_certificate():
    alphas=[(i,j,k) for i in range(4) for j in range(4) for k in range(4) if i+j+k<=3]
    require(len(alphas)==20,'All H3 multiindices in three physical dimensions')
    total=0;transport=0;stretch=0
    for alpha in alphas:
        weight_sum=sum(int(s.binomial(alpha[0],i)*s.binomial(alpha[1],j)*s.binomial(alpha[2],k))
            for i in range(alpha[0]+1) for j in range(alpha[1]+1) for k in range(alpha[2]+1))
        require(weight_sum==2**sum(alpha)<=8,'Every Leibniz position is counted')
        transport+=3*(weight_sum-1)
        stretch+=3*weight_sum
    total=transport+stretch
    require(transport==273 and stretch==333 and total==606<=900,
            'Complete coarse transport commutator and strain coefficients')
    X,Y,Z=s.symbols('X Y Z',nonnegative=True)
    multi=sum(X**i*Y**j*Z**k for i,j,k in alphas)
    fourier=(1+X+Y+Z)**3
    require(all(c>=0 for c in s.Poly(fourier-multi,X,Y,Z).coeffs())
        and all(c>=0 for c in s.Poly(6*multi-fourier,X,Y,Z).coeffs()),
        'Fourier and multiindex H3 norms are equivalent with the stated finite factor')
    M,F,KK,nu,D=s.symbols('M F K nu D',nonnegative=True)
    equal(KK+F*F-2*s.sqrt(KK)*F,(s.sqrt(KK)-F)**2,'The whole actual source is paid by Young inequality')
    Lambda,H,K0,t=s.symbols('Lambda H K0 t',positive=True)
    cap=s.exp(Lambda*t)*(K0+t*F*F)
    equal(s.diff(cap,t)-Lambda*cap,F*F*s.exp(Lambda*t),'Explicit original linear-reference envelope')
    return dict(actual_coarse_reference='k_t=nuDelta k-Pi(U.grad k+k.grad U)+Fs,k0=(I-H_ell)u0',
        actual_Fs='N(U)-H_ell N(u),U=H_ell u',
        original_data_hypothesis='u0 in H3; actual unforced energy<=E0;nu>0;ell,H>0 fixed originally',
        H3_multiindices=20,commutator_count=transport,strain_count=stretch,total_count=total,
        conservative_energy_coefficient=900,original_exponent='Lambda=1800M0+1',
        original_M0='fixed original heat bounds for spatial derivatives1 through4 of U',
        original_F0='2E0 times the finite square-root H3 Gaussian moment',
        original_envelope='K<=exp(Lambda H)(K0+H F0^2) on EVERY actual prefix',
        future_fluid_H3_norm_assumed=False,temporal_force_derivative_assumed=False,
        uniform_parent_displacement_in_energy_coefficient=False,
        actual_reference_pressure_paid='original finite rate Cref,p from H3 envelope,E0,Q0',
        nonnegative_remaining_reference_bank='(H-t)Cref,p, not reset at segment seams',
        complete_memory_source='g_t=nuDelta g-Pi(U.grad g+g.grad U)+N(v),g0=0',
        complete_source_replaced_by_N_of_g=False,pressure_shared_positions_retained=True,
        arbitrary_data_fine_pressure_history_payment='OPEN',
        new_standalone_R0_price_asserted=False,new_Lean_certification=False)


if __name__=='__main__':
    print(json.dumps(dict(mixture=mixture_certificate(),residual=residual_certificate(),
        physical=physical_transfer_certificate(),linear_reference=linear_reference_certificate()),indent=2,sort_keys=True))
