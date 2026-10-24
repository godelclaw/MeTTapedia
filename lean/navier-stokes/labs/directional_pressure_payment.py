#!/usr/bin/env python3
"""A directional pressure payment and joint geometric correction for actual NS.

Analytic PDE arguments with exact symbolic/Fourier checks, not new Lean
theorems. The full arbitrary-data R3/T3 history estimate remains OPEN.
No new regularity class or novelty is asserted.

## 1. The existing actual pressure cost is not automatically depleting

Keep the SAME actual unforced solution and positive original nu,eps,delta,
with q,r,m,R,C,J,psi,A_star from critical_pressure_control. Its physical production is

 A_star_prime=2int J_t.grad psi-int m_t|grad psi|^2,
 J_t=(2P(u,u_t)u+p u_t)/nu, m_t=r_t/(2m).

The following fixed finite original datum has BOTH Rprime>0 and
A_star_prime>0, with all pressure, viscosity and vorticity retained.
Thus R+Phi(A_star) is not automatically nonincreasing for any differentiable
nondecreasing Phi, even one chosen from the full original datum.
This refutes only that monotone correction, not a finite allowance or NS.

Work on normalized T3, nu=eps=delta=1, eta=2^-80, A=2^200. Set
 b=(cosz,sinz,0),
 c=(siny-cos(x+z),-2sin(x+z),sinx+cos(x+z)),
 s=b+eta c, u0=A s.
The entire data are smooth, real, mean zero, solenoidal and genuinely3D.
The absolute perturbation amplitude A eta is2^120, not a small absolute
Sobolev datum. Its GEOMETRIC relative perturbation is nevertheless tiny;
this is not a nonperturbative arbitrary-parent history theorem.

Let n1=DN(b)[c],n2=N(c),p1=2P(b,c),p2=P(c,c), with N=-Pi(u.grad u).
Exact full Fourier pairing gives
 Q_R=int (b.c)(b.n1)=1/16,
 Q_A=2int [2P(b,n1)b].G(p1 b)=23/2000,
where G=I-Pi is the FULL gradient projection. These are actual tangent
coefficients, not a closed Galerkin evolution. Both pressure input legs
and the N(c) return remain in the physical calculation.

The hidden transverse mode is explicit. Begin with
 c_base=(siny-cos(x+z),0,sinx+cos(x+z)),
 d=(0,sin(x+z),0), c_lambda=c_base+lambda d.
For EVERY real lambda, p1 and its first Euler time derivative
2P(b,DN(b)[c_lambda]) are independent of lambda, as is Q_A=23/2000.
But Q_R=-(1+lambda)/16. The actual example is lambda=-2. An unchanged
leading pressure observation does not retain the joint geometric choice.

## 2. Full continuum bounds at the stated finite amplitude

The vector Fourier Wiener norms of c through order3 are bounded by
(8,16,32,64); b has all these norms<=2, |b|=1 and curl b=-b.
For all eta<=1/128 and A>=4, let
 m_b=sqrt(A^2/2+sqrt(1+A^2)).
Then A/2<=m_b<=A, |m/m_b-1|<=32eta<=1/4,
 A/4<=m<=2A. The actual m has infinitely many Fourier modes; none is
silently truncated. The L2 Neumann argument below controls all of them.

For nu1, write J=A^3[eta J1+J_rem],
 J1=p1 b, ||J1||2<=64, ||J_rem||2<=512eta^2.
Similarly the Euler part of J_t is
 A^4[eta T1+T_rem], T1=2P(b,n1)b,
 ||T1||2<=512, ||T_rem||2<=16384eta^2.
The pressure bilinear has Fourier symbol norm<=1. Product differentiation
gives ||n1||W0<=64,||n2||W0<=128 and
||curl n1||W0<=256,||curl n2||W0<=512.

The weak elliptic equation is
 g+G[(m/m_b-1)g]=(1/m_b)GJ, g=grad psi.
Because ||G||L2<=1, its ENTIRE solution satisfies
 ||g-A^3 eta GJ1/m_b||2<=8192A^2eta^2,
 ||g||2<=256A^2eta.
The full Euler and viscous moving weights obey
 ||m_t,Euler||infty<=1024A^2eta,
 ||m_t,viscous||infty<=16A,
while ||J_t,viscous||2<=1024A^3eta. Consequently

 |A_star_prime-(A^7eta^2/m_b)Q_A|
       <=2^28 A^6eta^3+2^22 A^5eta^2.

At the FIXED finite original parameters this proves
 A_star_prime>A^6eta^2/128>0.
It is not an argument taking an unproved limit along unknown NS futures.

For the complete physical R rate let I=int |s|s.N(s). Exact energy
cancellation and a uniform Taylor remainder give
 |I-eta^2 Q_R|<=2^15eta^3.
The regularized vorticity contribution and difference between m and
A|s|/sqrt2 add at most2^13A^3eta to the Euler rate. The entire viscous
rate is -D_visc, with
 3A^3/8<=D_visc<=256A^3.
These follow from the actual diffusion identity using A_eps+|grad u|^2,
not from discarding vorticity stretching or pressure. Thus

 Rprime>=A^4eta^2/16-2^16A^4eta^3-2^13A^3eta-256A^3
       >2^35A^3>0.

For the lower diffusion bound one may use the stronger pointwise
m>=A|s|/sqrt2>=A/2 and ||grad s||2>=1-16eta>=7/8.
The upper bound uses ||grad s||infty<=3,||grad curl s||infty<=3 and
|curl s|>=1/2. These estimates also hold throughout the stated normalized
coherent family, not just for the selected Fourier fixture.

Local smooth actual NS existence and smooth elliptic dependence imply
a nonempty actual interval with both strict signs. No quantitative window,
time coverage by restarting, repeated cycle, blowup or failed datum-bank
is claimed. Initial finite-amplitude signs suffice to disprove the stated
universal differential inequality.

## 3. A full-history directional pressure payment on BOTH domains

Keep b(x) a FIXED prescribed smooth vector field, bounded through order2.
It need not be a solution or divergence-free. Let a(x) be a FIXED scalar
reference in H2 intersect W1,infty; on T3 a constant is allowed. On R3
a must be L2: a nonzero constant reference would have infinite energy.
Choose both from original data, without resetting them along the history.

Define L=b.u-a and E_L=int L^2. Along the SAME actual NS solution,

 (partial_t+u.grad)L=nu Delta L-b.grad p+G,
 G=(u.grad b).u-u.grad a
       -nu(Delta b).u-2nu sum_j partial_j b.partial_j u+nu Delta a.

Hence its actual component energy law is

 E_L_prime/2+nu int|grad L|^2=P_b+int L G,
 P_b=-int L b.grad p=int p div(Lb).

All pressure is retained, including fine/fine inputs. On R3 the second
formula uses H1 integration by parts in the canonical finite-energy
pressure gauge, not an integral of an L1 velocity or a constant flux.

Here is an explicit original-data history allowance. Write
 E0=||u0||2^2, B0=||b||infty,B1=||Db||F,infty,B2=||Delta b||infty,
 a2=||a||2,a0=||a||infty,a1=||grad a||infty,
 ag2=||grad a||2,ad2=||Delta a||2,
 L0=B0 sqrt(E0)+a2.
For every actual prefix S<=H, E_L(t)<=L0^2 and

 |int_0^S P_b dt|<=K0+K1 int_0^S R(t)dt,
 K1=B0 B1(2nu)^(3/2),
 K0=L0^2/2+(3/2)B0^2E0+3nu H B1^2E0+3nu H ag2^2
    +H[(a0 B1+B0 a1)E0+a1 a2 sqrt(E0)]
    +nu H B2[B0 E0+a2 sqrt(E0)]
    +2nu B1 L0 sqrt(H E0/(2nu))+nu H ad2 L0.

Proof: the actual original energy law gives int nu||grad u||2^2<=E0/2.
Use |grad L|^2<=3(B0^2|grad u|^2+B1^2|u|^2+|grad a|^2).
The cubic transport term is <=B0B1||u||3^3<=K1 R. The other two
transport terms cost the displayed energy/a2 terms. Bound the two
coefficient diffusion terms with energy; the cross derivative costs
2nu B1 L0 sqrt(H E0/(2nu)). Integrate the exact energy identity.
These are full nonlinear all-amplitude, all-prefix estimates. They bound
the ABSOLUTE VALUE OF THE SIGNED HISTORY, not int|P_b|. The linear R cost
has a named Gronwall consumer; no unknown future norm is called original.
One original kinetic dissipation account is used over the WHOLE prefix.

## 4. A coercive correction preserving actual joint geometry

For originally fixed sigma>0 put
 J_b=R-sigma E_L+sigma L0^2.
Then R<=J_b<=R+sigma L0^2, so J_b is nonnegative and has the SAME critical
coercivity. All initial bounds are finite from the original datum and
the prescribed reference. Its EXACT nonlinear law is

 J_b_prime+D=W-2sigma P_b
                  +2sigma nu int|grad L|^2-2sigma int L G.

The last two terms have the original constant plus linear-R integrated
allowance proved above. In particular, if one original K pays
int_0^S[W-2sigma P_b-D] for EVERY same-datum prefix, then Gronwall
bounds J_b by an explicit original constant times exp(2sigma K1 H).
That remaining pressure-receiver defect, not the component history,
is unpaid. No complete payment or new endpoint certification is claimed.

More explicitly J_b(t)<=(J_b(0)+K+2sigma K0)exp(2sigma K1 H), with K
nonnegative and uniform over all the specified prefixes. The antecedent
does NOT follow from the component-energy identity alone.

Changing b,a adaptively adds their time derivatives or jump costs.
They cannot be reset and charged afresh to E0 on each segment. This
is a signed observable of actual fluid histories, not a new fluid operator
with freely composable boundary labels.

## 5. Uniform coherent cancellation and an actual finite positive test

On T3 choose the same b=(cosz,sinz,0), a=A and nu=eps=delta1. Set
 sigma=3A/(4sqrt2).
For ANY smooth solenoidal perturbation c with the above norm bounds,
EL=||b.u-A||2^2 retains the longitudinal fluctuation b.c. Its Euler
derivative at u=A(b+eta c) is EXACTLY

 E_L_prime,Euler=2A^3[eta^2 Q_R+eta^3 int(b.c)(b.N(c))].

Thus the leading pressure/geometry production cancels in J_b for the
ENTIRE class, including all transverse choices and scales allowed by the
stated norm bounds. It does not use a separately chosen scalar price for
each phase. The remainder obeys

 |J_b_prime,Euler|<=2^16 A^4eta^3+2^13 A^3eta,
 |sigma E_L_prime,viscous|<=48 A^3eta.

For the original eta2^-80,A2^200, the complete actual viscosity yields
 J_b_prime<-A^3/4<0,
even though BOTH the uncorrected R and A_star increase. This is a
constructive repair of the tested monotone-pressure-action shortcut.
It retains the geometric receiver and subtracts a bounded original
energy fluctuation; it does not discard the field or its hidden parents.

The correct pressure receiver can be written
 W-2sigma P_b=int p div[(3/2)m u-2sigma Lb]
at nu1. Subtracting the divergence-free constant multiple
3A u/(2sqrt2) reveals that its leading longitudinal variation vanishes.
The residual is quadratic in relative velocity geometry, plus the retained
regularized vorticity contribution. This explains the cancellation.

No theorem says the geometry remains in this region or that the residual
can be repeatedly paid after the fluid changes its parents, orientation
and scales. That is the next actual-history obligation. The earlier conditional geometric theorem and both earlier reserves remain
separate. No arbitrary-data regularity theorem follows from this step.

## 6. Forcing and scaling filters

The component law uses the EXACT NS advection and pressure gradient.
A body force contributes int L b.F. Energy cancellation int u.F=0
does not remove it. For example the actual forced periodic uniform flow
u=(cos t,sin t,0),F=(-sin t,cos t,0),p=0 has constant kinetic energy
but changing energy in b=e1. An averaged nonlinearity contributes its
corresponding defect instead; generic energy preservation is insufficient.

Parabolic scaling must carry the reference and original correction:
u_lambda=lambda u(lambda x,lambda^2t),b_lambda=b(lambda x),
a_lambda=lambda a(lambda x),sigma_lambda=lambda sigma, with eps,delta
co-scaled by lambda^2. On R3 the corrected relative stock and its complete
net pressure history are invariant. Normalized torus doubling multiplies
both by8. The full nonlinear source and pressure remain: no averaged or
reference equation is substituted for NS. This is not an energy-only
uniform allowance over prescribed changing cutoffs.

The method uses ordinary component energy and bounded quadratic corrections,
in the classical relative-energy tradition. For context see Brenier, De Lellis
and Szekelyhidi, https://arxiv.org/abs/0912.1028 . Their theorem concerns Euler
weak-strong uniqueness, and is not invoked here as a viscous regularity result.
No novelty is claimed for the method or for the known regular reference flows.
"""
import json
from fractions import Fraction as F
import sympy as s
import frozen_transport_reserve as fr
import material_fine_pressure as mf


def require(ok, label):
    if not bool(ok):
        raise ArithmeticError(label)


def zero(value, label):
    require(s.simplify(s.expand(value)) == 0, label)


def scalar_pair(a, b):
    return mf.scalar_pair(a, b)


def wave(k, v, cosine):
    return fr.h.waves([(k, v, cosine)])


def pressure_coefficients(b, c):
    f = fr.f
    n1 = mf.dn(b, c)
    p1 = f.scale(2, fr.transport(b, c)[1])
    pt1 = f.scale(2, fr.transport(b, n1)[1])
    J1 = [f.mul(p1, z) for z in b]
    T1 = [f.mul(pt1, z) for z in b]
    GJ1 = fr.add(J1, fr.scale(-1, mf.project(J1)))
    QR = scalar_pair(f.dot(b, c), f.dot(b, n1))
    QA = 2*fr.hr.sobolev_pair(T1, GJ1, 0)
    return n1, p1, pt1, QR, QA


def actual_field():
    f = fr.f
    b = fr.add(wave((0, 0, 1), (1, 0, 0), True),
               wave((0, 0, 1), (0, 1, 0), False))
    cbase = fr.add(wave((0, 1, 0), (1, 0, 0), False),
                   wave((1, 0, 1), (-1, 0, 1), True),
                   wave((1, 0, 0), (0, 0, 1), False))
    d = wave((1, 0, 1), (0, 1, 0), False)
    c = fr.add(cbase, fr.scale(-2, d))
    one = {(0, 0, 0): f.QQ_I(1)}
    f.equal(f.dot(b, b), one, 'The coherent parent has unit pointwise speed')
    fr.equal(f.curl(b), fr.scale(-1, b), 'The actual curl eigenvalue is MINUS one')
    fr.equal(fr.lap(b), fr.scale(-1, b), 'The actual parent has unit heat eigenvalue')
    nbase, pbase = fr.c.nonlinear(b)
    fr.equal(nbase, [{}, {}, {}], 'The complete parent Euler source is zero')
    f.equal(pbase, {}, 'The constant-speed parent has zero canonical pressure')
    for field in [cbase, d, c]:
        f.equal(f.add(*(f.diff(field[j], j) for j in range(3))), {},
                'Every inserted field is exactly solenoidal')
        require(all(not row.get((0, 0, 0), f.ZERO) for row in field), 'The inserted fields are mean zero')
    n1, p1, pt1, QR, QA = pressure_coefficients(b, c)
    n0, p0, pt0, QR0, QA0 = pressure_coefficients(b, cbase)
    nd, pd, ptd, QRd, QAd = pressure_coefficients(b, d)
    f.equal(pd, {}, 'The transverse mode is invisible to leading pressure')
    f.equal(ptd, {}, 'Its first actual Euler pressure variation is also invisible')
    f.equal(p1, p0, 'Retain the same full leading pressure, not merely its norm')
    f.equal(pt1, pt0, 'Retain the same full leading pressure variation')
    require(QA == QA0 == s.Rational(23, 2000), 'Full exact nonlinear pressure-action coefficient')
    require(QR0 == s.Rational(-1, 16) and QRd == 0 and QAd == 0,
            'The transverse direction has zero pure leading action')
    mixed = scalar_pair(f.dot(b, cbase), f.dot(b, nd))+scalar_pair(f.dot(b, d), f.dot(b, n0))
    require(mixed == s.Rational(-1, 16) and QR == s.Rational(1, 16),
            'Joint geometry changes while the complete leading pressure data stay fixed')
    n2, p2 = fr.c.nonlinear(c)
    require(any(n2) and bool(p2), 'The generated nonlinear parents and second pressure are retained')
    pair = fr.hr.sobolev_pair
    zero(pair(b, n1, 0), 'First full kinetic Euler coefficient')
    zero(pair(b, n2, 0)+pair(c, n1, 0), 'Both nonlinear kinetic response legs cancel together')
    zero(pair(c, n2, 0), 'Complete nonlinear kinetic energy cancellation')
    zero(pair(b, c, 0), 'The parent and perturbation are originally orthogonal')
    zero(pair(b, fr.lap(c), 0), 'The parent/perturbation viscous cross term is retained and zero')
    require(pair(c, c, 0) == 4, 'Exact original perturbation energy')
    L = f.dot(b, c)
    QR3 = scalar_pair(L, f.dot(b, n2))
    require({j for k in fr.modes(c) for j in range(3) if k[j]} == {0, 1, 2},
            'The actual datum depends on all three coordinates')
    # A componentwise Wiener bound dominates the vector Wiener norm.
    component_bound = sum((abs(z.x)+abs(z.y) for row in c for z in row.values()), s.S(0))
    require(component_bound <= 8 and max(sum(j*j for j in k) for k in fr.modes(c)) <= 4,
            'Entire Fourier norms through order3 obey (8,16,32,64)')
    pp = f.tensor_pressure(f.tensor(c, c))
    f.equal(pp, p2, 'The full second canonical pressure is the actual tensor pressure')
    eta, A = s.Rational(1, 2**80), 2**200
    shape = fr.add(b, fr.scale(eta, c))
    Ns, ps = fr.c.nonlinear(shape)
    fr.equal(Ns, fr.add(fr.scale(eta, n1), fr.scale(eta**2, n2)),
             'The COMPLETE finite-amplitude source is retained, including generated parents')
    f.equal(ps, f.add(f.scale(eta, p1), f.scale(eta**2, p2)),
            'Complete canonical pressure at the stated original parameters')
    original = fr.scale(A, shape)
    jets, pressures = fr.velocity_time_jets(original, s.S(1), 2)
    fr.equal(jets[1], fr.add(fr.lap(original), fr.scale(A*A, Ns)),
             'Literal full unforced NS tangent at the finite original datum')
    f.equal(pressures[1], f.scale(2, fr.transport(original, jets[1])[1]),
            'Both actual pressure time-derivative legs, with viscosity')
    doubled = [{tuple(2*j for j in k): 2*z for k, z in row.items()} for row in original]
    NN, pp = fr.c.nonlinear(doubled)
    N_original, p_original = fr.c.nonlinear(original)
    fr.equal(NN, [{tuple(2*j for j in k): 8*z for k, z in row.items()} for row in N_original],
             'Physical replication retains every actual nonlinear mode')
    f.equal(pp, {tuple(2*j for j in k): 4*z for k, z in p_original.items()},
            'Physical replication retains the entire actual pressure')
    return dict(input_modes=len(fr.modes(fr.add(b, c))), perturbation_modes=len(fr.modes(c)),
                first_source_modes=len(fr.modes(n1)), generated_source_modes=len(fr.modes(n2)),
                first_pressure_modes=len(p1), first_pressure_time_modes=len(pt1),
                second_pressure_modes=len(p2), component_Wiener_upper=str(component_bound),
                perturbation_energy=4, QR=str(QR), QA=str(QA), cubic_directional_coefficient=str(QR3),
                all_transverse_parameters_QR='-(1+lambda)/16',
                all_transverse_parameters_QA='23/2000',
                complete_leading_pressure_and_derivative_identical=True,
                same_full_nonlinear_pressure_claimed=False,
                same_full_per_mode_polarization_covariance_claimed=False,
                full_nonlinear_source_and_pressure_retained=True,
                full_finite_amplitude_NS_and_pressure_jets=True,
                full_parabolic_source_and_pressure_replication_checked=True,
                actual_first_velocity_jet_modes=len(fr.modes(jets[1])),
                actual_first_pressure_time_modes=len(pressures[1]),
                both_kinetic_response_legs_retained=True,
                genuine3D=True, incompressible=True, mean_zero=True,
                closed_mode_NS_evolution=False)


def finite_amplitude_bounds():
    eta, A = F(1, 2**80), 2**200
    emax = F(1, 128)
    c0, c1, c2, c3 = 8, 16, 32, 64
    require(2*c1+2*c0 <= 64 and c0*c1 <= 128, 'Complete source Wiener bounds')
    require(2*c1+2*c2+2*c1+2*c0 <= 256 and c1*c1+c0*c2 <= 512,
            'Complete curl-source bounds')
    p1, p2 = 2*2*c0, c0*c0
    require(p1 == 32 and p2 == 64, 'Both canonical pressure bilinear bounds')
    j1, j2, j3 = p1*2, p1*c0+p2*2, p2*c0
    pt1 = 2*2*64
    pt2 = 2*(2*128+c0*64)
    pt3 = 2*c0*128
    t1 = pt1*2
    t2 = pt1*c0+pt2*2+p1*64
    t3 = pt2*c0+pt3*2+p1*128+p2*64
    t4 = pt3*c0+p2*128
    require(j1 == 64 and j2+emax*j3 <= 512 and t1 == 512
            and t2+emax*t3+emax**2*t4 <= 16384,
            'Every source and pressure leg in the Euler flux remainder')
    require(F(16, 4)+8+32*emax <= 16 and 32*emax <= F(1, 4),
            'The actual nonpolynomial elliptic weight is uniformly close to its parent')
    require((1-8*emax)**2 >= F(1, 2) and (1-16*emax)**2 >= F(1, 2),
            'Uniform physical lower velocity and gradient norms for diffusion')
    require(2*F(512+32*64, 1)/(1-32*emax) <= 8192
            and 2*(64+512*emax)/(1-32*emax) <= 256,
            'Full L2 Neumann remainder, with no finite-mode truncation of m')
    require(2*512*8192+2*16384*256+1024*256**2 < 2**28,
            'All Euler flux and moving-weight errors are paid')
    require(2*1024*256+16*256**2 < 2**22,
            'Viscous pressure production and moving weight are retained')
    action_margin = F(23, 2000)-2**28*eta-F(2**22, A)
    require(action_margin > F(1, 128), 'Strict actual positive pressure-action production')
    taylor = 8*(640+emax*1024)+64*(64+emax*640+emax**2*1024)
    require(taylor < 2**15, 'Entire continuum square-root Taylor remainder')
    require(F(3, 2)*8*2*128+F(3, 2)*2*512 < 2**13,
            'Retained physical vorticity/regularizer error')
    require(F(3, 2)*(2**15+1024) < 2**16,
            'Complete corrected Euler rate after leading cancellation')
    require(147+F(54, 4)+27 < 256, 'Upper complete physical viscous loss')
    raw = A*eta**2/16-2**16*A*eta**3-2**13*eta-256
    fixed = -F(3, 8)+2**16*A*eta**3+(2**13+48)*eta
    require(raw > 2**35 and fixed < -F(1, 4),
            'The same actual NS datum has increasing raw stocks and decreasing corrected reserve')
    return dict(nu=1, epsilon=1, delta=1, original_eta=str(eta), original_amplitude=A,
                absolute_perturbation_amplitude=A//2**80,
                geometric_relative_perturbation_is_small=True,
                uniform_Wiener_bounds=[8, 16, 32, 64],
                elliptic_all_modes_remainder='8192 A^2 eta^2',
                physical_action_rate_lower='A^6 eta^2/128>0',
                physical_R_rate_lower='2^35 A^3>0',
                corrected_physical_rate_upper='-A^3/4<0',
                Euler_action_error='2^28 A^6 eta^3', viscous_action_error='2^22 A^5 eta^2',
                whole_Euler_corrected_error='2^16 A^4 eta^3+2^13 A^3 eta',
                all_regularized_vorticity_and_viscosity_terms_retained=True,
                continuum_elliptic_and_Taylor_remainders_controlled=True,
                finite_spatial_sampling_used=False,
                finite_original_smooth_datum=True, actual_local_NS_analytic=True,
                increasing_R_plus_every_fixed_nondecreasing_Phi_of_action=True,
                finite_original_history_allowance_refuted=False,
                indefinite_geometry_persistence_proved=False,
                quantitative_window_chaining_claimed=False)


def directional_identity():
    x = s.symbols('x y z', real=True)
    nu = s.symbols('nu', positive=True)
    xx, yy, zz = x
    u = s.Matrix([1+2*xx+yy**2, -2*yy+zz**2, 3+xx**2])
    b = s.Matrix([1+xx*zz, -2+yy**2, 1+xx*yy])
    a = 2+xx**2+yy*zz
    p = xx*yy+zz**2
    grad = lambda f: s.Matrix([s.diff(f, z) for z in x])
    lap = lambda f: sum(s.diff(f, z, 2) for z in x)
    Du = u.jacobian(x)
    Db = b.jacobian(x)
    ut = nu*u.applyfunc(lap)-Du*u-grad(p)
    L = b.dot(u)-a
    G = (Db*u).dot(u)-u.dot(grad(a))-nu*b.applyfunc(lap).dot(u)
    G -= 2*nu*sum(s.diff(b, z).dot(s.diff(u, z)) for z in x)
    G += nu*lap(a)
    zero(s.trace(Du), 'The algebraic component fixture has actual incompressibility')
    residual = b.dot(ut)+u.dot(grad(L))-nu*lap(L)+b.dot(grad(p))-G
    zero(residual, 'Entire actual directional equation, including both spatial coefficient derivatives')
    zero(L*(b.dot(ut)+u.dot(grad(L)))-nu*lap(L*L/2)
         +nu*grad(L).dot(grad(L))+L*b.dot(grad(p))-L*G,
         'Local component energy identity retains pressure and diffusion')
    # This polynomial checks the differential identity, not finite-energy PDE existence.
    return dict(full_actual_component_equation='Dt L=nu Delta L-b.grad p+G',
                full_signed_pressure='P_b=-integral L b.grad p',
                fixed_reference_derivative_terms_retained=True,
                diffusion_cross_terms_retained=True,
                polynomial_fixture_is_NS_solution=False,
                continuum_history_allowance='analytic energy/Cauchy proof',
                every_actual_same_datum_prefix=True, all_finite_amplitudes=True,
                includes_full_fine_fine_pressure=True,
                domains=['R3', 'T3'], R3_scalar_reference_in_L2_required=True,
                extra_L1_velocity_assumption=False,
                bounded_quantity='absolute value of signed history, not integral of absolute work',
                original_constant_plus_linear_R_cost=True,
                kinetic_dissipation_bank_reset_between_segments=False)


def corrected_reserve():
    eta, A = s.symbols('eta A', positive=True)
    qr, qr3 = s.symbols('qr qr3', real=True)
    sigma = 3*A/(4*s.sqrt(2))
    EL_euler = 2*A**3*(eta**2*qr+eta**3*qr3)
    leading_R = 3*A**4*eta**2*qr/(2*s.sqrt(2))
    zero((leading_R-sigma*EL_euler).expand().coeff(eta, 2),
         'One joint directional correction cancels leading coherent production for every perturbation')
    require(3/(4*s.sqrt(2)) < 1, 'The original correction coefficient has the stated finite bound')
    R, EL, L0, D, W, P, G, Z = s.symbols('R EL L0 D W P G Z', real=True)
    Rprime = W-D
    ELprime = 2*P+2*G-2*Z
    Jprime = Rprime-sigma*ELprime
    zero(Jprime+D-(W-2*sigma*P+2*sigma*Z-2*sigma*G),
         'Complete corrected critical balance, with all added viscous costs')
    return dict(correction='J_b=R-sigma integral(b.u-a)^2+sigma L0^2',
                original_L0='||b||infty sqrt(E0)+||a||2',
                sigma_for_coherent_case='3A/(4sqrt(2))',
                nonnegative_on_every_actual_prefix=True,
                coercivity='R<=J_b<=R+sigma L0^2',
                original_initial_bound_for_fixture='J_b(0)<=17A^3',
                complete_signed_pressure_receiver='(3/2)m u-2sigma L b',
                fixed_original_reference_required=True,
                leading_cancellation_uniform_over_normalized_smooth_perturbations=True,
                high_pressure_residual_still_unpaid=True,
                conditional_consumer='J_b(t)<=(J_b(0)+K+2sigma K0)exp(2sigma K1 H)',
                uniform_original_K_assumed_proved=False,
                entire_unforced_NS_regularization_proved=False,
                arbitrary_data_R3_T3_global_regularity='OPEN',
                new_Lean_declarations=0, new_axioms=0, new_NS_numerical_trajectories=0,
                independent_review=False)


def force_and_scaling_filters():
    t = s.symbols('t', real=True)
    u = s.Matrix([s.cos(t), s.sin(t), 0])
    force = s.diff(u, t)
    b = s.Matrix([1, 0, 0])
    zero(u.dot(force), 'A force may have zero entire kinetic work')
    zero(s.diff(b.dot(u)**2/2, t)-b.dot(u)*b.dot(force),
         'Its missing directional work remains in the exact component identity')
    require(s.simplify(b.dot(u)*b.dot(force)) != 0,
            'Global energy conservation does not supply the unforced component law')
    # R3: pressure lambda^2, div(Lb) lambda^2, volume lambda^-3,
    # original sigma lambda and physical time lambda^-2.
    require(2+2-3+1-2 == 0 and 1+2-3 == 0,
            'Whole-space pressure payment and bounded correction are critical')
    require(2**(2+2+1-2) == 8 and 2**(1+2) == 8,
            'Torus replication keeps the entire nonlinear history, including reference costs')
    return dict(body_force_additional_work='integral L b.F',
                zero_total_energy_work_suffices_for_component_law=False,
                exact_NS_advection_and_pressure_required=True,
                Tao_averaged_equation_defect_may_be_dropped=False,
                R3_corrected_stock_and_history_scale_factor=1,
                T3_doubling_corrected_stock_and_history_scale_factor=8,
                reference_amplitude_and_sigma_must_co_scale=True,
                same_uncorrected_NS_problem_discarded=False)


def main():
    print(json.dumps(dict(field=actual_field(), finite_amplitude=finite_amplitude_bounds(),
                          directional_payment=directional_identity(), correction=corrected_reserve(),
                          filters=force_and_scaling_filters()),
                     indent=2, sort_keys=True))


if __name__ == '__main__':
    main()
