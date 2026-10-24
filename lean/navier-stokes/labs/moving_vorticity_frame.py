#!/usr/bin/env python3
"""Moving vorticity direction: paid strain and signed diffusion history.

Analytic actual-PDE arguments with exact algebra and integral enclosures.
No new Lean theorem, numerical NS evolution or novelty claim is made.
The unconditional arbitrary-data R3/T3 continuation estimate remains OPEN.

## 1. Identify the actual moving observation

Keep the actual unforced NS u,omega=curl u,S=sym grad u and positive
original nu,eps,delta. Use the actual critical geometric reserve
 rho=sqrt(eps^2+|omega|^2), q=rho-eps+|u|^2/(2nu), r=q+delta,
 m=sqrt(r), R=int[r^(3/2)-delta^(3/2)],
 A_eps=|grad omega|^2/rho-sum_j(omega.partial_jomega)^2/rho^3,
 S_eps=|grad u|^2-omega.S omega/rho>=|grad u|^2/3,
 D=(3nu/4)int|grad q|^2/m+(3/2)int m(nu A_eps+S_eps),
 W=(3/(4nu))int p u.grad q/m, Rprime+D=W.
All terms come from the SAME actual unforced fluid. Set
 b=-omega/rho, w=b.u, L=w-a,
 J=R-sigma||L||2^2+sigma(sqrt(E0)+||a||2)^2.
Here a is a fixed original scalar reference, in H2 intersect W1,infty,
and sigma>0 is fixed originally. On R3 a must be L2. Since |b|<=1 and
the kinetic energy decreases, R<=J<=R+sigma(sqrt(E0)+||a||2)^2 on EVERY
actual prefix. This survives arbitrary orientation changes and gives
finite initial storage and the same strong-L3 continuation target.

Write D_nu=partial_t+u.grad-nuDelta and alpha=b.S b. Direct differentiation
of the actual vorticity equation gives

 D_nu b=S b-alpha b+nu(A_eps/rho)b
                         +2nu grad(log rho).grad b,
 rho|grad b|^2=A_eps-eps^2 sum_j(omega.partial_jomega)^2/rho^5<=A_eps.

The actual skew gradient annihilates b because b is parallel to vorticity.
All normalization/heat terms remain. Even for a heat evolution, averaging
vorticity and then normalizing its direction does not commute with the
heat flow. No independent stochastic control is substituted for a fluid.

The corresponding helicity density h=u.omega satisfies
 D_nu h=omega.grad(|u|^2/2-p)-2nu sum_j partial_ju.partial_jomega.
Thus w=-h/rho is a regularized helicity COMPONENT, not a conserved or
monotone helicity. Spatial coherence of vorticity direction is a separate
condition; local velocity/vorticity alignment does not establish it.

For context:Constantin--Fefferman's classical direction criterion,
https://iumj.org/article/3627/ , controls spatial directional variation
in high-vorticity regions. Boutros--Titi, https://arxiv.org/abs/2410.00813v2 ,
discuss local helicity balance and its viscous limit. Neither conditional
result is invoked here as an arbitrary-data original-resource estimate.

## 2. The complete actual moving-frame account

The SAME actual NS equation gives

 D_nu L=-b.grad p+G_S+G_diff+G_a,
 G_S=u.S b-alpha w,
 G_diff=nu(A_eps/rho)w+2nu grad(log rho).[(grad b)^T u]
                              -2nu sum_j partial_jb.partial_ju,
 G_a=-u.grad a+nuDelta a.

Let P_b=-int L b.grad p=int p div(Lb). Then
 E_L_prime/2+nu||grad L||2^2=P_b+int L(G_S+G_diff+G_a),
 Jprime+D=W-2sigma P_b+B_S+B_diff+B_a,
 B_S=-2sigma int L G_S,
 B_diff=2sigma nu||grad L||2^2-2sigma int L G_diff,
 B_a=-2sigma int L G_a.

All pressure is the actual full canonical pressure. H1 integration by
parts on R3 requires no L1 velocity or infinite-mass normalization.
The same signed work and current E_L must be carried when composing
segments. P_b and B_diff are not independent accounts that can each be
granted fresh original energy.

A body force F adds b.F-u.(I-b tensor b)curl F/rho to D_nu L. Both the
direct force and curl-force contribution matter. Generic energy
cancellation in an averaged model does not justify deleting that defect.

## 3. A nonperturbative nonlinear strain payment

Let D_S=(3/2)int m S_eps. The actual trace-free/curl geometry already gives
 D_S>=(1/2)int m|grad u|^2.
For any original 0<theta<1, on EVERY actual prefix, at EVERY amplitude,

 |B_S|<=theta D_S+(64sigma^2nu^2/theta)R
       +(16sigma^2sqrt(2nu)/theta)||a||infty||a||2sqrt(E0).       (S)

Proof: |G_S|<=2|u||S|, |L|<=|u|+|a|. Weighted Young gives
4sigma|L||u||S|<=theta(m/2)|grad u|^2
                  +(8sigma^2/theta)|L|^2|u|^2/m.
Since m>=|u|/sqrt(2nu), the last term is bounded by
16sigma^2sqrt(2nu)/theta times (|u|^3+a^2|u|).
Use ||u||3^3<=(2nu)^(3/2)R and
int a^2|u|<=||a||infty||a||2sqrt(E0). This proof does NOT assume small
data, a coherent region, a future strain norm, or a bounded lifespan.

The reference terms also have the ORIGINAL per-time bound
 |B_a|<=2sigma||grad a||infty(E0+||a||2sqrt(E0))
               +2sigma nu||Delta a||2(sqrt(E0)+||a||2).
Integrating gives the prescribed-horizon allowance. The only unknown
state cost in (S) is LINEAR in R, hence linear in J, with a named Gronwall
consumer. A fraction theta of D_S has now been spent and cannot be spent
again. This is not payment of the full diffusion or pressure history.

## 4. Instantaneous diffusion absorption is false on exact unforced NS

On normalized T3 let b_j(z)=(cos(jz),sin(jz),0). Fix
 nu=eps=delta1, A=2^80,k=4096,gamma=1/16,beta=gamma/k=1/65536.
The EXACT entire solution is

 u(t,z)=A exp(-t)b_1+A beta exp(-k^2t)b_k,
 omega(t,z)=-A exp(-t)b_1-A gamma exp(-k^2t)b_k,
 p=0.

It is real, mean zero, incompressible, globally smooth and unforced. The
entire advection and stretching vanish identically for this transverse
shear class; no Galerkin approximation or deletion of generated modes
is involved. Vorticity direction nevertheless turns because the two
frequencies decay at different rates. At relative phase pi/2 its angular
speed is -(k^2-1)gamma/(1+gamma^2) initially. Rapid turning is not stretching.

Use the ACTUAL moving b=-omega/rho, a=A and the SAME original coefficient
sigma=3A/(4sqrt2). Then Rprime=-D<0 but Jprime>16A^3>0 initially.
The following full continuum calculation proves the signs at those FIXED
finite original parameters, with positive regularization retained.

Put theta_phase=(k-1)z,c=cos(theta_phase),e=1/A^2,d=k^2-1 and
 H=1+(beta+gamma)c+beta gamma,
 V=1+gamma^2+2gamma c+e,
 K=H+d[(beta+gamma)c+2beta gamma],
 M=H[d gamma(c+gamma)-e].
Initially w/A=H/sqrt(V). Since the lower amplitude decays too, the
dimensionless heat derivative is
 T=-K/sqrt(V)+M/V^(3/2).
The e term comes from differentiating eps^2/(A exp(-t))^2, not from
changing the physical epsilon. For a=A fixed,

 E_L_prime/A^2=2 mean[(H/sqrt(V)-1)T].

The integrand is exactly
 -HK/V+HM/V^2+K/sqrt(V)-M/V^(3/2).
Expand V=1+zeta, zeta=gamma^2+e+2gamma c. Its uniform absolute size
q=gamma^2+e+2gamma is<1/4. For every exponent -s in[-2,0),
the absolute j-th binomial coefficient is<=j+1. After degreeN, the entire
tail is at most
 q^(N+1)[N+2-(N+1)q]/(1-q)^2.
Use the sum of absolute polynomial coefficients for each multiplier and
the exact circle moments mean(c^(2j))=binom(2j,j)/4^j, with odd moments0.
At N12 the entire error in E_L_prime/A^2 is<1/1024 and the exact enclosure
gives
 -128A^2<E_L_prime<-64A^2.
No spatial samples or asymptotic replacement of e are used.

For the COMPLETE physical critical diffusion, rho>=A(1-gamma),
A/2<=m<=2A. Direct differentiation gives
 q_z=-A^2(k-1)sin(theta_phase)[beta+gamma/rho].
The full angular/regularized cost is bounded above using
A_eps<=A(1+k gamma)^2/(1-gamma). Therefore

 D/A^3 <=(3/2)(k-1)^2[beta+gamma/(A(1-gamma))]^2
                   +3(1+gamma)^2+3(1+k gamma)^2/[A(1-gamma)]<4.

Since sigma>A/2, Jprime=-D-sigma E_L_prime>28A^3>16A^3.
Here P_b=G_S=G_a=0, so B_diff=-sigma E_L_prime>D. No theta<=1 can
automatically absorb this moving-frame cost into the complete physical D.
This refutes that instantaneous absorption, not a full-original-data
history allowance. The field has no dangerous stretching at any time.

## 5. The entire turning history is paid in this exact class

For ANY smooth periodic transverse heat shear and any fixed original
reference a,sigma, R(t) is nonincreasing and E_L(t)>=0. Hence

 J(t)<=R(0)+sigma(sqrt(E0)+||a||2)^2

over the ENTIRE actual history, irrespective of its turning rates or
number of frequencies. In the explicit two-frequency example this cap
is<=17A^3. The signed heat-turning expenditure obeys

 int_0^S(B_diff+B_a)=sigma[E_L(0)-E_L(S)]<=sigma E_L(0).

For a constant reference, including the explicit example, B_a=0. For a
spatially varying reference its ORIGINAL allowance can instead be debited
separately. It cannot be deleted from the signed energy identity.

The initial directional stock pays the finite release; no replenishment
or fresh stock is granted at a later event. This is a bound on signed
history, not its positive variation. The actual BKM history also has the
explicit all-time original payment
 int_0^infty||omega||infty dt=A(1+gamma/k^2)/nu.
Thus the counterexample is a fully regular actual fluid history, not an
unforced blowup model or an internally forced singular core.

This positive payment is for a class whose regularity is already known;
it does not cover mutually amplifying parents. The new general estimate
is the nonlinear STRAIN cost (S), valid beyond this heat class.

## 6. Exact remaining arbitrary-history estimate

After (S) and the original reference allowance, let
 D_rest=(1-theta)D_S+D_angular+D_critical_gradient.
The sufficient remaining target is an ORIGINAL uniform bound, for every
same-datum prefix, on the SIGNED joint history

 int_0^S [W-2sigma P_b+B_diff-D_rest].

Together with the linear-J term this would give a finite original J cap
by Gronwall, then the same critical-norm/endpoint continuation route.
Such a bound is NOT proved. Pressure and other actual parent motion can
refill the directional stock; the heat calculation does not exclude it.
Pricing P_b and B_diff independently would discard their shared state.

The scalar observation is part of the actual velocity/vorticity history,
not a lossless whole-fluid reconstruction. Fixed and moving frames are
different operations; their time terms cannot be omitted when transporting
an argument. Initial nonnegative storage and a correct ledger are not a
complete payment theorem. Earlier conditional geometry and continuation
results remain separate and unchanged.
"""
import json
from fractions import Fraction as Q
from math import comb
import sympy as s
import frozen_transport_reserve as fr


def require(ok, label):
    if not bool(ok):
        raise ArithmeticError(label)


def zero(value, label):
    require(s.simplify(s.expand(value)) == 0, label)


def director_identity():
    nu = s.symbols('nu', positive=True)
    w = s.Matrix([2, -3, 6])
    u = s.Matrix([1, -2, 3])
    eps = s.sqrt(15)
    S = s.Matrix([[2, 1, 0], [1, -4, 1], [0, 1, 2]])
    skew = s.Matrix([[0, -w[2], w[1]], [w[2], 0, -w[0]], [-w[1], w[0], 0]])/2
    B = S+skew
    rho = s.sqrt(eps**2+w.dot(w))
    b = -w/rho
    dw = [s.Matrix([1, 3, -1]), s.Matrix([2, 0, 1]), s.Matrix([-1, 2, -1])]
    ddw = [s.Matrix([2, -1, 3]), s.Matrix([0, 1, 4]), s.Matrix([3, -2, 0])]
    ddu = [s.Matrix([1, 2, 0]), s.Matrix([0, -1, 3]), s.Matrix([2, 0, 1])]
    gp = s.Matrix([2, 1, -4])
    require(rho == 8 and s.trace(B) == 0, 'Positive regularization and actual trace-free strain')
    require(s.Matrix([B[2, 1]-B[1, 2], B[0, 2]-B[2, 0], B[1, 0]-B[0, 1]]) == w,
            'The vorticity is the actual skew part of the velocity gradient')
    require((B-S)*b == s.zeros(3, 1), 'The skew part annihilates the actual vorticity director')
    zero(sum(dw[j][j] for j in range(3)), 'The spatial vorticity jet has zero divergence')
    t, x = s.symbols('t x', real=True)
    normalize = lambda a: -a/s.sqrt(eps**2+a.dot(a))
    wt = B*w+nu*sum(ddw, s.zeros(3, 1))
    bt = s.diff(normalize(w+t*wt), t).subs(t, 0)
    db = []
    lapb = s.zeros(3, 1)
    drho = []
    for g, h in zip(dw, ddw):
        wx = w+x*g+x*x*h/2
        bx = normalize(wx)
        db.append(s.diff(bx, x).subs(x, 0))
        lapb += s.diff(bx, x, 2).subs(x, 0)
        drho.append(w.dot(g)/rho)
    angular = sum(g.dot(g)/rho-w.dot(g)**2/rho**3 for g in dw)
    source = S*b-b.dot(S*b)*b+nu*angular*b/rho
    source += 2*nu*sum((drho[j]*db[j]/rho for j in range(3)), s.zeros(3, 1))
    for entry in bt-nu*lapb-source:
        zero(entry, 'Entire actual director equation, including normalization and heat terms')
    angular_gap = eps**2*sum(w.dot(g)**2 for g in dw)/rho**5
    zero(angular-rho*sum(g.dot(g) for g in db)-angular_gap,
         'Regularized director diffusion is bounded by the retained angular cost')
    require(angular_gap >= 0, 'The angular inequality has the stated nonnegative defect')
    ut = nu*sum(ddu, s.zeros(3, 1))-gp
    h_material = ut.dot(w)+u.dot(wt)
    h_lap = sum(ddu, s.zeros(3, 1)).dot(w)+u.dot(sum(ddw, s.zeros(3, 1)))
    h_lap += 2*sum(B[:, j].dot(dw[j]) for j in range(3))
    zero(h_material-nu*h_lap-w.dot(B.T*u-gp)
         +2*nu*sum(B[:, j].dot(dw[j]) for j in range(3)),
         'Actual helicity law has Bernoulli flux and signed viscous production')
    a = s.S(2)
    ga = s.Matrix([1, -1, 2])
    ha = [1, 3, -2]
    L = b.dot(u)-a
    L_material = bt.dot(u)+b.dot(ut)-u.dot(ga)
    L_lap = lapb.dot(u)+b.dot(sum(ddu, s.zeros(3, 1)))
    L_lap += 2*sum(db[j].dot(B[:, j]) for j in range(3))-sum(ha)
    G = source.dot(u)-2*nu*sum(db[j].dot(B[:, j]) for j in range(3))
    G -= u.dot(ga)
    G += nu*sum(ha)
    zero(L_material-nu*L_lap+b.dot(gp)-G, 'Full moving component identity')
    fc = s.Matrix([3, -1, 2])
    force_director = -fc/rho+w*w.dot(fc)/rho**3
    for entry in force_director+(s.eye(3)-b*b.T)*fc/rho:
        zero(entry, 'The curl-force normalization defect is retained')
    return dict(actual_trace_and_curl_constraints=True,
                regularized_director='b=-omega/rho', director_norm_at_most_one=True,
                full_director_source='S b-(b.S b)b+nu A_eps b/rho+2nu grad log(rho).grad b',
                angular_diffusion='rho |grad b|^2<=A_eps',
                heat_normalization_commutator_dropped=False,
                helicity_conservation_or_monotonicity_assumed=False,
                full_moving_component_source_retained=True,
                body_force_extra='b.F-u.(I-b tensor b)curl F/rho',
                polynomial_jet_fixture_is_NS_solution=False,
                continuum_actual_NS_identity='analytic chain/product rules')


def strain_payment():
    theta, x, y = s.symbols('theta x y', positive=True)
    zero(theta*x*x+y*y/(4*theta)-x*y-(s.sqrt(theta)*x-y/(2*s.sqrt(theta)))**2,
         'The signed nonlinear strain work uses one retained fraction of dissipation')
    nu, sigma = s.symbols('nu sigma', positive=True)
    zero(16*sigma**2*s.sqrt(2*nu)*(2*nu)**s.Rational(3, 2)/theta
         -64*sigma**2*nu**2/theta, 'The remaining critical reserve cost is linear')
    return dict(all_actual_unforced_NS_prefixes=True, every_finite_amplitude=True,
                small_geometry_or_small_data_required=False,
                strain_work='-2sigma integral L[u.S b-(b.S b)(b.u)]',
                absolute_strain_work_upper=
                    'theta D_S+(64sigma^2nu^2/theta)R+(16sigma^2sqrt(2nu)/theta)||a||infty||a||2sqrt(E0)',
                original_theta_range='0<theta<1, chosen before future',
                actual_strain_slack='D_S=(3/2)integral sqrt(r) S_eps>=integral sqrt(r)|grad u|^2/2',
                integrated_original_reference_allowance=True,
                full_diffusive_turning_cost_paid_by_this_bound=False,
                full_remaining_pressure_history_paid=False)


def add(*ps):
    out = {}
    for p in ps:
        for j, c in p.items():
            out[j] = out.get(j, Q(0))+c
    return {j: c for j, c in out.items() if c}


def scale(a, p):
    return {j: a*c for j, c in p.items() if a*c}


def mul(p, q):
    out = {}
    for j, a in p.items():
        for k, b in q.items():
            out[j+k] = out.get(j+k, Q(0))+a*b
    return {j: c for j, c in out.items() if c}


def poly_norm(p):
    return sum(map(abs, p.values()), Q(0))


def mean(p):
    return sum((c*Q(comb(j, j//2), 2**j) for j, c in p.items() if not j % 2), Q(0))


def power_series(a, z, N):
    out, power, coef = {}, {0: Q(1)}, Q(1)
    for j in range(N+1):
        out = add(out, scale(coef, power))
        power = mul(power, z)
        coef *= Q(a-j, j+1)
    return out


def exact_heat_family():
    f = fr.f
    A, k, gamma = 2**80, 4096, Q(1, 16)
    beta = gamma/k
    def helix(j):
        return fr.add(fr.h.waves([((0, 0, j), (1, 0, 0), True)]),
                      fr.h.waves([((0, 0, j), (0, 1, 0), False)]))
    base, high = helix(1), helix(k)
    u = fr.scale(A, fr.add(base, fr.scale(s.Rational(beta.numerator, beta.denominator), high)))
    N, p = fr.c.nonlinear(u)
    fr.equal(N, [{}, {}, {}], 'The full actual NS nonlinearity vanishes, not a truncated evolution')
    f.equal(p, {}, 'The entire canonical pressure is zero')
    for row in u:
        f.equal(f.adv(u, row), {}, 'Actual advection vanishes identically')
    fr.equal(f.curl(base), fr.scale(-1, base), 'First helical curl eigenvalue')
    fr.equal(f.curl(high), fr.scale(-k, high), 'Second helical curl eigenvalue')
    f.equal(f.dot(u, f.grad(u[0])), {}, 'No advective feeding of the first component')
    require(all(not row.get((0, 0, 0), f.ZERO) for row in u), 'The entire exact fluid is mean zero')
    w = f.curl(u)
    f.equal(f.dot(w, [f.adv(w, row) for row in u]), {}, 'Actual vorticity stretching vanishes')
    E = fr.hr.sobolev_pair(u, u, 0)
    require(E == s.Rational(A*A)*(1+s.Rational(beta.numerator, beta.denominator)**2),
            'One original kinetic reserve, including both modes')
    t, nu = s.symbols('t nu', positive=True)
    bkm = s.integrate(A*s.exp(-nu*t)+A*s.Rational(1, 16)*s.exp(-nu*k*k*t), (t, 0, s.oo))
    zero(bkm-A*(1+s.Rational(1, 16*k*k))/nu, 'Entire actual BKM history is paid by original data')
    return dict(input_modes=len(fr.modes(u)), original_amplitude=A, original_wave_number=k,
                original_gamma=str(gamma), original_beta=str(beta), nu=1, epsilon=1, delta=1,
                literal_solution='A e^(-nu t)b1+A beta e^(-nu k^2t)bk',
                full_actual_pressure_zero=True, full_actual_advection_zero=True,
                actual_stretching_zero=True, original_mean_zero=True,
                exact_globally_smooth_unforced_NS=True,
                all_time_BKM_allowance='A(1+gamma/k^2)/nu',
                genuinely_three_spatial_dimensions=False,
                mutually_amplifying_parent_theorem=False,
                arbitrary_Galerkin_truncation=False)


def continuum_turning_certificate():
    bb, gg, ee, cc, dd = s.symbols('bb gg ee cc dd', real=True)
    RR = 1+gg**2+2*gg*cc+ee
    HH = 1+(bb+gg)*cc+bb*gg
    FF = HH/s.sqrt(RR)
    TT = -FF-dd*(bb*s.diff(FF, bb)+gg*s.diff(FF, gg))+2*ee*s.diff(FF, ee)
    KK = HH+dd*((bb+gg)*cc+2*bb*gg)
    LL = HH*(dd*gg*(cc+gg)-ee)
    zero(TT+KK/s.sqrt(RR)-LL/RR**s.Rational(3, 2),
         'The complete actual heat time derivative includes the changing regularizer')
    zero((FF-1)*TT-(-HH*KK/RR+HH*LL/RR**2+KK/s.sqrt(RR)-LL/RR**s.Rational(3, 2)),
         'The full moving-stock integrand has all four certified denominator powers')
    A, k, gamma = 2**80, 4096, Q(1, 16)
    beta, e, d, N = gamma/k, Q(1, A*A), k*k-1, 12
    H = {0: 1+beta*gamma, 1: beta+gamma}
    K = add(H, scale(d, {0: 2*beta*gamma, 1: beta+gamma}))
    L = mul(H, {0: d*gamma*gamma-e, 1: d*gamma})
    z = {0: gamma*gamma+e, 1: 2*gamma}
    q = poly_norm(z)
    require(q < Q(1, 4), 'All four denominator series converge uniformly on the full circle')
    terms = [(scale(-1, mul(H, K)), Q(-1)), (mul(H, L), Q(-2)),
             (K, Q(-1, 2)), (scale(-1, L), Q(-3, 2))]
    polynomial = add(*(mul(p, power_series(a, z, N)) for p, a in terms))
    central = 2*mean(polynomial)
    tail = 2*sum((poly_norm(p) for p, a in terms), Q(0))
    tail *= q**(N+1)*(N+2-(N+1)*q)/(1-q)**2
    require(tail < Q(1, 1024), 'The entire infinite Fourier/binomial tail is enclosed')
    require(Q(-128) < central-tail < central+tail < Q(-64),
            'Exact full-circle moving-stock derivative, with positive regularization')
    # q_z=-A^2(k-1)sin(theta)[beta+gamma/rho], rho>=A(1-gamma).
    diffusion = Q(3, 2)*(k-1)**2*(beta+gamma/(A*(1-gamma)))**2
    diffusion += 3*(1+gamma)**2+3*(1+k*gamma)**2/(A*(1-gamma))
    require(diffusion < 4, 'The COMPLETE actual critical diffusion cost is bounded')
    require(Q(3, 4)**2/2 > Q(1, 4), 'The original sigma=3A/(4sqrt2) exceeds A/2')
    require(32-diffusion > 16, 'The full moving critical reserve increases during exact unforced heat flow')
    return dict(series_degree=N, denominator_powers=['-1', '-2', '-1/2', '-3/2'],
                entire_series_remainder_upper='1/1024 in E_Lprime/A^2',
                actual_component_rate_interval='-128 A^2<E_Lprime<-64 A^2',
                complete_physical_diffusion_upper='D<4 A^3',
                corrected_actual_initial_rate='Jprime>16 A^3>0',
                uncorrected_critical_reserve_rate='Rprime=-D<0',
                original_a='A', original_sigma='3A/(4sqrt2)',
                finite_epsilon_squared_over_A_squared_retained=True,
                spatial_samples_used=False, finite_positive_viscosity=True,
                exact_initial_rate_not_only_formal_coefficient=True,
                automatic_instantaneous_diffusion_absorption_refuted=True,
                every_finite_original_history_allowance_refuted=False)


def signed_history_consumer():
    R, D, W, P, T, Eprime, sigma = s.symbols('R D W P T Eprime sigma', real=True)
    zero((W-D-sigma*Eprime)+D-(W-2*sigma*P+(2*sigma*P-sigma*Eprime)),
         'The component pressure work and turning reserve share the same account')
    return dict(coercive_reserve='J=R-sigma||b.u-a||2^2+sigma(sqrt(E0)+||a||2)^2',
                nonnegative_every_actual_prefix=True,
                full_heat_family_all_time_stock_cap='J(t)<=R(0)+sigma(sqrt(E0)+||a||2)^2',
                explicit_example_all_time_cap='J(t)<=17 A^3',
                signed_heat_turning_allowance='integral(B_diff+B_a)<=sigma E_L(0); B_a=0 for constant a',
                full_heat_class_all_finite_amplitudes_and_frequencies=True,
                positive_instantaneous_turning_rate_is_blowup=False,
                frame_pressure_and_bank_independent_credits_allowed=False,
                reserve_reset_between_events_allowed=False,
                nonlinear_strain_turning_paid=True,
                arbitrary_pressure_regenerated_diffusion_history_paid=False,
                remaining_pressure_and_turning_history='OPEN',
                arbitrary_data_R3_T3_global_regularity='OPEN',
                new_Lean_declarations=0, new_axioms=0, NS_numerical_trajectories=0,
                independent_review=False)


def main():
    print(json.dumps(dict(director=director_identity(), strain=strain_payment(),
                          actual_heat=exact_heat_family(), certificate=continuum_turning_certificate(),
                          history=signed_history_consumer()), indent=2, sort_keys=True))


if __name__ == '__main__':
    main()
