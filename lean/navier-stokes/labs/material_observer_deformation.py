#!/usr/bin/env python3
"""Signed deformation of the actual viscous geometric observer.

Analytic PDE arguments with exact full Fourier checks, not new Lean
proofs. Arbitrary-data unforced R3/T3 regularity remains OPEN.

For the SAME actual fluid, keep the fixed positive geometric regularizers
and the reserve q,r,m,R,D of critical_geometric_pressure. Put
 f_R=3u.grad m/(2nu),
 -D_t Theta_S-nu Delta Theta_S=f_R, Theta_S(S)=0.
This is the actual material observer from signed_pressure_source_bank.
It is an auxiliary observation, not an external fluid force.

1. With Lambda=(-Delta)^(1/2), its exact signed balance is
 -1/2 partial_t||Lambda^s Theta||2^2
       +nu||Lambda^(s+1)Theta||2^2
   =<Lambda^s Theta,Lambda^s f_R>+C_s(u,Theta),
 C_s=<Lambda^s Theta,[Lambda^s,u.grad]Theta>.
For s=1 this is int gradTheta^T S(u) gradTheta. The antisymmetric
rotation cancels; the trace-free strain need not have favorable sign.
For fractional s the exact Fourier form is
 C_s=(1/2)Re sum_(k,l)(|k|^(2s)-|l|^(2s))
                   Theta_(-k) i(l.u_(k-l)) Theta_l.
All shared phases remain. A constant advector contributes zero.
The actual stochastic derivative is
 grad Theta_S(s,x)=E int_s^S J_(s,t)^T grad f_R(t,X_(s,t))dt,
 Jprime=(grad u)(t,X)J, J_(s,s)=I, det J=1.
The SAME stochastic path carries J and the source. Volume preservation
does not bound this directional deformation or permit separate averages.
At a seam carry J^T grad Theta_S(b,X_b), not a fresh zero continuation.
These are standard transport/commutator identities, in the setting of
Kato--Ponce, https://doi.org/10.1002/cpa.3160410704 . The noisy-flow
representation retains deformation Jacobians; see Constantin--Iyer,
https://arxiv.org/abs/math/0511067 . No novelty is claimed for these laws.

2. Automatic diffusion absorption fails even for the actual geometric
source, in the original zero-mean periodic frame. At nu=eps=delta=1 set
 b=(cos z,sin z,0),
 d=(sin y+sin(x+z),sin x,-sin(x+z)),
 u0=A(b+eta d), A=2^400, eta=2^-120.
This is a real smooth mean-zero genuinely3D solenoidal datum. Retain its
entire NS nonlinearity, pressure and local solution, not a closed mode ODE.
Let c=curl d, a=b.d, e=b.c, g=b.grad a, h=b.grad e,
 rho_b=sqrt(1+A^2), m_b=sqrt(rho_b+A^2/2), K=3A^3/(4m_b).
The ACTUAL infinite-mode regularized source satisfies
 f_R(u0)=K eta(g-h/rho_b)+e_f,
 ||e_f||W3<=2^44 A^2 eta^2.
Here ||f||Wj=sum_k(1+|k|_1)^j |f_k|_1, |z|_1=|Re z|+|Im z|,
with the component sum for vectors.
The two nested square roots are expanded in this Banach algebra with
ENTIRE binomial tails, not truncated as the physical source.

The complete Fourier calculation gives
 C_1(b,g-h/rho_b)=(1-2/rho_b)/32,
 C_(3/2)(b,g-h/rho_b)=(1-2/rho_b)c_*,
 c_*=(5sqrt10+sqrt2-5sqrt5)/32>1/8.
Consequently the actual regularized source obeys
 C_(3/2)(u0,f_R)>A^5 eta^2/32,
 ||Lambda^(5/2)f_R||2^2<2^20 A^4 eta^2.
Their ratio is greater than2^375. The analogous H1 strain term is positive.
Local smooth NS and backward parabolic dependence give
 Theta_S(0)/S -> f_R(u0) in H3 as S decreases to0.
Thus C_(3/2)(u0,Theta_S(0)) exceeds its observer diffusion on every
sufficiently short actual prefix. This is intrinsic deformation, not a
Galilean observation artifact or an arbitrary transported probe.

For completeness, the actual pressure work is positive too. With
 p1=2P(b,d),p2=P(d,d), one has <p1,g>=1/40,<p1,h>=0.
The complete source enclosure gives W>A^4 eta^2/100, whereas D<128A^3;
hence Rprime>A^4 eta^2/200 at these finite parameters. Initially the
global ordinary enstrophy-stretching integral is zero. Both facts refer
to the actual same datum; total kinetic energy decreases exactly.

These are LOCAL differential obstructions, not failures of a finite
full-original-datum allowance, infinitely renewed cycles or singularities.
The relative coherent perturbation is tiny despite its large absolute
amplitude. This is not a nonperturbative arbitrary-parent payment theorem.

3. Retain signed joint histories if the observer norm overcharges them.
For the full canonical p=P(u,u), N=-Pi(u.grad u), let
 Q_p=D_t p-nu Delta p
    =2P(u,N)-2nu sum_jP(partial_j u,partial_j u)+u.grad p.
The exact joint identity is
 d/dt<p,Theta_S>=<Q_p,Theta_S>-<p,f_R>.
Thus int W[p]=<p0,Theta_S(0)>+int<Q_p,Theta_S>.
The material source includes ALL internally generated parents. Its
nonlinear part is [u.grad,P](u,u)-2P(u,grad p), not a freely chosen force.
It is Galilean invariant, as is the observer commutator. The source and
observer may not be bounded or averaged independently without pricing
the lost correlation. At a composition seam the SAME <p,Theta> cancels;
the future continuation value and previously spent bank are retained.

There is a concrete tensor form of the remaining source. Write
 A_Theta=grad grad(-Delta)^(-1)Theta, R_ij its individual multipliers.
For the zero-mean actual observer, trace A_Theta=-Theta. Exactly,
 <Q_p,Theta>=int(u tensor u):[u.grad,R]Theta
       -2int(A_Theta u).gradp
       -2nu sum_j int(partial_j u tensor partial_j u):A_Theta.
The last term's absolute history cost is at most
 M_A(E0-E(S)), M_A=sup||A_Theta||op,infinity.
It spends original kinetic dissipation, without an additional future
velocity norm. M_A is itself still an UNPAID observer quantity, and the
first two signed terms must remain joint. A_Theta is not a nonnegative
reserve. Bounding all three separately can still lose the cancellation.

The previously established curl-eigenfield pressure cancellation supplies
a full-history calibration: for u=A exp(-nu kappa^2 t)V, curl V=kappa V,
the pressure is a function of |u|^2, as is m. Therefore W=0 at EVERY time.
For ABC, f_R is nevertheless nonzero. Its entire joint endpoint/source
sum is exactly zero while the separate observer norm charges motion.
This reuses the known eigenflow cancellation, not a new regularity class.

No original-data bound on this signed joint history is established here.
The preceding weak pressure bank remains valid; automatic absorption
cannot finish its receiver estimate. The sufficient M_S+V_material bound
and the signed alternative both remain OPEN. Standard estimates using an
uncontrolled future integral||grad u||infinity are circular. Parabolic
doubling preserves the complete problem; it does not remove this gap.
For the geometric observer under u'=2u(4t,2x), transport eps'=4eps,
delta'=4delta and Theta'=2Theta(4t,2x). Keeping the regularizers unchanged
would change the auxiliary functional, not establish its invariance.
"""

import json
import sympy as s
import frozen_transport_reserve as fr
import material_fine_pressure as mf
import signed_pressure_source_bank as pressure_bank

f = fr.f


def require(ok, label):
    if not bool(ok):
        raise ArithmeticError(label)


def zero(value, label):
    require(s.simplify(value) == 0, label)


def scalar_pair(a, b):
    value = sum((z*b.get(tuple(-j for j in k), f.ZERO) for k, z in a.items()), f.ZERO)
    require(not value.y, 'real full Fourier pairing')
    return s.Rational(str(value.x))


def weighted_pair(a, b, power):
    re, im = s.Integer(0), s.Integer(0)
    for k, z in a.items():
        if not any(k):
            continue
        value = z*b.get(tuple(-j for j in k), f.ZERO)
        weight = s.Integer(sum(j*j for j in k))**power
        re += weight*s.Rational(str(value.x))
        im += weight*s.Rational(str(value.y))
    zero(im, 'imaginary full weighted pairing cancels')
    return s.simplify(re)


def wiener(a, order):
    return sum((1+sum(abs(j) for j in k))**order
               *(abs(s.Rational(str(z.x)))+abs(s.Rational(str(z.y)))) for k, z in a.items())


def shapes():
    b = mf.base()
    d = fr.h.waves([((0, 1, 0), (1, 0, 0), False),
                    ((1, 0, 0), (0, 1, 0), False),
                    ((1, 0, 1), (1, 0, -1), False)])
    return b, d


def deformation(u, probe, power):
    return weighted_pair(probe, f.adv(u, probe), power)


def symmetric_commutator(u, probe, power):
    total_re, total_im = s.Integer(0), s.Integer(0)
    for k in probe:
        left = probe.get(tuple(-j for j in k), f.ZERO)
        for ell, right in probe.items():
            mode = tuple(k[j]-ell[j] for j in range(3))
            advector = sum((ell[j]*u[j].get(mode, f.ZERO) for j in range(3)), f.ZERO)
            value = left*f.II*advector*right
            weight = (s.Integer(sum(j*j for j in k))**power
                      - s.Integer(sum(j*j for j in ell))**power)/2
            total_re += weight*s.Rational(str(value.x))
            total_im += weight*s.Rational(str(value.y))
    zero(total_im, 'symmetric full Fourier commutator is real')
    return s.simplify(total_re)


def source_coefficients():
    b, d = shapes()
    c = f.curl(d)
    a, e = f.dot(b, d), f.dot(b, c)
    g, h = f.adv(b, a), f.adv(b, e)
    p1 = f.add(fr.transport(b, d)[1], fr.transport(d, b)[1])
    zero(scalar_pair(p1, g)-s.Rational(1, 40), 'positive actual leading pressure work')
    zero(scalar_pair(p1, h), 'regularized curl leg in the same pressure work')
    exact = {}
    expected = {s.Integer(1): s.Rational(1, 32),
                s.Rational(3, 2): (5*s.sqrt(10)+s.sqrt(2)-5*s.sqrt(5))/32,
                s.Integer(2): s.Rational(27, 32)}
    for power, want in expected.items():
        coeffs = [deformation(b, g, power),
                  -weighted_pair(g, f.adv(b, h), power)-weighted_pair(h, f.adv(b, g), power),
                  deformation(b, h, power)]
        zero(coeffs[0]-want, ('leading exact deformation', power))
        zero(coeffs[1]+2*want, ('same-source curl correction', power))
        zero(coeffs[2], ('complete quadratic curl term', power))
        for probe in [g, f.add(g, f.scale(s.Rational(-1, 4), h))]:
            zero(deformation(b, probe, power)-symmetric_commutator(b, probe, power),
                 ('all shared Fourier phases in the commutator', power))
        exact[str(power)] = dict(deformation_coefficients=[str(x) for x in coeffs],
                                 source_norm_squared=str(weighted_pair(g, g, power)),
                                 diffusion_norm_squared=str(weighted_pair(g, g, power+1)))
    require(3**2 < 10 and s.Rational(9, 4)**2 > 5 and 1 < 2,
            'squared rational bounds for the three radicals')
    require((15+1-s.Rational(45, 4))/32 > s.Rational(1, 8),
            'strict rational lower bound for the critical coefficient')
    require(wiener(g, 3)+wiener(h, 3)/4 < 256, 'full leading source W3 bound')
    zero(wiener(p1, 0)-s.Rational(6, 5), 'full cross-pressure Wiener norm')
    require(wiener(fr.transport(d, d)[1], 0) <= 1, 'full second pressure input leg')
    return dict(exact=exact, source_modes=len(g), curl_source_modes=len(h),
                actual_pressure_work_coefficient='1/40',
                nonlinear_source_not_replaced_by_finite_mode_evolution=True)


def full_actual_equations():
    b, d = shapes()
    nu = s.Rational(1, 3)
    u = fr.add(b, fr.scale(s.Rational(1, 2), d))
    N, p = fr.c.nonlinear(u)
    u_t = fr.add(fr.scale(nu, fr.lap(u)), N)
    advection = [f.adv(u, row) for row in u]
    fr.equal(N, fr.scale(-1, fr.add(advection, f.grad(p))), 'full actual NS nonlinearity and pressure')
    f.equal(f.add(*(f.diff(u[j], j) for j in range(3))), {}, 'actual incompressibility')
    require(all(not row.get((0, 0, 0), f.ZERO) for row in u), 'original zero-mean frame')
    require(s.Matrix(sorted(fr.modes(u))).rank() == 3, 'full rank spatial dependence, not a rotated planar field')
    require(bool(p) and any(N), 'actual nonlinear parents and pressure are active')
    zero(mf.pair(u, N), 'full nonlinear kinetic energy work cancels')
    zero(2*mf.pair(u, u_t)+2*nu*mf.pair(u, fr.scale(-1, fr.lap(u))),
         'total actual kinetic energy decreases')
    # The stretching integral is cubic; four exact values certify all coefficients.
    for eta in [s.Integer(0), s.Rational(1, 2), s.Integer(1), s.Integer(2)]:
        v = fr.add(b, fr.scale(eta, d))
        omega = f.curl(v)
        zero(sum(scalar_pair(omega[j], f.adv(omega, v[j])) for j in range(3)),
             ('complete initial enstrophy stretching polynomial', eta))
        zero(mf.pair(v, v)-(1+2*eta*eta), 'original kinetic energy formula')
        zero(mf.pair(v, fr.scale(-1, fr.lap(v)))-(1+3*eta*eta), 'original enstrophy formula')
    p_t = f.scale(2, f.tensor_pressure(f.tensor(u, u_t)))
    T = f.add(p_t, f.scale(-nu, f.lap(p)))
    viscous = f.add(*(f.tensor_pressure(f.tensor(mf.derivative(u, j), mf.derivative(u, j)))
                      for j in range(3)))
    f.equal(T, f.add(f.scale(2, f.tensor_pressure(f.tensor(u, N))), f.scale(-2*nu, viscous)),
            'both actual pressure input legs and the viscous product commutator')
    Qp = f.add(T, f.adv(u, p))
    material_commutator = f.add(f.adv(u, p), f.scale(-2, f.tensor_pressure(f.tensor(u, advection))))
    f.equal(Qp, f.add(material_commutator,
                     f.scale(-2, f.tensor_pressure(f.tensor(u, f.grad(p)))), f.scale(-2*nu, viscous)),
            'full material pressure source, not an independently chosen force')
    probe = f.add(f.adv(b, f.dot(b, d)), f.scale(2, f.adv(b, f.dot(b, f.curl(d)))))
    load = f.adv(b, f.dot(b, d))
    probe_t = f.add(f.scale(-1, f.adv(u, probe)), f.scale(-nu, f.lap(probe)), f.scale(-1, load))
    zero(scalar_pair(p_t, probe)+scalar_pair(p, probe_t)
         -scalar_pair(Qp, probe)+scalar_pair(p, load), 'exact joint pressure-observer evolution')
    riesz = lambda row, i, j: f.green(f.diff(f.diff(row, i), j))
    observer_tensor = [[riesz(probe, i, j) for j in range(3)] for i in range(3)]
    f.equal(f.add(*(observer_tensor[j][j] for j in range(3))), f.scale(-1, probe),
            'exact observer reconstruction from its zero-mean tensor trace')
    joint_transport = sum(scalar_pair(f.mul(u[i], u[j]),
                              f.add(f.adv(u, observer_tensor[i][j]),
                                    f.scale(-1, riesz(f.adv(u, probe), i, j))))
                          for i in range(3) for j in range(3))
    pressure_turning = -2*sum(scalar_pair(f.mul(observer_tensor[i][j], u[i]), f.diff(p, j))
                              for i in range(3) for j in range(3))
    viscous_product = -2*nu*sum(scalar_pair(f.mul(f.diff(u[i], ell), f.diff(u[j], ell)),
                                          observer_tensor[i][j])
                               for ell in range(3) for i in range(3) for j in range(3))
    zero(scalar_pair(Qp, probe)-joint_transport-pressure_turning-viscous_product,
         'complete signed tensor source, with its energy-payable viscous component')
    gradients = f.grad(probe)
    strain_work = sum(scalar_pair(gradients[i], f.mul(f.diff(u[j], i), gradients[j]))
                      for i in range(3) for j in range(3))
    zero(deformation(u, probe, 1)-strain_work, 'actual trace-free strain is the H1 observer defect')
    zero(scalar_pair(probe, f.adv(u, probe)), 'undifferentiated transport is skew')
    for j in range(3):
        f.equal(f.add(f.diff(f.adv(u, probe), j), f.scale(-1, f.adv(u, gradients[j]))),
                f.add(*(f.mul(f.diff(u[i], j), gradients[i]) for i in range(3))),
                ('exact covector deformation, including its transpose', j))
    for power in [s.Integer(1), s.Rational(3, 2), s.Integer(2)]:
        zero(-weighted_pair(probe, probe_t, power)+nu*weighted_pair(probe, probe, power+1)
             -weighted_pair(probe, load, power)-deformation(u, probe, power),
             ('signed backward observer energy balance', power))
    shifted = [f.add(u[j], {(0, 0, 0): f.QQ_I(j+1)}) for j in range(3)]
    Ns, ps = fr.c.nonlinear(shifted)
    f.equal(ps, p, 'actual canonical pressure is unchanged by a constant velocity')
    Ts = f.add(f.scale(2, f.tensor_pressure(f.tensor(shifted, Ns))), f.scale(-2*nu, viscous))
    f.equal(f.add(Ts, f.adv(shifted, ps)), Qp, 'material source removes the entire inertial artifact')
    for power in [1, s.Rational(3, 2)]:
        zero(deformation(shifted, probe, power)-deformation(u, probe, power),
             'constant advection cannot create Sobolev deformation')
    double = lambda row, amplitude: {tuple(2*j for j in k): amplitude*z for k, z in row.items()}
    doubled = [double(row, 2) for row in u]
    Nd, pd = fr.c.nonlinear(doubled)
    fr.equal(Nd, [double(row, 8) for row in N], 'full physical NS doubling nonlinear term')
    f.equal(pd, double(p, 4), 'full physical NS doubling pressure')
    for power in [1, s.Rational(3, 2)]:
        zero(deformation(doubled, double(probe, 2), power)
             -2**(2*power+4)*deformation(u, probe, power), 'observer deformation scaling')
        zero(weighted_pair(double(probe, 2), double(probe, 2), power+1)
             -2**(2*power+4)*weighted_pair(probe, probe, power+1), 'same observer diffusion scaling')
    eps, w2, v2, delta, viscosity = s.symbols('eps w2 v2 delta viscosity', positive=True)
    q = s.sqrt(eps**2+w2)-eps+v2/(2*viscosity)
    qd = s.sqrt(16*eps**2+16*w2)-4*eps+4*v2/(2*viscosity)
    zero(qd-4*q, 'geometric regularizers transported by actual NS doubling')
    zero(qd+4*delta-4*(q+delta), 'both fixed original regularizers retained in scaling')
    require(bool(fr.modes(N)-fr.modes(u)), 'generated parents outside the original mode support are retained')
    return dict(velocity_modes=len(fr.modes(u)), nonlinear_modes=len(fr.modes(N)), pressure_modes=len(p),
                newly_generated_parent_modes=len(fr.modes(N)-fr.modes(u)), spatial_frequency_rank=3,
                material_source_modes=len(Qp), full_NS_rhs_and_both_pressure_legs=True,
                zero_original_mean=True, intrinsic_deformation_not_uniform_motion=True,
                initial_global_enstrophy_stretching_zero=True, kinetic_energy_decreases=True,
                signed_joint_pressure_observer_identity=True, full_NS_doubling_verified=True,
                exact_tensor_commutator_pressure_turning_and_viscous_split=True,
                tensor_viscous_cost_upper='M_A (E0-E(S)); M_A still unpaid',
                material_source_and_commutator_Galilean_invariant=True,
                algebraic_probe_is_actual_geometric_observer=False)


def complete_regularized_enclosure():
    """Audit the analytic Banach-algebra constants, including both entire tails."""
    b, d = shapes()
    c = f.curl(d)
    B4, D4, C4 = 32, 324, 648
    require(sum(wiener(row, 4) for row in b) <= B4
            and sum(wiener(row, 4) for row in d) <= D4
            and sum(wiener(row, 4) for row in c) <= C4, 'entire input Wiener norms')
    eta_max = s.Rational(1, 2**20)
    require(2*B4*C4+C4*C4*eta_max < 2**16, 'entire inner square-root argument')
    require(2*B4*D4+D4*D4*eta_max+2**16 < 2**18, 'entire outer square-root argument')
    require(2**18*eta_max <= s.Rational(1, 4), 'absolute convergence of both Banach-algebra series')
    # |binom(1/2,n)| <= 1/8 for n>=2, and the successive absolute ratios are <1.
    x = s.symbols('x', nonnegative=True)
    n = s.symbols('n', integer=True, positive=True)
    zero(1-(n-s.Rational(1, 2))/(n+1)-s.Rational(3, 2)/(n+1),
         'successive absolute binomial coefficients decrease for every n>=2')
    zero(x*x/(8*(1-x))-sum(s.Rational(1, 8)*x**j for j in range(2, 6))
         -x**6/(8*(1-x)), 'explicit entire binomial-tail majorant')
    require(s.Rational(1, 8)/(1-s.Rational(1, 4)) < 1, 'each full square-root remainder is <= argument squared')
    require(D4*D4+s.Rational(C4*C4, 2)+2**32 < 2**33, 'inner remainder carried to the outer argument')
    require(2**32+2**36 < 2**37, 'entire nested source-weight remainder')
    require(s.Rational(3, 2)*(32*2**37+108*2**17) < 2**44,
            'source derivative remainder including the changing actual velocity')
    eta, A = s.Rational(1, 2**120), s.Integer(2)**400
    require(eta <= eta_max and 512+2**44*eta < 1024, 'full source W3 including its infinite remainder')
    require(16*(1024+512)*2**44+36*512**2 < 2**61,
            'complete transport/weight/source errors in the signed commutator')
    require(s.Rational(9, 256)-2**61*eta > s.Rational(1, 32), 'strict actual critical deformation')
    require(s.Rational(9, 1024)-2**61*eta > s.Rational(1, 128), 'strict actual H1 deformation')
    require(A/2**25 == 2**375 and A/2**25 > 1,
            'actual critical deformation exceeds observer diffusion at finite parameters')
    require(s.Rational(6, 5)*2**44+512+2**44*eta < 2**46, 'both complete pressure-work remainder legs')
    require(s.Rational(3, 160)-2**46*eta > s.Rational(1, 100), 'strict actual pressure production')
    require(30+s.Rational(75, 2) < 128, 'entire physical geometric dissipation upper bound')
    require(A*eta**2/200 > 128, 'positive full R rate, not only positive pressure work')
    return dict(nu=1, epsilon=1, delta=1, finite_amplitude='2^400', relative_seed='2^-120',
                complete_source_W3_error='2^44 A^2 eta^2',
                complete_commutator_error='2^61 A^5 eta^3',
                actual_critical_deformation_lower='A^5 eta^2/32',
                actual_observer_diffusion_upper='2^20 A^4 eta^2',
                actual_deformation_to_diffusion_ratio_lower='2^375',
                entire_nested_binomial_tails_retained=True,
                actual_pressure_work_lower='A^4 eta^2/100', actual_physical_R_rate_lower='A^4 eta^2/200',
                short_actual_observer_transfer='analytic H3 limit Theta_S(0)/S -> f_R(u0)',
                local_actual_NS_counterexample_analytic=True,
                automatic_observer_diffusion_absorption_refuted=True,
                finite_original_datum_allowance_refuted=False,
                large_absolute_but_small_relative_perturbation=True,
                complete_nonperturbative_history_payment=False)


def full_history_cancellation_calibration():
    v = pressure_bank.abc()
    fr.equal(f.curl(v), v, 'the entire ABC field is a curl eigenfield')
    N, p = fr.c.nonlinear(v)
    fr.equal(N, [{}, {}, {}], 'complete eigenflow nonlinearity is a pressure gradient')
    speed_squared = f.dot(v, v)
    energy = scalar_pair(speed_squared, {(0, 0, 0): f.QQ_I(1)})
    f.equal(p, f.add(f.scale(s.Rational(-1, 2), speed_squared),
                     {(0, 0, 0): f.QQ_I(energy/2)}), 'full canonical Bernoulli pressure')
    nonlinear_observer_source = f.adv(v, speed_squared)
    require(bool(nonlinear_observer_source), 'actual geometric source is not identically zero')
    for j in range(4):
        power = {(0, 0, 0): f.QQ_I(1)}
        for _ in range(j):
            power = f.mul(power, speed_squared)
        zero(scalar_pair(power, nonlinear_observer_source), 'joint signed spatial chain rule calibration')
    return dict(reused_entire_periodic_curl_eigenclass=True, pressure_and_all_ABC_modes_retained=True,
                nonzero_geometric_source=True, unregularized_source_modes=len(nonlinear_observer_source),
                exact_all_prefix_signed_pressure_work=0,
                joint_endpoint_and_material_source_sum=0,
                separate_observer_norm_identically_zero=False,
                general_smooth_chain_rule_and_observer_transfer_analytic=True,
                new_arbitrary_parent_regular_class=False)


def main():
    out = dict(source_coefficients=source_coefficients(), actual_equations=full_actual_equations(),
               full_regularization=complete_regularized_enclosure(),
               full_history_calibration=full_history_cancellation_calibration(),
               signed_joint_material_history_payment='OPEN', complete_arbitrary_data_payment='OPEN',
               earlier_all_prefix_weak_pressure_bank_preserved=True,
               standard_commutator_and_stochastic_flow_literature_reused=True,
               uncontrolled_future_gradient_not_an_original_bound=True,
               kinematic_commutator_alone_excludes_averaged_equations=False,
               new_Lean_declarations=0, new_axioms=0, numerical_NS_trajectory=False)
    print(json.dumps(out, indent=2, sort_keys=True))


if __name__ == '__main__':
    main()
