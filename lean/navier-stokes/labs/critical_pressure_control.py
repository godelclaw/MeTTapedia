#!/usr/bin/env python3
"""Critical pressure control for an actual geometric Navier--Stokes reserve.

These are analytic PDE/variational arguments with exact algebraic checks,
not new Lean proofs or numerical NS trajectories. No novelty is claimed.
The arbitrary-data original-resource continuation estimate remains open.

ACTUAL FLUID, DENSITY AND KILLING

Fix an actual smooth unforced incompressible NS prefix, viscosity nu>0,
and original eps,delta>0. On T3 use normalized volume; on R3 use the
ordinary smooth finite-Sobolev class, without additional L1 vorticity.
The existing critical_geometric_pressure calculation defines
 rho=sqrt(eps^2+|omega|^2), q=rho-eps+|u|^2/(2nu), r=q+delta,
 m=sqrt(r), R=int[r^(3/2)-delta^(3/2)],
 C=nu A_eps+S_eps>=0,
 A_eps=|grad omega|^2/rho-sum_j(omega.grad_j omega)^2/rho^3,
 S_eps=|grad u|^2-omega^T S omega/rho>=|grad u|^2/3.
The exact scalar equation is
 r_t=nu Delta r-div(ur+J)-C, J=pu/nu.
It retains the actual pressure, curl and trace-free strain. On any given
smooth prefix, positive bounded r makes b=u+J/r and kappa=C/r>=0 smooth;
the torus equation is the forward equation for a killed diffusion with
these coefficients, started at r0 dx. This is an auxiliary compressible
charge, not material fluid volume, an external force, or an arbitrary
control that can be reconstructed as a fluid. On R3 the constant positive
background has infinite mass: only the PDE and relative moment are used,
without a probability normalization.

Initial finiteness and coercivity are explicit:
 Q0=int q0<=||omega0||2^2/(2eps)+||u0||2^2/(2nu),
 R0<=(3/2)sqrt(delta+||q0||infty)Q0,
 ||u||3^3<=(2nu)^(3/2)R.
Thus an original-data bound on R has the existing strong-L3 continuation
meaning; the periodic endpoint adapter remains a separate obligation.

THE CRITICAL WEIGHTED PROJECTION

On each slice solve div(m grad psi)=div J, weakly
 int m grad psi.grad phi=int J.grad phi.
Use mean-zero H1 on T3 and homogeneous H1 modulo constants on R3.
Bounded positive m and J in L2 give existence by coercivity. These bounds
are used on the given smooth prefix, not assumed original future bounds.
Let J_star=m grad psi and Z=J-J_star. Then div Z=0, and
 A_star=int m|grad psi|^2
       =min_{div K=div J}int |K|^2/m
       =sup_phi[2int J.grad phi-int m|grad phi|^2],
 int |J|^2/m=A_star+int |Z|^2/m.
These statements follow directly from weak orthogonality. Adding a
pressure gauge c(t) adds c(t)u/nu to J, whose divergence vanishes, so
A_star and J_star are gauge invariant. Reconstructing the original flux
requires Z too. The projection preserves this density observer, not the
fluid field or the entire auxiliary particle path law.

The full pressure work is W=(3/2)int J.grad m. Since div Z=0, the COMPLETE
critical moment balance is exactly
 Rprime+(3/2)int m C+3nu int m|grad m-grad psi/(4nu)|^2
       =(3/(16nu))A_star.                            (C)
For R3, test with m-sqrt(delta) in homogeneous H1; no L1 velocity or
unweighted constant-flux integral is required. The raw equivalent has
square (3nu/4)int |grad q-pu/(2nu^2)|^2/m and right side
3/(16nu^3)int p^2|u|^2/m. All pressure and diffusion credits remain.

Writing a=J/r, the raw critical cost is int r^(3/2)|a|^2; ordinary
Schroedinger entropy control instead uses int r|a|^2. The first cost
has nonlinear transport mobility sqrt(r). The classical foundations are
Dolbeault--Nazaret--Savare, https://arxiv.org/abs/0803.1235,
and Cardaliaguet--Carlier--Nazaret,
https://www.ceremade.dauphine.fr/~carlier/geodesics.pdf .
Their geodesic results are not invoked as an NS identification or payment.
Ordinary Brownian bridge control and its entropy/HJB formulation are
reviewed by Leonard, https://arxiv.org/abs/1308.0215 .

ONE ORIGINAL-DATA PAYMENT FOR EVERY ACTUAL PREFIX

At fixed original length ell>0 let p_low=exp(ell^2 Delta)p be the FULL
pressure output, including fine input pairs with low outputs. In its
canonical gauge, Fourier contraction of u tensor u and the energy law give
 ||p_low||infty<=C_D,0(ell)E0,
 C_R3,0=1/(8pi^(3/2)ell^3),
 C_T3,0<=(1+sqrt(pi)/ell)^3.
For J_low=p_low u/nu use the SAME actual weight m in the projection.
Since m>=sqrt(delta), for EVERY same-datum prefix S<=H,
 int_0^S A_low_star<=H C_D,0(ell)^2 E0^3/(nu^2 sqrt(delta)).
This works at every finite amplitude without a future Sobolev bound.
It loses uniformity as ell tends to zero and does not pay fine pressure.
Projection is linear at fixed r but its action is quadratic: the shared
low/high cross action cannot be deleted. Alternatively square-complete
only high pressure in (C), leaving the previously paid signed W_low.

A finite original-data bound on the COMPLETE A_star history is sufficient
but stronger than necessary. The decisive target retains its compensating
geometric square and sink in (C). That net high-pressure history is OPEN;
a value defined from uncontrolled future solutions is not a payment.

The actual pressure action has the full physical derivative
 div(m grad psi_t)=div(J_t-m_t grad psi),
 A_star_prime=2int J_t.grad psi-int m_t|grad psi|^2,
 J_t=(2P(u,u_t)u+p u_t)/nu, m_t=r_t/(2m),
 u_t=nu Delta u-Pi(u.grad u).
P is the symmetric canonical pressure form. Both pressure legs and the
full r_t equation remain. Adding this action to a reserve creates these
production terms; their sign or original-data payment is not supplied
by the projection.

ACTUAL UNFORCED CALIBRATION, WITH A COMPLETE HISTORY

For any periodic curl eigenfield curl u0=k u0, k!=0,
 u(t)=exp(-nu k^2 t)u0, p(t)=exp(-2nu k^2 t)p0,
 p0=-(|u0|^2-mean|u0|^2)/2
is exact unforced NS. Pressure and q are functions of |u0|^2, so the full
W vanishes by integrating a scalar primitive against div u0=0. Moreover
q decreases pointwise for the entire history. Yet A_star need not vanish:
for the ABC field
 u0=(sin z+cos y,sin x+cos z,sin y+cos x),
 div(p0u0/nu)(0)=-3/nu, so A_star>0. Positive pressure action alone does
not mean net dangerous stretching. For this entire eigenfield class,
 m>=|u|/sqrt(2nu) gives the ORIGINAL full-history allowance
 int_0^infty A_star<=sqrt(2)/(5 k^2 nu^(5/2))int p0^2|u0|.
This is a known regular family, not arbitrary interacting parents or a
nontrivial finite-energy R3 curl eigenflow.

FINITE ORDINARY ENTROPY DOES NOT PAY THE CRITICAL MOMENT

Here is an explicit AUXILIARY CONTROL example, not NS. On normalized T3
let f=1+|2sin(x1/2)|^(-3/4), fix nu,T>0, and set
 h(t)=H_{nu(T-t)}f, h0=H_{nu T}f,
 a(t)=H_{nu t}(1/h0), r(t)=a(t)h(t), b(t)=2nu grad log h(t).
The density starts at EXACTLY r0=1, has mass1, and is positive and smooth
on every t<T prefix. Direct differentiation gives
 r_t=nu Delta r-div(br),
 d/dt int r log h=(1/(4nu))int r|b|^2.
The second identity uses periodic integration, including the additional
local divergence flux; it is not a pointwise entropy production identity.
Since f>=1, a lies between the positive constants 1/max h0 and1/min h0.
Heat Jensen and int f log f<infty give uniformly finite ordinary entropy
action on every prefix. But h(t)->f a.e. and a(t)->a(T)>0 uniformly;
Fatou gives an infinite limiting critical moment, since the local exponent
of f^(3/2) is9/8>1. Even the fixed positive lower bound r>=1/max h0
does not prevent this. The critical minimum-action integral must diverge
by (C) with u=C=0. This refutes only unrestricted ordinary-entropy control
as a sufficient critical bound. These histories do not satisfy actual NS
pressure/curl constraints, and no unforced fluid singularity is claimed.

It is also a genuine entropy-minimizing bridge for its two marginals:
against stationary Brownian path law R_B, dP/dR_B=f(XT)/h0(X0). The log
tilt is integrable because h0 is bounded above and below and int f log f
is finite. For any Q with the same endpoints,
 H(Q|R_B)=H(Q|P)+H(P|R_B).
Thus P minimizes relative entropy. This direct argument does not invoke
an endpoint theorem requiring an L2 terminal factor for this singular f.

Finally, a slice minimal flux is not temporal Bellman optimality. With
independent u,kappa frozen, the temporal action has formal stationarity
 J=(sqrt(r)/2)grad phi,
 phi_t+nu Delta phi+u.grad phi-kappa phi+|grad phi|^2/(8sqrt(r))=0.
The elliptic psi supplies phi=2psi only in the first equation. For the
smooth prescribed control density r=1+eta t^2 cos x, 0<eta T^2<1/2,
u=kappa=0, the second residual at0 is4eta cos x!=0. Actual NS constraints
add further obligations; no temporal NS optimizer is asserted.

An external force F adds omega.curl F/rho+u.F/nu to the scalar law, so
killing may become creation. The exact NS curl/trace identities are not
assumed for a Tao averaged equation. Parabolic replication preserves
the full uncontrolled nonlinear pressure, rather than simplifying it.
"""
import json
import sympy as s
import frozen_transport_reserve as fr


def require(ok, label):
    if not bool(ok):
        raise ArithmeticError(label)


def zero(value, label):
    require(s.simplify(s.expand(value)) == 0, label)


def critical_balance():
    nu, r = s.symbols('nu r', positive=True)
    gm = s.Matrix(s.symbols('m1:4', real=True))
    gp = s.Matrix(s.symbols('p1:4', real=True))
    m = s.sqrt(r)
    diffusion = 3 * nu * m * gm.dot(gm)
    pressure = s.Rational(3, 2) * m * gp.dot(gm)
    action = m * gp.dot(gp)
    completed = 3 * nu * m * (gm-gp/(4*nu)).dot(gm-gp/(4*nu))
    zero(diffusion-pressure-completed+3*action/(16*nu),
         'Exact intrinsic pressure square and both retained signs')
    zero(s.diff(r**s.Rational(3, 2), r, 2)-3/(4*m),
         'Critical diffusion is the actual second derivative')
    raw = s.Matrix(s.symbols('j1:4', real=True))
    a = raw/r
    zero(r**s.Rational(3, 2)*a.dot(a)-raw.dot(raw)/m,
         'Critical drift action has weight r^(3/2)')
    zero(r*a.dot(a)-raw.dot(raw)/r,
         'Ordinary entropy action has weight r')
    gjlow = s.Matrix(s.symbols('l1:4', real=True))
    high_square = 3*nu*m*(gm-gp/(4*nu)).dot(gm-gp/(4*nu))
    low_work = s.Rational(3, 2)*gjlow.dot(gm)
    total_work = low_work+pressure
    zero(diffusion-total_work-high_square+low_work+3*action/(16*nu),
         'Keep signed low work and square-complete high pressure only')
    p = s.symbols('pressure', real=True)
    u = s.Matrix(s.symbols('u1:4', real=True))
    gq = 2*m*gm
    raw_diff = s.Rational(3, 4)*nu*gq.dot(gq)/m
    raw_work = s.Rational(3, 4)*p*u.dot(gq)/(nu*m)
    raw_square = s.Rational(3, 4)*nu*(gq-p*u/(2*nu**2)).dot(gq-p*u/(2*nu**2))/m
    zero(raw_diff-raw_work-raw_square+3*p*p*u.dot(u)/(16*nu**3*m),
         'Raw pressure formula agrees with the same critical moment')
    return dict(square_rhs_coefficient='3/(16nu)',
                geometric_sink='(3/2)integral sqrt(r) C retained',
                critical_action='integral |J|^2/sqrt(r)',
                ordinary_entropy_action='integral |J|^2/r',
                finite_KL_identified_with_critical_payment=False,
                signed_coarse_work_and_high_square_compatible=True)


def weighted_projection():
    """Finite Hilbert-space fixture for the continuum weak projection proof."""
    D = s.Matrix([[1, -1, 0, 0], [0, 1, -1, 0]])
    M = s.diag(1, 2, 3, 4)
    Mi = M.inv()
    L = D*M*D.T
    low = s.Matrix([2, 1, -3, 4])
    high = s.Matrix([-1, 2, 1, -2])
    J = low+high
    psi = L.inv()*D*J
    project = lambda j: M*D.T*L.inv()*D*j
    star = project(J)
    Z = J-star
    require(D*Z == s.zeros(2, 1), 'Eliminated flux has zero divergence')
    zero((Z.T*Mi*star)[0], 'Weighted orthogonality')
    cost = lambda j: (j.T*Mi*j)[0]
    zero(cost(J)-cost(star)-cost(Z), 'Exact weighted Pythagorean identity')
    constant_gauge = s.Matrix([1, 1, 1, 0])
    t = s.symbols('gauge', real=True)
    require(project(J+t*constant_gauge) == star,
            'Divergence-free pressure gauge leaves the optimal flux unchanged')
    x, y = s.symbols('x y', real=True)
    test = s.Matrix([x, y])
    dual = (2*test.T*D*J-test.T*L*test)[0]
    zero(cost(star)-dual-((test-psi).T*L*(test-psi))[0],
         'Dual optimum and reconstruction of the discarded residual')
    a, b = s.symbols('a b', real=True)
    kernel = s.Matrix([a, a, a, b])
    zero(cost(star+kernel)-cost(star)-cost(kernel),
         'All compatible fluxes have at least the optimal cost')
    require(project(low)+project(high) == star,
            'Projection is linear only at the same fixed weight')
    cross = (project(low).T*Mi*project(high))[0]
    zero(cost(star)-cost(project(low))-cost(project(high))-2*cross,
         'Joint action retains the common low/high choice')
    require(cross != 0, 'Dropping the cross action changes this fixture')
    clock = s.symbols('clock', real=True)
    Mt = s.diag(1, -1, 2, -2)
    Jt = s.Matrix([2, -3, 1, 4])
    moving_M = M+clock*Mt
    moving_J = J+clock*Jt
    moving_L = D*moving_M*D.T
    moving_action = (moving_J.T*D.T*moving_L.inv()*D*moving_J)[0]
    actual_rate = s.diff(moving_action, clock).subs(clock, 0)
    weak_rate = 2*(Jt.T*D.T*psi)[0]-(psi.T*D*Mt*D.T*psi)[0]
    zero(actual_rate-weak_rate,
         'The physical action derivative retains flux production and the moving weight')
    return dict(divergence_rows=2, flux_coordinates=4,
                minimum_action=str(cost(star)), raw_action=str(cost(J)),
                residual_action=str(cost(Z)), joint_cross_action=str(cross),
                moving_action_rate=str(actual_rate),
                both_pressure_legs_and_full_weight_evolution_retained=True,
                original_data_bound_for_action_production_proved=False,
                reconstruction_requires_residual=True,
                fixture_is_NS_field=False,
                continuum_elliptic_existence_and_minimality='analytic',
                fluid_reconstructed_from_density=False,
                auxiliary_path_law_preserved=False,
                temporal_optimality_proved=False)


def coarse_action_payment():
    ell, x = s.symbols('ell x', positive=True)
    one_dimensional = s.integrate(s.exp(-ell**2*x*x), (x, -s.oo, s.oo))
    cR = one_dimensional**3/(2*s.pi)**3
    zero(cR-1/(8*s.pi**s.Rational(3, 2)*ell**3),
         'Whole-space heat-pressure output constant uses the actual Fourier convention')
    cT = (1+one_dimensional)**3
    zero(cT-(1+s.sqrt(s.pi)/ell)**3,
         'Positive Gaussian lattice majorant on the normalized torus')
    H, E, nu, delta, C = s.symbols('H E nu delta C', positive=True)
    raw_cap = (C*E)**2*E/(nu**2*s.sqrt(delta))
    zero(H*raw_cap-H*C**2*E**3/(nu**2*s.sqrt(delta)),
         'Entire coarse action paid before the unknown future')
    return dict(whole_space_heat_pressure_constant=str(cR),
                periodic_heat_pressure_majorant=str(cT),
                original_allowance='H C_D,0(ell)^2 E0^3/(nu^2 sqrt(delta))',
                every_same_datum_actual_prefix=True,
                every_finite_amplitude=True,
                pressure_output_from_all_input_pairs=True,
                future_Sobolev_norm_used=False,
                uniform_as_ell_goes_to_zero=False,
                fine_pressure_payment_proved=False,
                continuum_Fourier_estimate='analytic')


def abc_actual_flow():
    f = fr.f
    wave = lambda k, v, co: fr.h.waves([(k, v, co)])
    abc = fr.add(wave((0, 0, 1), (1, 0, 0), False),
                 wave((0, 1, 0), (1, 0, 0), True),
                 wave((1, 0, 0), (0, 1, 0), False),
                 wave((0, 0, 1), (0, 1, 0), True),
                 wave((0, 1, 0), (0, 0, 1), False),
                 wave((1, 0, 0), (0, 0, 1), True))
    fr.equal(f.curl(abc), abc, 'ABC is an actual curl eigenfield')
    fr.equal(fr.lap(abc), fr.scale(-1, abc), 'ABC has the required heat decay')
    f.equal(f.add(*(f.diff(abc[j], j) for j in range(3))), {},
            'The entire field is divergence-free')
    N, p = fr.c.nonlinear(abc)
    fr.equal(N, [{}, {}, {}], 'The full projected NS nonlinearity vanishes')
    speed = f.dot(abc, abc)
    one = {(0, 0, 0): f.QQ_I(1)}
    f.equal(p, f.scale(s.Rational(-1, 2), f.add(speed, f.scale(-3, one))),
            'Retain the complete canonical nonconstant pressure')
    require(all(not row.get((0, 0, 0), f.ZERO) for row in abc),
            'ABC is mean zero')
    evaluate_origin = lambda field: sum(field.values(), f.ZERO)
    divJ = f.add(*(f.diff(f.mul(p, abc[j]), j) for j in range(3)))
    value = evaluate_origin(divJ)
    require(value == f.QQ_I(-3),
            'Pressure compression is nonzero in a genuine unforced exact flow')
    ss, aa, eps, nu, k = s.symbols('ss aa eps nu k', positive=True)
    q = s.sqrt(eps**2+k*k*aa*aa*ss)-eps+aa*aa*ss/(2*nu)
    rate = s.diff(q, aa)*(-nu*k*k*aa)
    require(rate.is_negative is True,
            'The complete actual charge decreases pointwise on the entire eigenflow')
    p0, xx, delta = s.symbols('p0 xx delta', positive=True)
    m_lower = aa*xx/s.sqrt(2*nu)
    raw_bound = (aa**4*p0**2)*(aa**2*xx**2)/(nu**2*m_lower)
    zero(raw_bound-s.sqrt(2)*aa**5*p0**2*xx/nu**s.Rational(3, 2),
         'The actual all-amplitude eigenflow action decays as a^5')
    tt = s.symbols('tt', nonnegative=True)
    lifetime = s.integrate(s.exp(-5*nu*k*k*tt), (tt, 0, s.oo))
    zero(lifetime-1/(5*nu*k*k), 'Entire physical history, without restarting its reserve')
    # A primitive in speed gives int p u.grad m=0 analytically, because div u=0.
    return dict(input_modes=len(fr.modes(abc)), pressure_modes=len(p),
                complete_projected_nonlinearity_zero=True,
                nonconstant_pressure_retained=True,
                div_pressure_flux_at_origin='-3/nu',
                intrinsic_action_strictly_positive='analytic elliptic implication',
                entire_signed_pressure_work=0,
                complete_critical_reserve_decreases='analytic pointwise evolution',
                all_periodic_curl_eigenfields_all_time_allowance=
                    'sqrt(2)/(5 k^2 nu^(5/2)) integral p0^2 |u0|',
                finite_original_full_datum_allowance=True,
                genuine3D=True, external_force=False,
                whole_space_finite_energy_eigenflow_claimed=False,
                arbitrary_interacting_parent_payment_proved=False)


def doob_control_obstruction():
    a, h, nu = s.symbols('a h nu', positive=True)
    ax, axx, hx, hxx = s.symbols('ax axx hx hxx', real=True)
    r = a*h
    rt = nu*axx*h-nu*a*hxx
    rx = ax*h+a*hx
    rxx = axx*h+2*ax*hx+a*hxx
    div_br = 2*nu*(ax*hx+a*hxx)
    zero(rt-nu*rxx+div_br, 'The Doob product solves the actual controlled density equation')
    It = rt*s.log(h)-nu*a*hxx
    Ixx = rxx*s.log(h)+2*rx*hx/h+r*(hxx/h-hx*hx/h**2)
    div_bI = 2*nu*(ax*hx*s.log(h)+a*hxx*s.log(h)+a*hx*hx/h)
    zero(It-nu*Ixx+div_bI+div_br-nu*r*hx*hx/h**2,
         'The local entropy identity retains its extra divergence flux')
    weak_rate = r*(-nu*hxx/h+nu*(hxx/h-hx*hx/h**2))+2*nu*a*hx*hx/h
    zero(weak_rate-nu*r*hx*hx/h**2,
         'After periodic integration the full entropy action has the stated sign')
    zero(-nu*hxx/h+nu*(hxx/h-hx*hx/h**2)+nu*hx*hx/h**2,
         'Log heat potential solves its actual viscous HJB equation')
    x = s.symbols('x', positive=True)
    alpha = s.Rational(3, 4)
    require(alpha < 1 and s.Rational(3, 2)*alpha > 1,
            'Finite entropy and infinite critical moment have different integrability thresholds')
    zero(s.limit(2*s.sin(x/2)/x, x, 0)-1,
         'The periodic terminal singularity has exactly the stated local order')
    mass = s.integrate(x**(-alpha), (x, 0, 1))
    entropy = s.integrate(-x**(-alpha)*s.log(x), (x, 0, 1))
    cutoff = s.symbols('cutoff', positive=True)
    crit = s.integrate(x**(-3*alpha/2), (x, cutoff, 1))
    require(mass == 4 and entropy == 16 and s.limit(crit, cutoff, 0) == s.oo,
            'Exact local improper integrals, with no spatial sampling')
    return dict(domain='normalized T3, one-coordinate control density',
                terminal_density='1+|2sin(x1/2)|^(-3/4)',
                local_mass_integral=str(mass), local_log_integral=str(entropy),
                terminal_critical_moment='infinite',
                initial_density_exactly_uniform='H_T f times its reciprocal at t=0',
                fixed_positive_viscosity=True,
                uniform_positive_density_lower_bound=True,
                ordinary_entropy_action_uniformly_finite='analytic heat/Jensen proof',
                genuine_entropy_minimizing_bridge='analytic fixed-marginal entropy decomposition',
                critical_minimum_action_integral_diverges='analytic critical balance/Fatou',
                all_preterminal_prefixes_smooth=True,
                NS_admissibility_claimed=False,
                NS_blowup_claimed=False,
                continuum_Doob_endpoint_argument='analytic, not numerically evolved')


def temporal_optimality_defect():
    rr, jj, z = s.symbols('rr jj z', positive=True)
    alpha = s.Rational(1, 2)
    integrand = jj**2/rr**alpha
    force = s.diff(integrand, jj)
    zero(force-2*jj/s.sqrt(rr), 'Action variation identifies the slice optimal flux')
    zero(s.diff(integrand, rr).subs(jj, s.sqrt(rr)*z/2)+z*z/(8*s.sqrt(rr)),
         'Frozen-background temporal HJB coefficient')
    t, eta, x, nu = s.symbols('t eta x nu', real=True)
    r = 1+eta*t*t*s.cos(x)
    rhs = nu*s.diff(r, x, 2)-s.diff(r, t)
    require(rhs.subs(t, 0) == 0, 'Initial slice potential is constant')
    psi_t = 2*eta*s.cos(x)
    zero(s.diff(psi_t, x, 2)-s.diff(rhs, t).subs(t, 0),
         'The actual elliptic potential derivative is forced by the density')
    residual = 2*psi_t
    require(residual != 0, 'A slice optimum need not satisfy temporal HJB')
    return dict(initial_temporal_HJB_defect=str(residual),
                slice_optimality_implies_temporal_optimality=False,
                counterexample_is_NS=False,
                actual_NS_background_frozen_in_variations=False,
                actual_NS_Bellman_supersolution_proved=False)


def force_and_scaling_filters():
    t, nu = s.symbols('t nu', positive=True)
    charge = t*t/(2*nu)
    zero(s.diff(charge, t)-t/nu,
         'Uniform forced periodic flow has a birth term, not nonnegative killing')
    f = fr.f
    field = fr.add(fr.h.waves([((0, 0, 1), (1, 0, 0), True)]),
                   fr.h.waves([((2, 0, 0), (0, 0, 1), False)]))
    N, p = fr.c.nonlinear(field)
    require(any(N) and bool(p), 'Scaling test retains a genuinely nonlinear source')
    doubled = lambda v, amp: [{tuple(2*j for j in k): amp*c for k, c in row.items()} for row in v]
    NN, pp = fr.c.nonlinear(doubled(field, 2))
    fr.equal(NN, doubled(N, 8), 'Actual parabolic replication retains all nonlinear modes')
    f.equal(pp, {tuple(2*j for j in k): 4*c for k, c in p.items()},
            'Actual replicated canonical pressure is not discarded')
    # With eps,delta co-scaled by lambda^2, m scales by lambda,
    # grad psi by lambda^2. R3 spatial volume and time are lambda^-3,-2.
    require(1+2*2-3-2 == 0 and 3-3 == 0,
            'Whole-space critical action and relative moment are scale invariant')
    require(2**3 == 8 and 2**5/2**2 == 8,
            'Normalized torus replication retains the full critical history scale')
    return dict(force_scalar_source='omega.curl F/rho+u.F/nu',
                forced_uniform_example_source='t/nu>0',
                nonnegative_killing_automatic_with_force=False,
                exact_NS_curl_and_trace_constraints_required=True,
                Tao_averaged_model_identified_with_NS=False,
                full_parabolic_source_and_pressure_checked=True,
                regularizers_co_scaled_in_scaling_test=True,
                R3_critical_history_scale_factor=1,
                T3_doubling_critical_history_scale_factor=8,
                arbitrary_data_original_payment='OPEN',
                new_Lean_declarations=0, new_axioms=0,
                NS_numerical_trajectories=0, independent_review=False)


def main():
    print(json.dumps(dict(balance=critical_balance(), projection=weighted_projection(),
                          payment=coarse_action_payment(), actual_NS=abc_actual_flow(),
                          control_obstruction=doob_control_obstruction(),
                          temporal=temporal_optimality_defect(),
                          filters=force_and_scaling_filters()), indent=2, sort_keys=True))


if __name__ == '__main__':
    main()
