#!/usr/bin/env python3
"""Exact fixtures for a positive Green potential and its unpaid history.

The actual local density reuses Qian's vorticity--energy balance. Kernel
identities, full NS tangents and algebraic constants are checked here.
Positivity of the resolvent, optimization, local PDE existence and the
short-time conclusions are analytic arguments in README.md, not Lean
certificates. No Fourier evolution is truncated or numerically simulated.
"""

import json

import sympy as s

from solenoidal_geometric_cost import (
    f, pm, Q, add, scale, cross, harmonic, projection, eqv,
    velocity_time_jets,
)
from vorticity_direction_payment import magnitude_jet, reserve_slack, helical_heat, zero


def resolvent(field):
    """The positive periodic (1-Delta)^(-1), with normalized volume."""
    return f.clean({k: a / (1 + sum(j*j for j in k))
                    for k, a in field.items()})


def constant(value):
    return {f.ORIGIN: Q(value)} if value else {}


def coefficient_bound(field):
    return sum(abs(a.x) + abs(a.y) for a in field.values())


def kernel_and_path():
    radius, kappa, nu, t = s.symbols('radius kappa nu t', positive=True)
    kernel = s.exp(-kappa*radius)/(4*s.pi*radius)
    zero(s.diff(kernel, radius, 2) + 2*s.diff(kernel, radius)/radius
         - kappa**2*kernel, 'Yukawa equation off the pole')
    zero(s.limit(-4*s.pi*radius**2*s.diff(kernel, radius), radius, 0)-1,
         'unit distributional source at the pole')
    zero(s.integrate(4*s.pi*radius**2*kernel, (radius, 0, s.oo))
         - kappa**-2, 'positive kernel mass')
    zero(s.integrate(4*s.pi*radius**2*kernel**2, (radius, 0, s.oo))
         - 1/(8*s.pi*kappa), 'whole-space L2 kernel norm squared')
    R, rho, cost, flux, motion = s.symbols('R rho cost flux motion', real=True)
    rate = nu*kappa**2*R + flux - nu*rho - cost
    discount = s.exp(-nu*kappa**2*t)
    zero(discount*(rate+motion) + s.diff(discount, t)*R
         + discount*(nu*rho+cost) - discount*(flux+motion),
         'complete discounted moving-pole identity')
    return {
        'kernel_L2_squared': '1/(8*pi*kappa)',
        'complete_rate': 'R_t+nu*rho+G*mu=nu*kappa^2*R-div(G*j)',
        'unpaid': 'signed flux plus observer velocity dot grad(R)',
    }


def transported_occupation():
    """Local duality, before integration and removal of divergence terms."""
    nu = s.symbols('nu', positive=True)
    rho, W, p, mu, source = s.symbols('rho W p mu source', real=True)
    dr = s.symbols('dr0:3', real=True)
    dW = s.symbols('dW0:3', real=True)
    dp = s.symbols('dp0:3', real=True)
    u = s.symbols('u0:3', real=True)
    lap_r, lap_W = s.symbols('lap_r lap_W', real=True)
    u_dr, u_dW, u_dp = (sum(u[j]*v[j] for j in range(3)) for v in (dr, dW, dp))
    rho_rate = nu*lap_r-u_dr-u_dp/(s.sqrt(2)*nu)-mu
    W_rate = -u_dW-nu*lap_W-source
    # div(u)=0. The two mixed diffusion-gradient products cancel.
    div_diffusion = W*lap_r-rho*lap_W
    div_transport = W*u_dr+rho*u_dW
    div_pressure = W*u_dp+p*u_dW
    zero(rho_rate*W+rho*W_rate-nu*div_diffusion+div_transport
         +div_pressure/(s.sqrt(2)*nu)-p*u_dW/(s.sqrt(2)*nu)
         +mu*W+rho*source, 'actual transported occupation duality')
    return {
        'adjoint': '-W_t-u.grad(W)-nu*Delta(W)=phi, W(S)=0',
        'identity': 'integral phi*rho+integral W*mu=integral W(0)*rho0+integral p*u.grad(W)/(sqrt(2)*nu)',
        'initial_term_upper': 'S*||rho0||_infty, since integral W(0)=S',
        'unpaid': 'signed pressure work <= theta*integral W*mu + B(u0,nu,H)',
        'scope': 'conditional reduction; no such uniform original-data B is proved',
    }


def pressure_source_coercivity():
    """Sharp trace-free geometric bound used before any kernel estimate."""
    x, y = s.symbols('x y', nonnegative=True)
    c = s.sqrt(s.Rational(2, 3))
    P = x*x+y*y-2*c*x*y
    difference = x*x-y*y
    zero(P**2-(1-c*c)*difference**2-(c*(x*x+y*y)-2*x*y)**2,
         'pressure-source coercivity as a nonnegative square')
    e = s.Matrix([2, 3, 6])/7
    trace_free_projector = e*e.T-s.eye(3)/3
    zero(sum(a*a for a in trace_free_projector)-s.Rational(2, 3),
         'trace-free directional strain constant')
    for sign in (-1, 1):
        radius = s.sqrt(6)*(s.sqrt(3)+sign)
        q = 6-radius**2/2
        J = (6+radius**2/2)/s.sqrt(2)-2*radius
        zero(J-(-sign)*q/s.sqrt(6), ('sharp aligned-strain endpoint', sign))
    return {
        'pointwise_bound': '|tr((grad u)^2)| <= sqrt(6)*J_delta <= sqrt(6)*mu',
        'pressure_source': '-Delta p=tr((grad u)^2)',
        'signed_rewrite': 'integral p*u.grad W=integral q*(-Delta)^(-1)div(u W)',
        'remaining_issue': 'the inverse-gradient transport potential is not bounded by W uniformly over arbitrary histories',
    }


def datum(c):
    return [f.add(harmonic((0, 1, 0), 'cos'),
                  harmonic((0, 0, 1), 'cos')), {},
            f.add(harmonic((1, 0, 0), 'cos'),
                  f.scale(c, f.mul(harmonic((1, 0, 0)),
                                   harmonic((0, 1, 0), 'cos'))))]


def at_corners(field, epsilon):
    """Restrict y,z to 0 together or to pi together, retaining exact x."""
    result = {}
    for k, value in field.items():
        sign = -1 if epsilon < 0 and (k[1]+k[2]) % 2 else 1
        key = (k[0], 0, 0)
        result[key] = result.get(key, f.ZERO) + sign*value
    return f.clean(result)


def phase_case(c):
    u = datum(c)
    w = f.curl(u)
    nonlinear = projection(cross(u, w))
    jets, pressures = velocity_time_jets(u, Q(1), 2)
    eqv(jets[1], add(nonlinear, [f.lap(p) for p in u]),
        ('actual NS tangent with viscosity one', c))
    f.equal(pm.divergence(u), {}, ('literal incompressibility', c))
    sine = [harmonic(k) for k in ((1, 0, 0), (0, 1, 0), (0, 0, 1))]
    cosine = [harmonic(k, 'cos') for k in ((1, 0, 0), (0, 1, 0), (0, 0, 1))]
    sx, sy, sz = sine
    cx, cy, cz = cosine
    expected_n = [f.scale(Q(c)/3, f.mul(f.mul(sx, sz), cy)),
                  f.scale(-2*Q(c)/3, f.mul(f.mul(sy, sz), cx)),
                  f.add(f.mul(sx, cy), f.scale(-c, f.mul(cx, f.mul(cy, cy))),
                        f.scale(-Q(c)/3, f.mul(cx, f.mul(cy, cz))))]
    eqv(nonlinear, expected_n, ('complete nonlinear source', c))
    expected_p = f.mul(f.add(sx, f.scale(-2*Q(c)/3, f.mul(cx, cy))), sz)
    f.equal(pressures[0], expected_p, ('canonical mean-zero pressure', c))
    B = f.jac(u)
    strain = [[f.scale(Q(1)/2, f.add(B[i][j], B[j][i]))
               for j in range(3)] for i in range(3)]
    q = f.add(*(f.mul(entry, entry) for row in strain for entry in row),
              f.scale(-Q(1)/2, f.dot(w, w)))
    f.equal(q, f.scale(-1, f.lap(pressures[0])),
            ('actual local pressure source retains strain and vorticity', c))

    K = resolvent(f.dot(u, u))
    T = resolvent(f.scale(2, f.dot(u, nonlinear)))
    X = harmonic((2, 0, 0), 'cos')
    Y2 = harmonic((0, 2, 0), 'cos')
    Z2 = harmonic((0, 0, 2), 'cos')
    S = harmonic((2, 0, 0))
    expected_K = f.add(constant(Q(7)/4), f.scale(Q(1)/20, X),
                       f.scale(Q(3)/20, Y2), f.scale(Q(1)/10, Z2),
                       f.scale(Q(2)/3, f.mul(cy, cz)),
                       f.scale(Q(c)/6, f.mul(S, cy)),
                       f.scale(-Q(1)/36, f.mul(X, Y2)))
    f.equal(K, expected_K, ('entire kinetic potential', c))
    for epsilon in (-1, 1):
        expected_T = f.add(f.scale(-Q(13)*epsilon/630, S),
                           f.scale(-Q(113)*c/315, X), constant(-Q(c)/9))
        f.equal(at_corners(T, epsilon), expected_T,
                ('source at both extremizing corners', c, epsilon))
    # The full local equation has its complete resolvent multiplier.
    f.equal(f.add(K, f.scale(-1, f.lap(K))), f.dot(u, u),
            ('no omitted mode in the resolvent equation', c))
    energy = pm.mean(f.dot(u, u))
    enstrophy = pm.mean(f.dot(w, w))
    stretching = pm.mean(f.dot(w, f.matvec(f.jac(u), w)))
    if (energy, enstrophy, stretching) != (Q(7)/4, Q(2), Q(c)/4):
        raise AssertionError(('physical energy and stretching', c))
    if 2*pm.mean(f.dot(u, jets[1])) != -2*enstrophy:
        raise AssertionError('physical kinetic energy must decrease')
    vorticity_diffusion = pm.mean(f.dot(f.curl(w), f.curl(w)))
    if vorticity_diffusion != Q(5)/2:
        raise AssertionError('complete vorticity diffusion cost')
    if 2*pm.mean(f.dot(w, f.curl(jets[1]))) != Q(c)/2-5:
        raise AssertionError('actual enstrophy derivative includes viscosity')
    doubled = [{tuple(2*j for j in k): 2*a for k, a in p.items()} for p in u]
    doubled_n = projection(cross(doubled, f.curl(doubled)))
    eqv(doubled_n, [{tuple(2*j for j in k): 8*a for k, a in p.items()}
                    for p in nonlinear], ('complete doubled-flow source', c))
    doubled_density = {tuple(2*j for j in k): 4*a for k, a in f.dot(u, u).items()}
    doubled_potential = {k: a/(4+sum(j*j for j in k))
                         for k, a in doubled_density.items()}
    f.equal(doubled_potential, {tuple(2*j for j in k): a for k, a in K.items()},
            ('critical resolvent scaling retains the full dynamics', c))

    component_lipschitz = [sum((abs(a.x)+abs(a.y))*abs(k[j])
                              for k, a in T.items()) for j in range(3)]
    bounds = {
        'vorticity': sum(coefficient_bound(p) for p in w),
        'curl_nonlinear': sum(coefficient_bound(p) for p in f.curl(nonlinear)),
        'lap_vorticity': sum(coefficient_bound(f.lap(p)) for p in w),
        'viscous_kinetic_potential': coefficient_bound(
            resolvent(f.dot(u, [f.lap(p) for p in u]))),
    }
    if bounds != dict(vorticity=Q(5), curl_nonlinear=Q(6),
                      lap_vorticity=Q(7), viscous_kinetic_potential=Q(589)/180):
        raise AssertionError(('uniform derivative bounds', bounds))
    if any(bound >= 2 for bound in component_lipschitz):
        raise AssertionError('global component Lipschitz bounds are required')
    return {
        'phase': c, 'velocity_norm_squared': str(energy),
        'vorticity_norm_squared': str(enstrophy),
        'signed_stretching': str(stretching),
        'actual_initial_vorticity_norm_rate': f'{c}*a^3/2-5*nu*a^2',
        'kinetic_potential_maximum': '8/3+sqrt(229)/90',
        'Euler_potential_rate_at_every_maximum':
            f'{-c}*(1/9+647/(630*sqrt(229)))',
        'component_Lipschitz_bounds': list(map(str, component_lipschitz)),
        'uniform_bounds': {key: str(value) for key, value in bounds.items()},
        'complete_velocity_mode_counts': [len(set().union(*(p.keys() for p in v)))
                                          for v in jets],
        'pressure_mode_counts': list(map(len, pressures)),
    }, K


def nonlinear_operator_filter():
    """Energy-conserving nonlinear changes still alter the local balance."""
    u = datum(-1)
    w = f.curl(u)
    force = projection(cross(u, w))
    curl_force = f.curl(force)
    at_origin = lambda field: sum(field.values(), f.ZERO)
    kinetic_work = pm.mean(f.dot(u, force))
    if kinetic_work != 0:
        raise AssertionError('the added nonlinear operator preserves global energy')
    w2 = s.Rational(at_origin(f.dot(w, w)).x)
    curl_work = s.Rational(at_origin(f.dot(w, curl_force)).x)
    work = s.Rational(at_origin(f.dot(u, force)).x)
    zero(curl_work/s.sqrt(w2+1)+work/s.sqrt(2)-1/(3*s.sqrt(2)),
         'nonzero local reserve defect despite zero total energy work')
    return {
        'operator_change': 'add the actual nonlinear source once more',
        'global_energy_work': '0',
        'local_rho_defect_at_origin_nu_delta_one': '1/(3sqrt(2))',
        'scope': 'diagnostic operator change, not a claimed Tao averaged solution',
        'required_identity': 'any changed nonlinearity contributes its own curl and kinetic-work defects',
    }


def pressure_allowance_test():
    """An actual initial NS field refutes absorption with zero allowance."""
    def evaluate(field):
        value = sum((s.Rational(a.x)+s.I*s.Rational(a.y))
                    *s.exp(-s.I*s.pi*k[0]/4) for k, a in field.items())
        return s.simplify(s.expand_complex(value))

    u = datum(-1)
    w = f.curl(u)
    _, pressures = velocity_time_jets(u, Q(1), 1)
    for row in f.jac(u):
        for entry in row:
            zero(evaluate(entry), 'velocity gradient vanishes at the observation point')
    for entry in w:
        zero(evaluate(entry), 'vorticity vanishes at the observation point')
    gradient_squared = sum(evaluate(entry)**2 for row in f.jac(w) for entry in row)
    zero(gradient_squared-s.Rational(9, 2), 'complete vorticity diffusion cost')
    zero(evaluate(f.dot(u, f.grad(pressures[0])))+s.Rational(1, 3),
         'pressure from the surrounding fluid does positive local work')
    nu, amplitude = s.symbols('nu amplitude', positive=True)
    cost = nu*amplitude*gradient_squared
    pressure_work = amplitude**3/(3*s.sqrt(2)*nu)
    excess = (pressure_work-cost/2).subs(amplitude, 4*nu)
    zero(excess-nu**2*(32*s.sqrt(2)/3-9), 'modest-amplitude positive pressure excess')
    if not (s.Rational(32, 3)**2*2 > 81):
        raise AssertionError('positive short-time allowance is necessary')
    return {
        'observation_point': '(-pi/4,0,0)',
        'actual_initial_datum': 'a U_-1', 'regularization': 'delta=a^2',
        'grad_u_and_omega_at_point': 'zero',
        'mu_at_point': '9 nu a/2',
        'positive_pressure_work_at_point': 'a^3/(3sqrt(2)nu)',
        'strict_positive_excess_at_a_4nu': '(32sqrt(2)/3-9)nu^2',
        'scope': 'actual short-time adjoint pressure absorption requires a nonzero allowance; arbitrary original-data payment remains open',
    }


def pressure_tail_test():
    """Actual adjoint short-time jets defeat a pointwise tail comparison."""
    def evaluate(field):
        value = sum((s.Rational(a.x)+s.I*s.Rational(a.y))
                    *s.exp(s.I*s.pi*k[2]/2) for k, a in field.items())
        return s.simplify(s.expand_complex(value))

    u = datum(-1)
    phi = f.scale(Q(2)/3, f.mul(
        f.mul(f.add(constant(1), f.scale(-1, harmonic((1, 0, 0), 'cos'))),
              f.add(constant(1), f.scale(-1, harmonic((1, 0, 0), 'cos')))),
        f.add(constant(1), harmonic((1, 0, 0)))))
    if pm.mean(phi) != 1:
        raise AssertionError('nonnegative observation density has unit mass')
    jets, pressures = velocity_time_jets(u, Q(1), 1)
    L = lambda field: f.add(f.adv(u, field), f.lap(field))
    first = L(phi)
    second = f.add(L(first), f.adv(jets[1], phi))
    zero(evaluate(phi), 'zero initial observation weight at the pressure source')
    zero(evaluate(first), 'zero first generator jet at the pressure source')
    zero(evaluate(second)/6-s.Rational(2, 3), 'actual adjoint cubic occupation jet')
    source = pm.divergence([f.mul(p, phi) for p in u])
    Z1 = f.green(source)
    zero(evaluate(Z1)-s.Rational(1, 5), 'nonlocal pressure transport has a linear tail')
    zero(evaluate(f.scale(-1, f.lap(pressures[0])))-2,
         'the tail lands on a nonzero actual pressure source')
    w = f.curl(u)
    for entry in w:
        zero(evaluate(entry), 'vorticity zero at the tail observation point')
    gradient_squared = sum(evaluate(entry)**2 for row in f.jac(w) for entry in row)
    zero(gradient_squared-2, 'positive local diffusion cost at the pressure source')
    return {
        'datum_viscosity_delta': 'U_-1, nu=delta=1',
        'observation_density': '(2/3)(1-cos x)^2(1+sin x)',
        'pressure_source_point': '(0,0,pi/2)',
        'actual_short_time_weights': 'W(0)=2S^3/3+o(S^3), Z(0)=S/5+o(S)',
        'pressure_source_and_cost': 'q=2, mu=2+sqrt(2)',
        'positive_ratio': 'Z/W ~ 3/(10S^2)',
        'scope': 'pointwise absorption fails on an actual adjoint history; a signed integrated allowance is not refuted',
    }


def maximum_constants():
    """Algebra used by the analytic global-maximum argument."""
    X, Y, Z, S = s.symbols('X Y Z S', real=True)
    root = s.sqrt(229)/90
    K = (s.Rational(3, 2) + 7*X/90 + (s.Rational(3, 10)-X/18)*Y**2
         + Z**2/5 + 2*Y*Z/3 - Y*S/6)
    d = s.Rational(8, 3)+root-K
    split = (root-X/45+Y*S/6 + (s.Rational(3, 10)-X/18)*(1-Y**2)
             + (1-Z**2)/5 + 2*(1-Y*Z)/3)
    zero(d-split, 'nonnegative gap decomposition at phase minus one')
    zero(root**2 - (s.Rational(1, 45)**2+s.Rational(1, 6)**2),
         'exact global kinetic maximum')
    expected = s.Rational(1, 9)+647/(630*s.sqrt(229))
    zero((-13*S/630+113*X/315+s.Rational(1, 9)).subs(
        {X: 2/s.sqrt(229), S: -15/s.sqrt(229)})-expected,
        'strictly positive rate at the global maximum')
    # Analytic angular-distance estimate is <12*sqrt(d). These rational
    # margins use pi<22/7 and square-root upper bounds 5, 21/10 and 9/4.
    distance_constant = s.Rational(22, 7)/4*5
    distance_constant += s.Rational(22, 7)/2*(s.Rational(21, 10)+s.Rational(9, 4))
    if not (distance_constant < 12 and s.Rational(45, 11) < s.Rational(21, 10)**2
            and 5 < s.Rational(9, 4)**2):
        raise AssertionError('uniform distance constant')
    if not (15*2500**2 < 10**8 and s.Rational(1, 9)-s.Rational(24, 2500)
            > s.Rational(1, 10)):
        raise AssertionError('explicit finite-amplitude neighborhood')
    reynolds = s.Integer(10**8)
    if not (reynolds**3/30-11*reynolds**2-12*reynolds > 0):
        raise AssertionError('strict viscous positive-rate margin')
    return {
        'explicit_amplitude': 'a/nu >= 10^8', 'regularization': 'delta=a^2',
        'maximum_gap_upper': '15 nu/a',
        'spatial_maximum_rate_sign': {'phase_minus_one': 'positive',
                                      'phase_plus_one': 'negative'},
        'discounted_maximum': 'the same signs hold after multiplication by exp(-nu*t)',
        'scope': 'analytic actual short-time NS conclusion; not a history payment',
    }


def fixed_and_moving_observers():
    n, k = s.symbols('n k', integer=True, positive=True)
    zero(s.summation(2*(1-k/n)*k**2, (k, 1, n-1))-n*(n*n-1)/6,
         'uniform time-derivative coefficient sum')
    for N in (2, 3, 5, 8):
        fejer = {}
        for j in range(N):
            for ell in range(N):
                key = (j-ell, 0, 0)
                fejer[key] = fejer.get(key, f.ZERO)+Q(1)/N
        expected = {(j, 0, 0): Q(N-abs(j))/N for j in range(1-N, N)}
        f.equal(fejer, expected, ('positive square representation', N))
        derivative = f.add(fejer, constant(-1))
        primitive = {key: value/(f.II*key[0]) for key, value in derivative.items()}
        u = [constant(7), primitive, {}]
        jets, pressures = velocity_time_jets(u, Q(1), 1)
        eqv(jets[1], [{}, f.add(f.lap(primitive), f.scale(-7, derivative)), {}],
            ('exact translating viscous shear', N))
        f.equal(pressures[0], {}, ('no prescribed force or pressure', N))
        f.equal(f.curl(u)[2], derivative, ('actual vorticity', N))
    if not (2+2*s.Rational(22, 7) < 9):
        raise AssertionError('fixed-observer allowance constant')
    return {
        'actual_flow': 'u=(M,V(t,x-Mt),0), V_t=nu V_xx, V_x(0)=Fejer_N-1',
        'parameters': 'H=1/(nu N^2), M=nu N^4, N>=2',
        'BKM_lower': '(N-1)/(3 nu N^2)',
        'fixed_point_occupation_upper': '9/(nu N^2)',
        'ratio_lower': '(N-1)/27',
        'limitations': 'large constant mean; refutes a frame-independent comparison, not an original-data bound',
    }


def main():
    magnitude_jet()
    reserve_slack()
    helical_heat()
    kernels = kernel_and_path()
    cases = []
    potentials = []
    for c in (-1, 1):
        case, potential = phase_case(c)
        cases.append(case)
        potentials.append(potential)
    reflected = {(-k[0], k[1], -k[2]): a for k, a in potentials[0].items()}
    f.equal(reflected, potentials[1], 'phase pair initial kinetic potentials are isometric')
    minus_w2 = f.dot(f.curl(datum(-1)), f.curl(datum(-1)))
    reflected_w2 = {(-k[0], k[1], -k[2]): a for k, a in minus_w2.items()}
    f.equal(reflected_w2, f.dot(f.curl(datum(1)), f.curl(datum(1))),
            'initial regularized-vorticity potentials are also isometric')
    print(json.dumps({
        'status': 'all exact checks passed', 'kernel_and_path': kernels,
        'transported_occupation': transported_occupation(),
        'pressure_source_coercivity': pressure_source_coercivity(),
        'coupled_parent_cases': cases, 'maximum_argument': maximum_constants(),
        'observer_quantifiers': fixed_and_moving_observers(),
        'nonlinear_operator_filter': nonlinear_operator_filter(),
        'pressure_allowance_test': pressure_allowance_test(),
        'pressure_tail_test': pressure_tail_test(),
        'formal_status': 'analytic PDE arguments with exact algebra; no new Lean declaration',
    }, indent=2))


if __name__ == '__main__':
    main()
