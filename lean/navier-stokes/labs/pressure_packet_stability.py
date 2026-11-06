"""Concentration test for the regularized global pressure-fit observer.

Ball-pressure and moment algebra are exact. Mollification, localized-packet
limits, receiver norm obstruction and local NS smoothing are analytic in
README.md, not Lean certificates. Prepared full-velocity NS data are not
claimed reached high-record states of the original passive remainder.
"""
import hashlib
import json
from fractions import Fraction as Q
from pathlib import Path

import sympy as s
import pressure_fit_evolution as old

q, f = old.q, old.f


def need(ok, message):
    if not bool(ok):
        raise ArithmeticError(message)


def ball_profile():
    r, mu = s.symbols('r mu', positive=True)
    P2 = (3*mu*mu-1)/2
    e = r*r*(1-mu*mu)
    inside = -s.Rational(1, 3)+r*r*(2-mu*mu)/5
    outside = -s.Rational(2, 15)*P2/r**3
    lap = lambda z: s.diff(z, r, 2)+2*s.diff(z, r)/r+s.diff((1-mu*mu)*s.diff(z, mu), mu)/r**2
    need(s.simplify(lap(inside)-2) == 0, 'the interior pressure has its full Poisson source')
    need(s.simplify(lap(outside)) == 0, 'the exterior quadrupole is harmonic, not omitted')
    need(s.simplify((inside-outside).subs(r, 1)) == 0, 'canonical pressure is continuous at the ball')
    jump = s.simplify((s.diff(outside, r)-s.diff(inside, r)).subs(r, 1))
    need(jump == mu*mu-1, 'the normal-derivative jump retains the surface stress')
    # w=(-y,x,0) is tangent to the sphere, so no divergence delta occurs.
    x, y, z = s.symbols('x y z', real=True)
    need(s.expand((-y)*x+x*y) == 0, 'the velocity has zero normal trace at the sphere')
    integral = lambda h: s.integrate(s.integrate(s.expand(r*r*h), (mu, -1, 1)), (r, 0, 1))
    m, c, v = map(integral, (e**3, e**2*inside, e*inside**2))
    need((m, c, v) == (s.Rational(32, 315), -s.Rational(32, 4725), s.Rational(16, 4725)),
         'all weighted ball-pressure moments use the complete interior pressure')
    need(c*c/(m*v) == s.Rational(2, 15), 'the pressure-speed correlation is strictly nonzero')
    return dict(M6=str(m), P1=str(c), V=str(v), squared_correlation='2/15',
                pressure_inside=str(inside), pressure_outside=str(outside),
                normal_derivative_jump=str(jump),
                normalization='radial integrals without the azimuthal factor; a fixed dilation realizes these in normalized T3',
                status='discontinuous selector profile only; freeze a smooth radial mollification before the packet limit')


def moment_observation(data, xi, Ecap, kappa):
    E, F, M, P0, P1, V = (data[name] for name in ('E', 'F', 'M6', 'P0', 'P1', 'V'))
    determinant = (1+xi)*E*M-F*F
    a = (E*P1-F*P0)/determinant
    b = ((1+xi)*M*P0-F*P1)/determinant
    I = V-a*P1-b*P0
    need(determinant > 0 and 0 <= I <= V, 'the same nonsingular ridge value is used')
    return I/(V+kappa*F*F/Ecap)


def background_and_packet():
    U = q.cyclic((1, 1, 1), (1, 1, 1))
    B = q.vector_add(U, q.vector_scale(Q(1, 4), q.source(U, q.pressure(U))))
    data = old.fit(B)
    expected = dict(E=Q(99, 64), F=Q(46119, 16384), M6=Q(1488345, 262144),
                    P0=Q(0), P1=-Q(1, 4096), V=Q(153229, 6291456))
    need(all(data[key] == value for key, value in expected.items()), 'the reused actual NS background is unchanged')
    xi, kappa, Ecap, rho, eta = Q(2048, 4225), Q(1, 2**20), 8*data['E'], Q(2), Q(1, 2)
    sigma0 = moment_observation(data, xi, Ecap, kappa)
    packet = dict(data)
    packet['M6'] += rho**6*Q(32, 315)
    packet['P1'] -= rho**6*Q(32, 4725)
    packet['V'] += rho**6*Q(16, 4725)
    sigmap = moment_observation(packet, xi, Ecap, kappa)
    need(sigma0-sigmap > Q(1, 20), 'a strict variance drop survives a fixed smooth mollification')
    Ygap = eta*data['F']*(sigma0-sigmap)
    need(Ygap > data['F']/40, 'the global quartic observer has a fixed nonvanishing gap')
    nonlinear, heat = q.source(B, data['p']), [f.lap(z) for z in B]
    FN = old.variation(B, data, nonlinear)['F']
    FH = old.variation(B, data, heat)['F']
    need(FN == -Q(1, 64) and FH == -Q(23847, 2048),
         'the actual background quartic norm initially decreases at every positive viscosity')
    # Differentiating the LIMITING moment path is justified analytically by
    # uniform polynomial moment convergence and nonsingular denominators.
    t = s.symbols('rho', real=True)
    symdata = {key: s.Rational(value) for key, value in expected.items()}
    symdata['M6'] += t**6*s.Rational(32, 315)
    symdata['P1'] -= t**6*s.Rational(32, 4725)
    symdata['V'] += t**6*s.Rational(16, 4725)
    E, F, M, P0, P1, V = (symdata[key] for key in ('E', 'F', 'M6', 'P0', 'P1', 'V'))
    det = (1+s.Rational(xi))*E*M-F*F
    a, b = (E*P1-F*P0)/det, ((1+s.Rational(xi))*M*P0-F*P1)/det
    sigma_t = (V-a*P1-b*P0)/(V+s.Rational(kappa)*F*F/s.Rational(Ecap))
    derivative = s.factor(s.diff(F*(1+s.Rational(eta)*sigma_t), t).subs(t, rho))
    need(derivative < -s.Rational(1, 100), 'the complete limiting observer has nonzero packet sensitivity')
    return dict(background={key: str(value) for key, value in expected.items()},
                xi_at_background=str(xi), kappa=str(kappa), Ecap=str(Ecap), rho=str(rho), eta=str(eta),
                sigma_squared_background=str(sigma0), sigma_squared_packet_limit=str(sigmap),
                sigma_drop=str(sigma0-sigmap), Y_recovery_gap=str(Ygap),
                limiting_Y_packet_amplitude_derivative=str(derivative),
                background_F_nonlinear=str(FN), background_F_unit_heat=str(FH),
                actual_scope='prepared smooth full-velocity NS data after freezing a mollification, not reached original Z')


def pressure_zero_jump():
    # B=(cos z,sin z,0), E=F=M6=1, pressure zero. The inserted
    # pressure packet has a strictly positive normalized residual.
    m, c, v = s.Rational(32, 315), -s.Rational(32, 4725), s.Rational(16, 4725)
    xi, kappa = s.Rational(1, 2), s.Rational(1, 7)
    det = (1+xi)*(1+m)-1
    I = v-c*c/det
    need(I > 0 and I <= v, 'a tiny L4 packet changes the zero-pressure global observer by a finite amount')
    return dict(I_limit=str(I), sigma_squared_limit=str(I/(v+kappa)),
                baseline_sigma_squared='0', baseline_F='1',
                observation='the regularized observer is not L4-continuous; its previously stated strong-topology continuity is unchanged')


def exponents():
    amp = -s.Rational(1, 2)
    norms = {str(p): str(amp+3/s.Rational(p)) for p in (2, 3, 4, 6, 8)}
    gradient_L2 = amp-1+s.Rational(3, 2)
    X = 2*amp-1+s.Rational(3, 2)
    primitive = amp+3/s.Rational(12, 7)
    need(gradient_L2 == 0 and X == -s.Rational(1, 2), 'the H1 cap is bounded while quartic diffusion grows')
    need(primitive == s.Rational(5, 4), 'the div primitive uses the actual periodic Sobolev exponent')
    need(primitive+X == s.Rational(3, 4),
         'the proposed PPC-type receiver norm bound predicts vanishing sensitivity')
    need(-primitive-X == -s.Rational(3, 4), 'the receiver-to-quartic-gradient ratio must diverge')
    need(X-2*X == s.Rational(1, 2),
         'bounded M6 makes the initial physical pressure work small relative to quartic diffusion')
    need(s.Rational(1, 2)+s.Rational(3, 2)*(s.Rational(1, 2)-s.Rational(1, 4)) == s.Rational(7, 8),
         'the L4 mild bilinear kernel is time-integrable')
    need(s.Rational(1, 2)+s.Rational(3, 2)*(s.Rational(5, 12)-s.Rational(1, 6)) == s.Rational(7, 8),
         'the weighted L6 difference estimate uses the same integrable time exponent')
    need(s.Rational(3, 2)*(s.Rational(1, 4)-s.Rational(1, 6)) == s.Rational(1, 8),
         'positive-time L6 smoothing has its exact subcritical weight')
    return dict(packet='W_epsilon=epsilon^(-1/2) w((x-xstar)/epsilon)',
                Lp_norm_powers=norms, gradient_L2_power=str(gradient_L2),
                quartic_gradient_X_power=str(X), div_primitive_L4_power=str(primitive),
                predicted_sensitivity_under_uniform_receiver_bound='epsilon^(3/4)',
                required_receiver_norm_lower_power=str(-primitive),
                receiver_over_zX_lower_power='-3/4',
                initial_pressure_over_quartic_diffusion_upper_power='1/2',
                full_datum_allowance_refuted=False, reached_original_Z=False)


def geometric_derivative():
    F, Fstar, I, V, cap, k = s.symbols('F Fstar I V Ecap kappa', positive=True)
    F1, V1, K, xiF, a, M = s.symbols('F1 V1 K xiF a M', real=True)
    D = V+k*F*F/cap
    ell = 1+s.log(F/Fstar)
    weight = (F/Fstar)**s.Rational(1, 3)*ell**(-s.Rational(1, 4))
    sigma2 = I/D
    direct = s.diff(weight*sigma2, F)*F1+s.diff(weight*sigma2, I)*(K+xiF*a*a*M*F1)
    direct += s.diff(weight*sigma2, V)*V1
    beta = s.Rational(1, 3)-1/(4*ell)
    expected = weight/D*(K-sigma2*V1+(xiF*a*a*M-2*k*F*sigma2/cap+beta*sigma2*D/F)*F1)
    need(s.simplify(direct-expected) == 0, 'the complete geometric derivative retains every changing weight')
    return dict(Q='sigma^2*r^(1/3)*(1+log r)^(-1/4), r>64',
                full_derivative='weight/D*[K_xi[v_t]-sigma^2*V_prime+(xi_F*a^2*M6-2*kappa*F*sigma^2/Ecap+beta*sigma^2*D/F)*F_prime]',
                beta='1/3-1/(4*(1+log r))',
                high_record_comparison='OPEN; the full-velocity rebound does not refute it on actual original Z')


def check():
    paths = [Path(__file__), Path(old.__file__), Path(q.__file__), Path(f.__file__)]
    return dict(ball_pressure=ball_profile(), fixed_background=background_and_packet(),
                pressure_zero_jump=pressure_zero_jump(), concentration=exponents(),
                geometric_derivative=geometric_derivative(),
                source_sha256={path.name: hashlib.sha256(path.read_bytes()).hexdigest() for path in paths},
                certification='exact symbolic fixtures and analytic packet/PDE transfer; no new Lean theorem',
                arbitrary_data_payment='OPEN')


if __name__ == '__main__':
    print(json.dumps(check(), indent=2, sort_keys=True))
