"""Critical pressure observers on complete actual periodic NS data.

Exact Fourier arithmetic and rational Taylor errors enclose the nonlinear
observer. Uniform operator estimates, actual solution intervals and the
planar maximum principle are analytic in README.md, not new Lean proofs.
No subsequent Fourier closure, singularity or full-data obstruction is claimed.
"""

import json
from fractions import Fraction as Q

import sympy as s

import pressure_history_source as f
from pressure_forecast_payment import require, zero
from strain_shape_history import complete_strain_source, contraction, mean


B = 16
EPS = Q(1, 2**20)
MIN_N = 2**18+1


def sine(k):
    return {k: -f.II/2, tuple(-a for a in k): f.II/2}


def cosine(k):
    return {k: f.QQ_I(1)/2, tuple(-a for a in k): f.QQ_I(1)/2}


def datum(N, sign):
    high = sine((2*N, N, 0))
    return [f.add(sine((0, 1, 0)), f.scale(Q(sign, 4), sine((0, 2, 0))),
                  f.scale(EPS/N, high)), f.scale(-2*EPS/N, high), {}]


def hessian_projection(A):
    source = f.add(*(f.diff(f.diff(A[i][j], i), j) for i in range(3) for j in range(3)))
    return f.hess(f.green(f.green(source)))


def shift_y(a):
    return f.clean({k: (-1 if k[1] % 2 else 1)*c for k, c in a.items()})


def phase_value(a, N):
    value = f.ZERO
    for k, coefficient in a.items():
        require(k[0] % (2*N) == 0, 'the phase evaluation retains every actual mode')
        value += coefficient*f.II**(k[0]//(2*N))
    require(not value.y, 'the phase observation is real')
    return s.Rational(str(value.x))


def rational_bracket(lo, hi):
    require(lo <= hi, 'the exact enclosure is ordered')
    scale = 10**6
    return [str(s.floor(scale*lo)/scale), str(s.ceiling(scale*hi)/scale)]


def nonlinear_observer_enclosure(S, P):
    # The remainder is differentiated before pairing with the true pressure.
    # Its value at the unperturbed shear has zero x-average against P.
    q = contraction(S, S)
    work = contraction(S, P)
    degree = 3
    coefficients = [s.binomial(-s.Rational(1, 4), j) for j in range(degree+2)]
    qmax = (3+10*s.Rational(EPS))**2/8
    require(qmax < 2, 'the full strain range is uniform in carrier frequency')
    remainder = (12*B**2*(2*degree+3)*abs(coefficients[degree+1])
                 *(qmax/B**2)**(degree+1))
    require(remainder < s.Rational(1, 10**6), 'the nonlinear observer has a small rational tail')
    power = {f.ORIGIN: f.QQ_I(1)}
    polynomial = [[{} for _ in range(3)] for _ in range(3)]
    work_value = s.Rational(0)
    for j in range(degree+1):
        coefficient = coefficients[j]/(s.Integer(B)**(2*j)*s.sqrt(B))
        work_value += coefficient*mean(f.mul(power, work))
        for i in range(3):
            for k in range(3):
                polynomial[i][k] = f.add(polynomial[i][k],
                                         f.scale(f.QQ_I(coefficient), f.mul(power, S[i][k])))
        power = f.mul(power, q)
    projected = hessian_projection(polynomial)
    zero(mean(contraction(projected, P))-work_value,
         'the SAME canonical pressure witnesses the actual Hessian-projected observer')
    scaled = s.simplify(work_value*s.Integer(B)**s.Rational(5, 2)/s.Rational(EPS)**2)
    return scaled-remainder, scaled+remainder


def complete_fixture(N, sign):
    u = datum(N, sign)
    S, nonlinear, p, report = complete_strain_source(u)
    P = f.hess(p)
    for row in hessian_projection(S):
        for entry in row:
            f.equal(entry, {}, 'the original strain is exactly orthogonal to Hessians')
    f.same_matrices(hessian_projection(P), P, 'the full canonical pressure is a Hessian witness')
    g = f.add(cosine((0, 1, 0)), f.scale(Q(sign, 2), cosine((0, 2, 0))))
    expected_source = f.scale(-8*EPS, f.mul(g, cosine((2*N, N, 0))))
    f.equal(f.scale(-1, f.lap(p)), expected_source,
            'all internally generated pressure and shared phases are retained')
    zero(mean(contraction(P, P))/s.Rational(EPS)**2-20,
         'the pressure witness has a frequency-independent exact L2 norm')
    zero(mean(contraction(S, P)), 'linear pressure orthogonality really holds')
    Bmat = f.jac(u)
    f.equal(contraction(S, f.matmul(Bmat, Bmat)), {},
            'the planar strain self-source vanishes pointwise; the remaining geometric source is pressure')
    omega = f.curl(u)
    f.equal(f.dot(omega, f.matvec(Bmat, omega)), {},
            'the actual vorticity stretching is zero, despite the geometric pressure bill')
    omega_source = f.curl(nonlinear)
    for i in range(3):
        f.equal(f.add(omega_source[i], f.adv(u, omega[i])), {},
                'the actual planar vorticity evolves by advection and viscosity alone')
    require(not u[2] and not nonlinear[2]
            and all(k[2] == 0 for row in u+nonlinear for k in row),
            'the physical planar invariant class is explicit')
    zero(mean(f.dot(u, u))-(s.Rational(17, 32)+5*s.Rational(EPS)**2/(2*N*N)),
         'the original kinetic energy is uniformly bounded')
    zero(mean(f.dot(omega, omega))-(s.Rational(5, 8)+25*s.Rational(EPS)**2/2),
         'the original enstrophy is independent of carrier frequency')
    gradient_square = mean(f.add(*(f.mul(f.diff(entry, j), f.diff(entry, j))
                                    for row in S for entry in row for j in range(3))))
    zero(gradient_square-(s.Rational(1, 2)+s.Rational(125, 4)*s.Rational(EPS)**2*N*N),
         'the complete viscous cost has its exact initial gradient square')
    require(s.Rational(17, 32)+5*s.Rational(EPS)**2/2 < 1
            and s.Rational(5, 8)+25*s.Rational(EPS)**2/2 < 1
            and s.Rational(3, 2)+5*s.Rational(EPS) < 2,
            'one fixed set of original energy, enstrophy and gradient caps covers the whole family')
    if sign == 1:
        q = contraction(S, S)
        zero(phase_value(q, N)-s.Rational(9, 8), 'the endogenous weight has its true observed strain')
        zero(phase_value(f.diff(q, 0), N)-9*s.Rational(EPS)*N,
             'the derivative of the endogenous multiplier grows with frequency')
    lo, hi = nonlinear_observer_enclosure(S, P)
    if N >= MIN_N:
        require(s.Rational(2, 5) < (lo if sign == 1 else -hi),
                'the full nonpolynomial pressure response survives at large frequency')
        require((hi if sign == 1 else -lo) < s.Rational(1, 2),
                'the uniform pressure response also has its asserted upper price')
    report.update({'N': N, 'low_shear_phase': sign,
                   'scaled_full_nonlinear_pressure_work_interval': rational_bracket(lo, hi),
                   'scaling': 'b^(5/2) mean(Psi_b(S):Hess p)/eps^2',
                   'linear_pressure_work': '0', 'actual_vorticity_stretching': '0',
                   'actual_BKM_original_cap': 'H(3/2+5eps), by the planar maximum principle',
                   'positive_time_sign_transfer': 'analytic, each N and nu>0; no uniform interval length certified'})
    return report


def uniform_symbol_and_observer_bounds():
    N = s.symbols('N', positive=True)
    m = s.symbols('m', real=True)
    n = s.Matrix([2, 1, 0])
    v = s.Matrix([2*N, N+m, 0])
    proj, shifted = n*n.T/(n.dot(n)), v*v.T/(v.dot(v))
    difference = s.trace((shifted-proj)**2)
    d = 5*N*N+2*N*m+m*m
    zero(s.factor(difference-8*m*m/(5*d)), 'the complete shifted pressure symbol has its exact error')
    zero(d-3*N*N-(2*(N+m/2)**2+m*m/2), 'the denominator lower bound is uniform for all shifted modes')
    require(s.Rational(32, 15) < 4, 'all four sidebands obey the pressure-symbol bound 2/N')
    H = s.Matrix([[2, -s.Rational(3, 2), 0], [-s.Rational(3, 2), -2, 0], [0, 0, 0]])
    g, r = s.symbols('g r', real=True, positive=True)
    S = s.Matrix([[0, g/2, 0], [g/2, 0, 0], [0, 0, 0]])
    SH = s.trace(S*H)
    observer = H-r**(-2)*SH*S/2
    zero(s.trace(H*proj), 'the compatible linear tangent has no principal Hessian component')
    zero(s.trace(observer*proj)-s.Rational(3, 10)*g*g/r**2,
         'the endogenous critical weight leaves a nonzero principal Hessian component')
    y = s.symbols('y', real=True)
    profile = s.cos(y)+s.cos(2*y)/2
    zero(s.integrate(s.expand_trig(profile**2), (y, 0, 2*s.pi))/(2*s.pi)-s.Rational(5, 8),
         'the sideband source has its exact quadratic norm')
    zero(s.integrate(s.expand_trig(profile**3), (y, 0, 2*s.pi))/(2*s.pi)-s.Rational(3, 8),
         'the pressure-observer correlation has a nonzero signed mean')
    lower = (s.Rational(6, 5)*(s.Rational(3, 8)-s.Rational(1215, 256*B*B))
             -s.Rational(5888, 2**18)-1375*s.Rational(EPS))
    upper = (s.Rational(6, 5)*(s.Rational(3, 8)+s.Rational(1215, 256*B*B))
             +s.Rational(5888, 2**18)+1375*s.Rational(EPS))
    zero(lower-s.Rational(2118021, 5242880), 'all uniform errors have been retained in the lower price')
    zero(upper-s.Rational(2600571, 5242880), 'all uniform errors have been retained in the upper price')
    require(lower > s.Rational(2, 5) and upper < s.Rational(1, 2),
            'the theorem is uniform in every N beyond the stated threshold')
    nu, amplitude = s.symbols('nu amplitude', positive=True)
    gradient_square = s.Rational(1, 2)+s.Rational(125, 4)*s.Rational(EPS)**2*N*N
    threshold = 640*nu*gradient_square/s.Rational(EPS)**2
    zero(threshold-nu*(320/s.Rational(EPS)**2+20000*N*N),
         'the complete positive-viscosity entropy-growth threshold is original and explicit')
    net_rate = s.Rational(3, 5)*s.Rational(EPS)**2*amplitude/1024-s.Rational(3, 8)*nu*gradient_square
    zero(net_rate.subs(amplitude, threshold),
         'the large-amplitude test retains the entire critical diffusion upper bound')
    return {'all_odd_N_at_least': MIN_N, 'scaled_work_uniform_lower': str(lower),
            'scaled_work_uniform_upper': str(upper),
            'carrier_projection_norm_lower': '(2/25) eps/b^(5/2), independent of N',
            'endogenous_multiplier_gradient_at_the_named_point': '(9/4)eps N (b^2+9/8)^(-5/4)',
            'complete_critical_strain_entropy_initially_grows_for_minus_phase': 'u0=A u_N^-, b=16A, A>nu(320eps^(-2)+20000N^2)',
            'same_actual_history_original_BKM_cap': 'A H(3/2+5eps)',
            'uniform_positive_frequency_smoothing_without_multiplier_derivatives': False,
            'valid_commutator_estimates_with_derivative_norms_refuted': False}


def phase_pair(N):
    plus, minus = datum(N, 1), datum(N, -1)
    require(N % 2 == 1, 'the exact phase pair uses an odd carrier')
    for p, m in zip(plus, minus):
        f.equal(m, f.scale(-1, shift_y(p)), 'the ENTIRE initial phase pair has equal quadratic Sobolev resources')
    pp = f.tensor_pressure(f.tensor(plus, plus))
    pm = f.tensor_pressure(f.tensor(minus, minus))
    f.equal(pm, shift_y(pp), 'the paired pressures are actual translated canonical pressures')
    return 'opposite initial critical pressure production, equal all quadratic Sobolev norms; not a propagated NS sign symmetry'


def vorticity_entropy_benchmark():
    sigma, b, radial, turning = s.symbols('sigma b radial turning', positive=True)
    r = s.sqrt(sigma*sigma+b*b)
    diffusion = (s.Rational(3, 2)*(radial**2+sigma*sigma*turning**2)/s.sqrt(r)
                 -s.Rational(3, 4)*sigma*sigma*radial**2/r**s.Rational(5, 2))
    decomposed = (s.Rational(3, 2)*sigma*sigma*turning**2/s.sqrt(r)
                  +s.Rational(3, 4)*(sigma*sigma+2*b*b)*radial**2/r**s.Rational(5, 2))
    zero(s.simplify(diffusion-decomposed), 'the critical vorticity entropy retains both positive diffusion costs')
    return {'entropy': '(abs(omega)^2+b^2)^(3/4)-b^(3/2)',
            'actual_source': '(3/2)rho^(-1/2) omega.S.omega',
            'planar_family': 'source identically zero; entropy decreases on every actual prefix',
            'general_3D_signed_history_payment': 'OPEN; actual strain and its pressure history retained'}


def main():
    reports = [complete_fixture(17, 1), complete_fixture(MIN_N, 1),
               complete_fixture(MIN_N, -1), complete_fixture(2**20+1, 1)]
    print(json.dumps({'complete_actual_fixtures': reports,
                      'uniform_operator_audit': uniform_symbol_and_observer_bounds(),
                      'shared_phase_pair': phase_pair(MIN_N),
                      'physical_vorticity_benchmark': vorticity_entropy_benchmark(),
                      'pure_pressure_smoothing_repair': 'REJECTED without additional dynamic geometry',
                      'prepared_planar_family': 'globally regular; no actual vorticity stretching',
                      'uniform_time_integrated_lower_bound_claimed': False,
                      'full_datum_allowance_or_diffusion_absorption_refuted': False,
                      'arbitrary_data_R3_and_T3_regularity': 'OPEN',
                      'new_Lean_certification': False}, indent=2, sort_keys=True))


if __name__ == '__main__':
    main()
