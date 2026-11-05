"""A coercive heat-pressure correction retains its unpaid self-interaction.

Exact checks cover the stock identities, absorption exponents and a full
Fourier null-forecast fixture. Heat square functions and the all-prefix
PDE estimate are analytic, not Lean-certified. No history price is proved.
"""
import hashlib
import json
from fractions import Fraction
from math import comb
from pathlib import Path
import sympy as s
import passive_pressure_heat_return as h
import pressure_return_signs as returns

p, f, Q = h.p, h.f, h.Q


def need(ok, label):
    if not bool(ok):
        raise ArithmeticError(label)


def zero(value, label):
    need(s.simplify(s.expand(value)) == 0, label)


def scalar_checks():
    F, delta = s.symbols('F delta', positive=True)
    C = s.symbols('C', real=True)
    root = s.sqrt(delta**2 * F**2 + C**2)
    Y = F + delta * F * C / root
    m = 1 + delta * C**3 / root**3
    n = delta**3 * F**3 / root**3
    zero(s.diff(Y, F) - m, 'the complete quartic receiver weight')
    zero(s.diff(Y, C) - n, 'the complete correction receiver weight')
    zero(m * F + n * C - Y, 'joint degree-one homogeneity')
    # The correction is signed; retain both sides of its zero set.
    for signed in (-s.Rational(7, 3), s.Rational(5, 4)):
        zero((s.diff(Y, C) - n).subs(C, signed), 'signed correction weight')

    q = s.symbols('q', nonnegative=True)
    zero((1 + q*q)**3 - (1 + q**3)**2
         - q*q * (3*(q-s.Rational(1, 3))**2 + s.Rational(8, 3)),
         'the squared certificate for the nonnegative remaining G weight')

    for power, theta in ((s.Rational(40, 7), s.Rational(11, 50)),
                         (s.Rational(16, 3), s.Rational(1, 4))):
        zero(1/power - theta/2 - (1-theta)/12,
             'interpolation retains the original L2 bound')
    zero(4/s.Rational(40, 7) + 1/s.Rational(10, 3) - 1,
         'linear-parent square-function Holder exponents')
    zero(1/s.Rational(10, 3) - s.Rational(1, 8) - 1/s.Rational(40, 7),
         'the parent tensor retains its L8 factor')
    zero(4/s.Rational(16, 3) + s.Rational(1, 4) - 1,
         'quadratic-parent square-function Holder exponents')
    for power, tensor_power in ((s.Rational(40, 7), s.Rational(10, 3)),
                                 (s.Rational(16, 3), 4), (6, 3)):
        need(power/2 > 1 and 1/power+1/tensor_power < 1,
             'every vector-valued pressure exponent is strictly above one')

    r = s.symbols('r', nonnegative=True)
    certificates = []
    for degree in (40, 4):
        polynomial = (degree-1)*r**degree-degree*r**(degree-1)+1
        quotient, remainder = s.div(polynomial, (r-1)**2)
        zero(remainder, 'the weighted Young double root is exact')
        need(all(v >= 0 for v in s.Poly(quotient, r).all_coeffs()),
             'the whole weighted Young remainder is nonnegative')
        certificates.append(degree)

    nu, D, G, W, R, Qnext, lam, lam0, kap, sig0, sig1, T = s.symbols(
        'nu D G W R Qnext lam lam0 kap sig0 sig1 T', positive=True)
    mm, nn = s.symbols('m n', real=True)
    psi = (mm-nn)*G + nn*Qnext
    rate = mm*(G+W-nu*D)+nn*(-G+lam*C+Qnext+R)-lam*(mm*F+nn*C)
    zero(rate-(-mm*nu*D+psi+mm*W+nn*R-lam*mm*F),
         'the entire physical derivative retains G, Q and mixed R')
    paid = (-mm*nu*D/2+psi+mm*(lam0-lam)*F+mm*sig0
            +nn*(nu*D/8+kap*F+sig1)).subs(lam, lam0+2*kap+1/T)
    target = psi-nu*D/8-F/(2*T)+3*sig0/2+sig1
    margin = (nu*D*(mm/2-nn/8-s.Rational(1, 8))
              +F*((2*mm-nn)*kap+(mm-s.Rational(1, 2))/T)
              +(s.Rational(3, 2)-mm)*sig0+(1-nn)*sig1)
    zero(target-paid-margin, 'all charged diffusion, growth and source terms')
    x, y = s.symbols('x y', nonnegative=True)
    for coefficient in (mm/2-nn/8-s.Rational(1, 8), 2*mm-nn,
                        mm-s.Rational(1, 2)):
        need(all(a >= 0 for a in s.Poly(coefficient.subs(
            {mm: s.Rational(1, 2)+x, nn: 1-y}), x, y).coeffs()),
            'the weight intervals pay the full diffusion and growth charges')

    t, H, source = s.symbols('t H source', positive=True)
    bank = source*(s.exp(-lam*t)-s.exp(-lam*H))/lam
    zero(s.diff(bank, t)+source*s.exp(-lam*t), 'the original remaining source bank')
    return {'interpolation_powers': ['39/20 < 2', '3/2 < 2'],
            'Young_denominators': certificates,
            'new_discount': 'lambda0 + 2*kappa + 1/T',
            'source_rate': '(3/2)*sigma0 + sigma1',
            'stock_bounds': 'F/2 <= Y <= 3F/2',
            'remaining_signed_source': '(m-n)*G + n*Q_lambda',
            'critical_power_gain': 'none for the complete self-interaction'}


def cosine(k, v):
    return [{k: Q(a)/2, tuple(-q for q in k): Q(a)/2} if a else {} for a in v]


def fixed_heat_filter_checks(coefficients):
    """Test a two-age repair without dropping its heat-boundary term.

    General kernel scaling and transfer to local NS histories are analytic.
    The exact response coefficients come from the complete Fourier fixture.
    """
    eta = s.symbols('eta', nonnegative=True)
    response = sum(s.Rational(str(a.x))/(eta+age)
                   for age, a in coefficients.items())
    q0 = s.Rational(149, 69120)
    zero(response.subs(eta, 0)-q0, 'the full zero-discount nonlinear response')
    # phi(rho)=exp(-8rho)*(120-exp(-2rho))/6912 is positive.
    need(coefficients == {8: Q(5)/288, 10: -Q(1)/6912},
         'both signs and all heat exponents are retained')
    numerator, denominator = s.fraction(s.factor(-s.diff(response, eta)))
    need(all(a > 0 for a in s.Poly(numerator, eta).all_coeffs())
         and all(a > 0 for a in s.Poly(denominator, eta).all_coeffs()),
         'the complete response decreases with discount')

    age = s.symbols('age', nonnegative=True)
    flat_kernel = 2*s.exp(-age)-s.exp(-2*age)
    difference_kernel = s.exp(-age)-s.exp(-2*age)
    need(flat_kernel.subs(age, 0) == 1
         and s.diff(flat_kernel, age).subs(age, 0) == 0,
         'the proposed flat kernel retains G and removes its first age slope')
    need(difference_kernel.subs(age, 0) == 0,
         'a vanishing-age kernel loses the instantaneous G boundary')
    flat_response = 2*response-response.subs(eta, 2*eta)
    difference_response = response-response.subs(eta, 2*eta)
    zero(flat_response.subs(eta, 0)-q0, 'flattening does not cancel the leading return')
    zero(s.diff(flat_response, eta).subs(eta, 0),
         'only the first correction to that nonzero return cancels')
    need(s.limit(difference_response/eta, eta, 0, dir='+')
         == s.Rational(373, 1382400),
         'the disappearing return has one extra age factor, but no G boundary')

    nu, K, lam = s.symbols('nu K lam', positive=True)
    need(s.limit(response.subs(eta, lam/(nu*K**2)), K, s.oo) == q0,
         'every fixed discount has the same fine-scale leading coefficient')
    a, b, G, C1, C2, Q1, Q2, R1, R2, mu = s.symbols(
        'a b G C1 C2 Q1 Q2 R1 R2 mu', real=True)
    complete_rate = a*(-G+lam*C1+Q1+R1)+b*(-G+mu*C2+Q2+R2)
    zero(complete_rate-(-(a+b)*G+a*lam*C1+b*mu*C2
                        +a*Q1+b*Q2+a*R1+b*R2),
         'both full self-responses and both internal-parent works remain')
    need(s.diff(complete_rate, G) == -(a+b),
         'the same weight sum controls G cancellation and the fine response')

    # For 0<=eta<=1, flat_response>=response(2eta)>=response(2)>q0/2.
    # The first comparison follows from decreasing response. The second
    # uses positivity of the full heat profile, not separate term signs.
    need(response.subs(eta, 2) > q0/2, 'a uniform positive response on the stated range')
    D4 = s.Rational(2931, 256)
    lower_ratio = s.cancel(128**2*q0/(2*D4))
    need(lower_ratio > 1, 'the entire physical quartic diffusion can be exceeded')
    return {
        'flat_kernel': '2 exp(-s) - exp(-2s)',
        'heat_boundary_value': '1', 'heat_boundary_slope': '0',
        'full_response_at_fine_scales': str(q0),
        'difference_kernel': 'exp(-s) - exp(-2s)',
        'difference_kernel_boundary_value': '0',
        'difference_response_first_coefficient': '373/1382400',
        'physical_scaling': 'C_w(A V(Kx))=A^5/(nu K) int w(rho/(nu K^2)) g(rho)drho',
        'nonlinear_response_scaling': 'Q_w(A V(Kx))=A^6/nu int w(rho/(nu K^2)) phi(rho)drho',
        'diffusion_scaling': 'D4(A V(Kx))=A^4 K^2 D4(V)',
        'positive_stock_derivative': 'A=128 nu K, integer K>=1, nu K^2>=1',
        'response_over_diffusion_lower_bound': str(lower_ratio),
        'scope': 'prepared actual full-u local histories; not reached high-r original Z',
        'excluded_gain': 'no automatic fine-frequency power from fixed bounded continuous kernels with w(0)=1',
        'not_excluded': 'datum-dependent/adaptive kernels, finite burst allowances, PPC5 or regularity',
    }


def generated_filter_check(U):
    """Reuse the reached second jet to test an allowance-free Q price.

    The original passive field starts at the full datum. Uniform local
    PDE/Taylor bounds and the resulting positive interval remain analytic.
    """
    K = returns.generated_coefficient(U)
    N = p.source(K)
    profile = h.profile(K, N)
    need(not any(a for (age, degree), a in profile.items() if degree == 0),
         'the entire generated second-jet forecast is zero')
    coefficients = {age: a for (age, degree), a in profile.items() if degree == 1}
    q0 = sum((a/Q(age) for age, a in coefficients.items()), f.ZERO)
    want = Q(5103272946965380436092049339580636554269043) / Q(
        1346385285375618687691980799583398799680418611200000)
    need(not q0.y and q0 == want and q0.x > 0,
         'the complete generated-jet return has a strictly positive integral')
    direct_g, direct_q = h.direct(K, N)
    need(direct_g == f.ZERO and direct_q == sum(coefficients.values(), f.ZERO),
         'independent pressure differentiation checks the generated response')
    for mu in (Q(1), Q(2)/7):
        jets = returns.physical_jets(U, mu)
        p.equal(jets[0], [{}, {}, {}], 'the original generated first jet is zero')
        p.equal(jets[1], p.scale(-Q(1), K),
                'the actual NS/passive second jet is minus K at positive viscosity')
    dilate = lambda field, factor: [
        {tuple(2*x for x in k): factor*a for k, a in row.items()}
        for row in field]
    p.equal(returns.generated_coefficient(dilate(U, Q(1))), dilate(K, Q(4)),
            'the physical second-jet seed retains its spatial scaling')
    need(p.quartic_diffusion(K).x > 0, 'the generated seed has genuine quartic diffusion')
    A, c, d, delta, theta, nu = s.symbols('A c d delta theta nu', positive=True)
    lower = A**5*c*delta**13/13-theta*nu*A**3*d*delta**9/9
    zero(lower-A**3*c*delta**13/13*(A**2-13*theta*nu*d/(9*c*delta**4)),
         'one finite amplitude beats the complete prefix diffusion integral')
    return {
        'K_modes': len(set().union(*K)), 'N_K_modes': len(set().union(*N)),
        'integrated_unit_heat_response': str(q0.x),
        'actual_remainder_start': 'Z(0)=Z_t(0)=0, Z(t)=-t^2 K/2+O(t^3)',
        'observer_viscosity': 'fixed physical nu; base flow viscosity is mu=nu/A',
        'uniform_local_bounds': 'Q_w^nu(Z_mu(t))>=c t^12, D4(Z_mu(t))<=d t^8',
        'amplitude_condition': 'A^2>13 theta nu d/(9 c delta^4), A>=nu, delta/A<=H',
        'failed_price': 'integral Q_w <= theta nu integral D4 with no allowance on all original prefixes',
        'scope': 'analytic actual generated histories; no r>64 claim or failure of a full-datum allowance',
    }


def adaptive_clock_checks():
    """Exact adaptive-rate identity and unit-energy concentration powers.

    The Schwartz packet limit and transfer to actual local NS are analytic;
    these checks do not supply a numerical localization threshold.
    """
    F, nu, D, lam, kap = s.symbols('F nu D lam kap', positive=True)
    C, G, Qnext, M, lamdot = s.symbols('C G Qnext M lamdot', real=True)
    Y = F+C/s.sqrt(1+4*C**2/F**2)
    m, n = s.diff(Y, F), s.diff(Y, C)
    complete = m*(G-nu*D)+n*(-G+lam*C+Qnext-lamdot*M)-lam*Y
    expected = (m-n)*G-m*nu*D+n*Qnext-lam*m*F-n*lamdot*M
    zero(complete-expected, 'the full adaptive discounted stock retains its scale cost')
    zero(complete.subs({C: 0, G: 0, M: 0})-(Qnext-nu*D-lam*F),
         'at a complete null forecast adaptation earns no hidden derivative credit')
    zero(s.diff(kap*F**s.Rational(2, 3), F)*(G-nu*D)
         -2*kap*(G-nu*D)/(3*F**s.Rational(1, 3)),
         'the rate is an observer driven by the actual quartic evolution')
    need(s.Rational(8, 3)/4 == s.Rational(2, 3)
         and s.Rational(8, 3)*s.Rational(3, 4) == 2,
         'the rate integral uses the original energy and gradient dissipation')

    ell, f4, d4, qmin, lam0 = s.symbols('ell f4 d4 qmin lam0', positive=True)
    moment, diffusion = f4/ell**3, d4/ell**5
    rate = lam0+kap*moment**s.Rational(2, 3)
    zero(rate*ell**2/nu-(lam0*ell**2+kap*f4**s.Rational(2, 3))/nu,
         'the energy-paid rate leaves a finite normalized heat window')
    margin = qmin/(nu*ell**6)-nu*diffusion-rate*moment
    scaled_margin = qmin/nu-(nu*d4+kap*f4**s.Rational(5, 3))*ell-lam0*f4*ell**3
    zero(ell**6*margin-scaled_margin,
         'all full-space volume, viscosity and physical discount powers are retained')
    total = nu*d4+kap*f4**s.Rational(5, 3)+lam0*f4
    zero(scaled_margin-(qmin/nu-total*ell)-lam0*f4*ell*(1-ell**2),
         'for ell<=1 the explicit small-scale choice leaves a positive margin')
    need(s.limit(scaled_margin, ell, 0, dir='+') == qmin/nu,
         'the complete discounted derivative is positive at a finite sufficiently small scale')
    power = s.symbols('power', positive=True)
    beta = 1-2/(3*power)
    moment_power, loss_power, response_power = 3-3*beta, 5-3*beta, 6-6*beta
    zero(moment_power-2/power, 'two-scale packet fourth-moment power')
    zero(loss_power-2-2/power, 'two-scale packet physical diffusion power')
    zero((1+power)*moment_power-loss_power, 'the adaptive discount has the same loss power')
    zero(response_power-loss_power-2*(1-power)/power,
         'every power between two thirds and one retains a positive response gap')
    zero(s.Rational(1, 3)-beta-2*(1-power)/(3*power),
         'the admissible slowly varying envelope range is explicit')
    return {
        'candidate_rate': 'lambda0+kappa*F^(2/3)',
        'paid_rate_integral': 'lambda0*H+kappa*C_S^(8/3)*E0^(4/3)/(2nu)',
        'full_stock_rate': '(m-n)G-m nu D4+n Q-lambda m F-n lambda_prime M',
        'null_forecast_rate': 'Q-lambda F-nu D4',
        'concentrated_state': 'v_ell(x)=ell^(-3/2)*W(x/ell), ||W||2^2=1',
        'response_lower_bound': 'qmin/(nu ell^6)',
        'diffusion_and_adaptive_discount': '(nu*d4+kappa*f4^(5/3))/ell^5+lambda0*f4/ell^3',
        'fixed_coefficients': 'lambda0,kappa,nu fixed before the concentration family',
        'analytic_input': 'even solenoidal Schwartz packet with uniformly positive normalized heat response',
        'scope': 'actual prepared whole-space data; no high-r original generated-state claim',
        'not_refuted': 'full-datum coefficients, extra original allowance, PPC5 or regularity',
        'two_scale_extension': '2/3<p<1, R=N^(1-2/(3p)); response N^(4/p), losses N^(2+2/p)',
        'necessary_power_in_this_class': 'at least 1; this is not a sufficient payment theorem',
    }


def finite_envelope_response(U):
    """Check the response multiplier limit on two finite periodic envelopes.

    This one-dimensional envelope is not the whole-space packet argument.
    """
    potential = [f.green(row) for row in f.curl(U)]
    moment = sum((Fraction(comb(6, 2*j)*comb(2*j, j), 16**j)
                  for j in range(4)), Fraction(0))
    target = Fraction(149, 69120)*moment
    records, errors = [], []
    for length in (8, 64):
        lifted = [{}, {}, {}]
        for j, row in enumerate(potential):
            for k, a in row.items():
                for shift, weight in ((0, Fraction(1)), (-1, Fraction(1, 4)),
                                      (1, Fraction(1, 4))):
                    key = (Fraction(k[0])+Fraction(shift, length),
                           Fraction(k[1]), Fraction(k[2]))
                    lifted[j][key] = lifted[j].get(key, f.ZERO)+a*weight
        v = f.curl(lifted)
        p.physical(v)
        profile = h.profile(v, p.source(v))
        need(not any(a for (age, degree), a in profile.items() if degree == 0),
             'the exact curl-envelope field retains its null forecast')
        value = sum((a/Q(age) for (age, degree), a in profile.items() if degree == 1), f.ZERO)
        need(not value.y and value.x > 0, 'the entire enveloped nonlinear response is positive')
        error = abs(Fraction(str(value.x))/target-1)
        records.append({'length': length, 'input_modes': len(set().union(*v)),
                        'response_heat_ages': len(profile),
                        'relative_error_approx': float(error)})
        errors.append(error)
    need(errors[1] < errors[0] and errors[1] < Fraction(1, 100),
         'the larger finite envelope is within one percent of its predicted coefficient')
    return {'envelope': '1+cos(x/L)/2, with the full curl correction',
            'predicted_response': str(target), 'fixtures': records,
            'scope': 'complete periodic envelope checks, not a numerical whole-space threshold'}


def null_forecast_fixture():
    U = p.vsum(cosine((0, 1, 0), (1, 0, 0)),
               cosine((0, 0, 1), (0, 1, 0)),
               cosine((1, 0, 0), (0, 0, 1)),
               p.scale(Q(1)/4, cosine((0, 1, 1), (1, 0, 0))))
    p.physical(U)
    need(all(not row.get((0, 0, 0), f.ZERO) for row in U), 'the datum is mean zero')
    N = p.source(U)
    profile = h.profile(U, N)
    need(not any(v for (age, degree), v in profile.items() if degree == 0),
         'the ENTIRE pressure heat forecast is zero')
    heat = h.profile(U, p.lap(U))
    need(not heat, 'heat preserves the even null-forecast symmetry')
    g, derivative = h.direct(U, N)
    need(g == f.ZERO and derivative == Q(119)/6912,
         'independent direct pressure differentiation retains the positive return')
    coefficients = {age: v for (age, degree), v in profile.items() if degree == 1}
    need(coefficients == {8: Q(5)/288, 10: -Q(1)/6912},
         'every heat age, including the negative contribution, is retained')
    for amplitude, frequency in ((3, 2), (2, 3)):
        dilate = lambda field, factor: [
            {tuple(frequency*x for x in k): factor*a for k, a in row.items()}
            for row in field]
        scaled = dilate(U, Q(amplitude))
        scaled_N = p.source(scaled)
        p.equal(scaled_N, dilate(N, Q(amplitude**2*frequency)),
                'the complete physical nonlinearity has the stated scaling')
        need(h.profile(scaled, scaled_N)
             == {(frequency**2*age, degree):
                 Q(amplitude**(5+degree)*frequency**(1+degree))*a
                 for (age, degree), a in profile.items()},
             'the full heat response retains every scaled output and age')
        need(p.quartic_diffusion(scaled)
             == Q(amplitude**4*frequency**2)*p.quartic_diffusion(U),
             'the complete quartic diffusion has the physical scaling')
    eta = s.symbols('eta', nonnegative=True)
    combined = sum(s.Rational(str(v.x))/(eta+age) for age, v in coefficients.items())
    zero(combined-(119*eta+1192)/(6912*(eta+8)*(eta+10)),
         'strict positivity holds for EVERY nonnegative discount')
    # This is an operator fixture, not a reached nonzero PPC remainder.
    # For auxiliary H=U and full u=2U, Z=U and the entire parent source is N(U).
    speed = f.dot(U, U)
    need(4*p.inner([f.mul(speed, z) for z in U], N) == f.ZERO,
         'zero ordinary parent work does not make correction work zero')
    need(p.meanprod(speed, speed) == Q(5699)/2048,
         'the null forecast has positive original quartic stock')
    need(p.quartic_diffusion(U) == Q(2931)/256, 'the complete physical quartic diffusion')
    return {'datum': '(cos y + cos(y+z)/4, cos z, cos x)',
            'modes': len(set().union(*U)), 'full_N_modes': len(set().union(*N)),
            'F4': '5699/2048', 'D4': '2931/256', 'G': '0', 'DG_N': '119/6912',
            'Q_lambda': '(119*lambda+1192*nu)/(6912*(lambda+8*nu)*(lambda+10*nu))',
            'fixed_heat_filter_test': fixed_heat_filter_checks(coefficients),
            'generated_filter_test': generated_filter_check(U),
            'finite_envelope_test': finite_envelope_response(U),
            'scope': 'analytic actual full-flow activation from this datum; auxiliary PPC H is an operator fixture',
            'not_proved': 'reached PPC null state, renewed record, infinite cascade, or failure of a full-datum allowance'}


def main():
    result = {'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
              'dependencies_sha256': {Path(m.__file__).name: hashlib.sha256(Path(m.__file__).read_bytes()).hexdigest()
                                      for m in (h, p, f, returns)},
              'scalar_checks': scalar_checks(), 'null_forecast': null_forecast_fixture(),
              'adaptive_energy_clock': adaptive_clock_checks(),
              'analytic_input': 'heat maximal and gradient square functions; Hilbert-valued Leray/Riesz bounds',
              'physical_scope': 'all-prefix mixed correction payment and bounded coercivity on R3 and T3',
              'unpaid': 'the complete signed self-interaction history',
              'new_Lean_certificate': False, 'arbitrary_data_regularity': False}
    print(json.dumps(result, indent=2, sort_keys=True), flush=True)


if __name__ == '__main__':
    main()
