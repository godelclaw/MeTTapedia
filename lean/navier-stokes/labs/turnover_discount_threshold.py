"""Sharp null-forecast discount tests with the complete physical response.

Fourier and scalar identities are exact. Whole-space localization and
transfer to smooth unforced NS intervals remain analytic, not Lean proofs.
No arbitrary-data reserve or high-record generated-state claim is made.
"""
from fractions import Fraction
import hashlib
import json
from pathlib import Path
import sympy as s
import passive_pressure_heat_return as h

p, f, Q = h.p, h.f, h.Q


def need(ok, message):
    if not bool(ok):
        raise ArithmeticError(message)


def zero(value, message):
    need(s.cancel(s.expand(value)) == 0, message)


def cosine(k, v):
    return [{k: Q(a)/2, tuple(-z for z in k): Q(a)/2} if a else {}
            for a in v]


def bracket(func, upper):
    low, high = Fraction(0), Fraction(upper)
    need(func(low) < 0 < func(high), 'strict rational sign bracket')
    for _ in range(100):
        mid = (low+high)/2
        if func(mid) < 0:
            low = mid
        else:
            high = mid
    need(func(low) < 0 <= func(high), 'the complete threshold remains bracketed')
    return low, high


def main():
    V = p.vsum(cosine((0, 1, 0), (1, 0, 0)),
               cosine((0, 0, 1), (0, 1, 0)),
               cosine((1, 0, 0), (0, 0, 1)),
               p.scale(Q(1)/4, cosine((0, 1, 1), (1, 0, 0))))
    p.physical(V)
    need(all(not row.get((0, 0, 0), f.ZERO) for row in V), 'mean zero')
    N = p.source(V)
    profile = h.profile(V, N)
    need(not any(a for (age, degree), a in profile.items() if degree == 0),
         'the entire heat forecast vanishes, not just one sample')
    ages = {age: a for (age, degree), a in profile.items() if degree == 1}
    need(ages == {8: Q(5)/288, 10: -Q(1)/6912}, 'both full heat ages')
    G, g0 = h.direct(V, N)
    need(G == f.ZERO and g0 == Q(119)/6912, 'independent pressure derivative')
    speed = f.dot(V, V)
    F = p.meanprod(speed, speed)
    D = p.quartic_diffusion(V)
    need(F == Q(5699)/2048 and D == Q(2931)/256, 'physical F and diffusion')
    ff, dd, gg = map(lambda a: s.Rational(str(a.x)), (F, D, g0))
    z, R = s.symbols('z R', positive=True)
    q = s.cancel(sum(s.Rational(str(a.x))/(z+age) for age, a in ages.items()))
    zero(q-(119*z+1192)/(6912*(z+8)*(z+10)), 'the entire response')
    need(q.subs(z, 0) == s.Rational(149, 69120), 'the zero-discount response')
    for expr in (-s.diff(q, z), q-gg/(z+8), s.Rational(5, 288)/(z+8)-q):
        num, den = s.fraction(s.factor(expr))
        need(all(a >= 0 for a in s.Poly(num, z).all_coeffs())
             and all(a > 0 for a in s.Poly(den, z).all_coeffs()),
             'positive rational coefficients certify the full sign')
    need(s.limit(z*q, z, s.oo) == gg, 'the actual instantaneous large-rate coefficient')
    threshold_poly = s.Poly(s.expand(6912*(dd+ff*z)*(z+8)*(z+10)
                                            -R**2*(119*z+1192)), z)
    zero(threshold_poly.as_expr()-6912*(z+8)*(z+10)*(dd+ff*z-R**2*q),
         'full discounted balance, including lambda F')

    # Complete adaptive derivative; no unpriced rate derivative is omitted.
    Fv, Cv, Gv, Dv, Qv, Mv, nu, lam, rate, m, n, Yv = s.symbols(
        'F C G D Q M nu lam rate m n Y', real=True)
    complete = m*(Gv-nu*Dv)+n*(-Gv+lam*Cv+Qv-rate*Mv)-lam*Yv
    expected = (m-n)*Gv-m*nu*Dv+n*Qv+lam*(n*Cv-Yv)-n*rate*Mv
    zero(complete-expected, 'all adaptive work and receiver terms')
    zero(expected.subs({Cv: 0, Gv: 0, Mv: 0, m: 1, n: 1, Yv: Fv})
         -(Qv-nu*Dv-lam*Fv), 'no hidden adaptive credit at a full null forecast')
    stock = Fv+Cv/s.sqrt(1+4*Cv**2/Fv**2)
    zero(stock.subs(Cv, 0)-Fv, 'the bounded completion agrees with F')
    zero(s.diff(stock, Cv).subs(Cv, 0)-1, 'the completion retains first-order cancellation')

    # Check the complete Fourier scaling, not a closed mode model.
    A, K = 2, 3
    scaled = [{tuple(K*a for a in k): Q(A)*c for k, c in row.items()} for row in V]
    pp = h.profile(scaled, p.source(scaled))
    need(pp == {(age*K*K, 1): Q(A**6*K*K)*a for age, a in ages.items()},
         'all output frequencies and generated heat ages scale correctly')
    need(p.quartic_diffusion(scaled) == Q(A**4*K*K)*D, 'physical diffusion scales')

    rational_q = lambda a: Fraction(5, 288)/(a+8)-Fraction(1, 6912)/(a+10)
    rf, rd, rg = map(lambda a: Fraction(str(a)), (ff, dd, gg))
    records = []
    for reynolds in (128, 1024, 1048576):
        fun = lambda a: rd+rf*a-reynolds**2*rational_q(a)
        lo, hi = bracket(fun, reynolds)
        records.append({'Re': reynolds,
                        'z_star_over_Re_lower': str(lo/reynolds),
                        'z_star_over_Re_upper': str(hi/reynolds)})
        raw_lo, raw_hi = bracket(lambda a: rd-reynolds**2*rational_q(a), reynolds**2)
        need(raw_lo > hi, 'viscosity alone needs a strictly larger rate')
    c = s.symbols('c', positive=True)
    zero(s.limit(R*q.subs(z, R*c)-dd/R-ff*c, R, s.oo)-(gg/c-ff*c),
         'the sharp Bellman rate is turnover, not amplitude squared')
    zero(s.limit(R**2*q.subs(z, R**2*c)-dd, R, s.oo)-(gg/c-dd),
         'the distinct viscosity-only threshold')
    rho = s.symbols('rho', positive=True)
    C, f0, d0, g = s.symbols('C f0 d0 g', positive=True)
    lam_turn, lam_diff = C*rho**(-s.Rational(5, 2)), C/(nu*rho**3)
    need(s.simplify(lam_turn*rho**2/nu) == C/(nu*s.sqrt(rho)), 'whole-space heat age')
    zero(rho**s.Rational(11, 2)*(
        (g*nu*s.sqrt(rho)/C)/(nu*rho**6)-nu*d0/rho**5-lam_turn*f0/rho**3)
        -(g/C-C*f0-nu*d0*s.sqrt(rho)), 'whole-space Bellman threshold limit')
    zero((rho**5/nu)*((g*nu**2*rho/C)/(nu*rho**6)-nu*d0/rho**5)
         -(g/C-d0), 'whole-space viscosity-only threshold limit')
    need(s.simplify(lam_diff*rho**2/nu) == C/(nu**2*rho), 'raw-return heat age')

    output = {
        'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        'dependencies_sha256': {Path(module.__file__).name:
            hashlib.sha256(Path(module.__file__).read_bytes()).hexdigest() for module in (h, p, f)},
        'full_fixture': '(cos y+cos(y+z)/4, cos z, cos x)',
        'F_D_g': list(map(str, (ff, dd, gg))),
        'heat_response': str(q), 'negative_heat_age_retained': True,
        'complete_adaptive_null_derivative': 'Q_lambda - nu D4 - lambda F',
        'periodic_full_threshold': 'Re^2 q(z) <= d + f z',
        'unique_root_brackets': records,
        'sharp_turnover_constant_squared': str(s.cancel(gg/ff)),
        'sharp_raw_return_constant': str(s.cancel(gg/dd)),
        'R3_unit_energy_optimal_rate': 'lambda_star*rho^(5/2) -> sqrt(g/f)',
        'R3_raw_return_rate': 'nu*lambda_raw*rho^3 -> g/d',
        'energy_clock_rate': 'F^(2/3) ~ rho^(-2)',
        'remaining_dynamic_input': 'one original-data payment for complete renewal and adaptive work',
        'analytic_not_checked': 'whole-space uniform packet limit; actual local PDE transfer; repeated history',
        'new_Lean_or_arbitrary_data_payment': False,
    }
    print(json.dumps(output, indent=2, sort_keys=True), flush=True)


if __name__ == '__main__':
    main()
