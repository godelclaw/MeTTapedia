"""Actual generated pressure histories defeat a fixed heat-correction sign.

Exact Fourier jets and all-discount rational signs support the analytic
local PDE argument. No finite original-data history price is refuted.
"""
import hashlib
import json
from pathlib import Path
import sympy as s
import passive_pressure_heat_return as h

p, f, Q = h.p, h.f, h.Q


def need(ok, label):
    if not bool(ok):
        raise ArithmeticError(label)


def cosine(k, v):
    return [{k: Q(a)/2, tuple(-q for q in k): Q(a)/2} if a else {} for a in v]


def generated_coefficient(u):
    B = f.jac(u)
    gp = f.grad(f.tensor_pressure(f.tensor(u, u)))
    return p.project([f.add(*(f.mul(B[j][i], gp[j]) for j in range(3)))
                      for i in range(3)])


def physical_jets(u, nu):
    u1 = p.vsum(p.source(u), p.scale(nu, p.lap(u)))
    H1 = p.vsum(p.scale(Q(-1), p.adv(u, u)), p.scale(nu, p.lap(u)))
    u2 = p.vsum(p.scale(Q(-1), p.project(p.vsum(p.adv(u1, u), p.adv(u, u1)))),
                p.scale(nu, p.lap(u1)))
    H2 = p.vsum(p.scale(Q(-1), p.vsum(p.adv(u1, u), p.adv(u, H1))),
                p.scale(nu, p.lap(H1)))
    u3 = p.vsum(p.scale(Q(-1), p.project(p.vsum(
        p.adv(u2, u), p.scale(Q(2), p.adv(u1, u1)), p.adv(u, u2)))),
        p.scale(nu, p.lap(u2)))
    H3 = p.vsum(p.scale(Q(-1), p.vsum(
        p.adv(u2, u), p.scale(Q(2), p.adv(u1, H1)), p.adv(u, H2))),
        p.scale(nu, p.lap(H2)))
    out = [p.vsum(a, p.scale(Q(-1), p.project(b)))
           for a, b in ((u1, H1), (u2, H2), (u3, H3))]
    for v in out:
        p.physical(v)
    return out


def heat_return(K, sign, normalized_lower=False):
    p.physical(K)
    need(all(not row.get((0, 0, 0), f.ZERO) for row in K), 'K has zero mean')
    N = p.source(K)
    profile = h.profile(K, N)
    need(not any(v for (age, degree), v in profile.items() if degree == 0),
         'the complete base heat forecast vanishes by parity')
    coefficients = {age: v for (age, degree), v in profile.items() if degree == 1}
    g, derivative = h.direct(K, N)
    need(g == f.ZERO and derivative == sum(coefficients.values(), f.ZERO),
         'independent direct differentiation recovers the whole next return')
    certificate = h.rational_sign(coefficients, sign)
    result = {'K_modes': len(set().union(*K)), 'full_N_K_modes': len(set().union(*N)),
              'G_K': '0', 'DG_K_N': str(derivative.x),
              'Q_unit_nu_zero_discount': str(sum((a/Q(age) for age, a in coefficients.items()), f.ZERO).x),
              'all_discounts': certificate,
              'heat_coefficients': {str(age): str(v.x) for age, v in sorted(coefficients.items())}}
    if normalized_lower:
        eta = s.symbols('eta', nonnegative=True)
        den = s.Poly(s.prod(eta+age for age in coefficients), eta)
        num = s.Poly(0, eta)
        for age, v in coefficients.items():
            quotient, rem = s.div(den, s.Poly(eta+age, eta))
            need(rem.is_zero, 'all heat denominators are retained')
            num += s.Rational(str(v.x))*quotient
        degree = num.degree()
        need(den.degree() == degree+1, 'the normalized return has a positive finite limit')
        lower = min(num.nth(j)/s.binomial(degree, j) for j in range(degree+1))
        need(lower > 0, 'the uniform normalized return lower bound is positive')
        for poly in (num-s.Poly(lower*(1+eta)**degree, eta),
                     s.Poly(s.prod(coefficients)*(1+eta)**den.degree(), eta)-den):
            need(all(v >= 0 for v in poly.all_coeffs()),
                 'coefficientwise comparison gives the uniform resolvent lower bound')
        result['normalized_Q_lower_bound'] = str(lower/s.prod(coefficients))
    return result


def turning_fixture():
    U = p.vsum(cosine((0, 1, 0), (1, 0, 0)),
               cosine((0, 0, 1), (0, 1, 0)), cosine((1, 0, 0), (0, 0, 1)),
               p.scale(Q(1)/4, cosine((0, 1, 1), (1, 0, 0))))
    v = p.sine((0, 1, 1), (1, 0, 0))
    p.physical(U)
    p.physical(v)
    K = generated_coefficient(U)
    B, dB = f.jac(U), f.jac(v)
    gp = f.grad(f.tensor_pressure(f.tensor(U, U)))
    dp = f.tensor_pressure([[f.add(f.mul(U[i], v[j]), f.mul(v[i], U[j]))
                            for j in range(3)] for i in range(3)])
    gdp = f.grad(dp)
    dK = p.project([f.add(*(f.add(f.mul(dB[j][i], gp[j]), f.mul(B[j][i], gdp[j]))
                            for j in range(3))) for i in range(3)])
    # K is cubic in the initial field. Two central differences separate
    # its linear phase variation from the cubic variation exactly.
    differences = []
    for a in (Q(1), Q(2)):
        plus = generated_coefficient(p.vsum(U, p.scale(a, v)))
        minus = generated_coefficient(p.vsum(U, p.scale(-a, v)))
        differences.append(p.scale(Q(1)/(2*a), p.vsum(plus, p.scale(Q(-1), minus))))
    p.equal(dK, p.scale(Q(1)/3, p.vsum(p.scale(Q(4), differences[0]),
                                     p.scale(Q(-1), differences[1]))),
            'the complete phase derivative of K is independently recovered')
    phase_derivative = h.direct(K, dK)[1]
    need(phase_derivative == Q(252827004469)/52334128362700800,
         'the exact phase slope has its strict positive sign')

    jets = [physical_jets(U, Q(nu)) for nu in range(4)]
    expected = -Q(243953160285272379028657)/7615948946051210888400076800
    for row in jets:
        p.equal(row[0], [{}, {}, {}], 'the generated first jet is zero')
        p.equal(row[1], p.scale(Q(-1), K), 'the generated second jet is -K')
        need(h.direct(K, row[2])[1] == expected, 'the third-jet pressure coefficient is viscosity independent')
    p.equal(p.vsum(jets[2][2], p.scale(Q(-2), jets[1][2]), jets[0][2]),
            [{}, {}, {}], 'the third jet is affine in viscosity: second difference')
    p.equal(p.vsum(jets[3][2], p.scale(Q(-3), jets[2][2]),
                  p.scale(Q(3), jets[1][2]), p.scale(Q(-1), jets[0][2])),
            [{}, {}, {}], 'the third jet is affine in viscosity: third difference')
    result = heat_return(K, 1, True)
    result.update({'initial_family': 'U-epsilon*(sin(y+z),0,0), epsilon>0 small',
                   'U': '(cos y+cos(y+z)/4,cos z,cos x)',
                   'phase_slope_DG_K_dK': str(phase_derivative.x),
                   'alpha': str((phase_derivative/Q(32)).x),
                   'beta': str((-expected/Q(96)).x),
                   'G_expansion': 't^10[alpha*epsilon-beta*t+O(epsilon^2+epsilon*t+t^2)]',
                   'times': 't_minus=alpha*epsilon/(2beta), t_plus=2alpha*epsilon/beta',
                   'actual_history': 'G positive then negative; Q_lambda stays positive for every lambda>=0',
                   'uniformity': 'analytic normalized resolvent continuity and uniform local PDE remainder'})
    return result


def negative_fixture():
    u = p.vsum(p.scale(Q(2), cosine((1, 0, 0), (0, 0, 1))),
               p.scale(Q(-1), cosine((1, 0, 1), (0, 1, 0))),
               p.scale(Q(2), cosine((1, 1, 0), (0, 0, 1))))
    p.physical(u)
    K = generated_coefficient(u)
    for nu in (Q(1), Q(2)/7):
        row = physical_jets(u, nu)
        p.equal(row[0], [{}, {}, {}], 'the negative-return remainder starts at zero')
        p.equal(row[1], p.scale(Q(-1), K), 'the full reached negative-return second jet')
    need(bool(p.source(u)[0]), 'the initially absent velocity component is genuinely generated')
    result = heat_return(K, -1)
    result['original_u0'] = '(0,-cos(x+z),2cos x+2cos(x+y))'
    result['actual_Q'] = 't^12*Q_lambda(K)/64+O(t^13)<0 for every fixed finite lambda>=0'
    return result


def affine_source_check():
    theta, q, G, Qnext = s.symbols('theta q G Qnext', real=True)
    den = (1+q*q)**s.Rational(3, 2)
    m, n = 1+theta*q**3/(2*den), theta/den
    psi = (m-n)*G+n*Qnext
    slope = ((q**3/2-1)*G+Qnext)/den
    need(s.simplify(psi-G-theta*slope) == 0, 'the entire self-source is affine in the fixed coefficient')
    need(s.simplify(psi-psi.subs(theta, 1)-(theta-1)*slope) == 0,
         'positive source at coefficient one propagates to all larger coefficients at the turning time')
    need(s.simplify(psi.subs(Qnext, (1-q**3/2)*G)-G) == 0,
         'at the reached zero of the coefficient slope every weight leaves exactly G')
    need(s.simplify(psi.subs(Qnext, G)-m*G) == 0,
         'at the reached zero of the correction pressure variation every coercive weight keeps positive production')
    a, b = s.symbols('a b', real=True)
    need(s.expand(((a-b)*G+b*Qnext).subs(Qnext, G)-a*G) == 0,
         'the same event defeats pressure-sign closure for every two-observation stock with positive F derivative')
    F = s.symbols('F', positive=True)
    stock = F+theta*F*q/(2*s.sqrt(1+q*q))
    need(s.simplify(s.diff(stock, theta)-F*q/(2*s.sqrt(1+q*q))) == 0,
         'an evolving coefficient has an additional physical derivative bill')
    return {'coercive_range': '-2 < theta < 2',
            'stock': 'F+(theta*F/2)q/sqrt(1+q^2)',
            'complete_self_source': '(m_theta-n_theta)*G+n_theta*Q_lambda',
            'reached_zero_slope': 'Q_lambda=(1-q^3/2)*G>0 implies Psi_theta=G>0 for EVERY theta',
            'reached_zero_correction_variation': 'Q_lambda=G>0 implies Psi_theta=m_theta*G>0 for every coercive theta',
            'failed_claim': 'an algebraic coefficient choice makes the complete self-source nonpositive on every actual prefix',
            'adaptive_coefficient_bill': 'theta_prime*F*q/(2*sqrt(1+q^2))',
            'not_refuted': 'diffusion payment, a paid adaptive controller, a finite original-data history allowance, or global regularity'}


def positive_discount_mixtures(turning):
    """Finite identities for the analytic probability-mixture transfer.

    These fixtures reuse the COMPLETE all-discount source certificate.
    General probability measures, uniform local PDE bounds and reached times are
    handled analytically; a few atomic measures do not prove that transfer.
    """
    coefficients = {int(age): s.Rational(value)
                    for age, value in turning['heat_coefficients'].items()}
    lower = s.Rational(turning['normalized_Q_lower_bound'])
    need(lower > 0, 'the same normalized return lower bound is strictly positive')
    fixtures = [((0, 1),), ((0, s.Rational(1, 3)), (7, s.Rational(2, 3))),
                ((s.Rational(1, 5), s.Rational(2, 7)),
                 (19, s.Rational(3, 7)), (1000, s.Rational(2, 7)))]
    records = []
    for atoms in fixtures:
        atoms = tuple((s.Rational(x), s.Rational(w)) for x, w in atoms)
        need(sum(weight for discount, weight in atoms) == 1,
             'the positive discount measure has its exact unit mass')
        moment = sum(weight/(discount+1) for discount, weight in atoms)
        returned = sum(weight*sum(value/(discount+age)
                                  for age, value in coefficients.items())
                       for discount, weight in atoms)
        need(returned >= lower*moment > 0,
             'the complete signed heat-age coefficients retain the mixture lower bound')
        records.append({'atoms': [[str(x), str(w)] for x, w in atoms],
                        'normalized_moment': str(moment),
                        'full_return': str(returned)})
    lam = s.symbols('lam', nonnegative=True)
    nu = s.symbols('nu', positive=True)
    need(s.simplify(1-lam/(lam+nu)) >= 0,
         'the relaxation pairing needs no first moment of the discount measure')
    phiF, phiC, G, Qmix, Dmix, Amix, W, diffusion = s.symbols(
        'phiF phiC G Qmix Dmix Amix W diffusion', real=True)
    complete = phiF*(G+W-diffusion)+phiC*(-G+Dmix+Qmix+Amix)
    self_source = (phiF-phiC)*G+phiC*Qmix
    need(s.expand(complete-self_source-phiF*(W-diffusion)-phiC*(Dmix+Amix)) == 0,
         'all relaxation, mixed-parent and diffusion bills remain in the physical identity')
    need(s.simplify(self_source.subs(Qmix, G)-phiF*G) == 0,
         'the reached equality defeats every scalar stock with positive F derivative')
    F, C, theta = s.symbols('F C theta', real=True)
    q = 2*C/F
    stock = F+theta*C/s.sqrt(1+q*q)
    need(s.simplify(s.diff(stock, F)
                   -(1+theta*q**3/(2*(1+q*q)**s.Rational(3, 2)))) == 0,
         'the bounded correction has the same positive partial F derivative')
    # In three dimensions, G(v_lambda)=lambda^3 G(v), while physical
    # heat ages scale as lambda^-2. Singular age weights cost extra power.
    alpha = s.symbols('alpha', positive=True)
    need(s.simplify(3-2*(1-alpha)-(1+2*alpha)) == 0,
         'a singular age kernel changes the stock homogeneity instead of supplying a free gain')
    return {'normalized_lower_bound': str(lower), 'atomic_fixtures': records,
            'class': 'any fixed probability measure on finite nonnegative discounts; unbounded support allowed',
            'actual_event': 'one original datum, every such measure, a reached time with Q_mu=G>0',
            'full_memory_law': 'C_mu_prime=-G+D_mu+Q_mu+A_mu',
            'self_source_at_event': 'Phi_F G>0 when Phi_F>0',
            'retained_bills': 'viscosity, mixed parents, relaxation, explicit time or adaptive-weight work',
            'singular_age_stock_scaling': 'age^-alpha gives lambda^(1+2alpha), 0<alpha<1',
            'not_refuted': 'diffusion payment or a finite full-original-data allowance'}


def main():
    turning = turning_fixture()
    result = {'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
              'dependencies_sha256': {Path(m.__file__).name: hashlib.sha256(Path(m.__file__).read_bytes()).hexdigest()
                                      for m in (h, p, f)},
              'turning': turning, 'negative_return': negative_fixture(),
              'fixed_coefficient_test': affine_source_check(),
              'positive_discount_mixtures': positive_discount_mixtures(turning),
              'scope': 'exact Fourier jets; actual local PDE and uniform resolvent arguments are analytic/self-reviewed',
              'new_Lean_certificate': False, 'arbitrary_data_bound': False}
    print(json.dumps(result, indent=2, sort_keys=True), flush=True)


if __name__ == '__main__':
    main()
