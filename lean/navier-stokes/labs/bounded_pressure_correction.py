"""A coercive heat-pressure correction retains its unpaid self-interaction.

Exact checks cover the stock identities, absorption exponents and a full
Fourier null-forecast fixture. Heat square functions and the all-prefix
PDE estimate are analytic, not Lean-certified. No history price is proved.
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
            'scope': 'analytic actual full-flow activation from this datum; auxiliary PPC H is an operator fixture',
            'not_proved': 'reached PPC null state, renewed record, infinite cascade, or failure of a full-datum allowance'}


def main():
    result = {'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
              'dependencies_sha256': {Path(m.__file__).name: hashlib.sha256(Path(m.__file__).read_bytes()).hexdigest()
                                      for m in (h, p, f)},
              'scalar_checks': scalar_checks(), 'null_forecast': null_forecast_fixture(),
              'analytic_input': 'heat maximal and gradient square functions; Hilbert-valued Leray/Riesz bounds',
              'physical_scope': 'all-prefix mixed correction payment and bounded coercivity on R3 and T3',
              'unpaid': 'the complete signed self-interaction history',
              'new_Lean_certificate': False, 'arbitrary_data_regularity': False}
    print(json.dumps(result, indent=2, sort_keys=True), flush=True)


if __name__ == '__main__':
    main()
