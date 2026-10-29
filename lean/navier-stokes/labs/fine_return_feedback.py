"""Complete first feedback of the critical heat-direction return.

Exact rational Fourier moments and Bernstein interval bounds enclose the
finite-threshold return derivative. The smooth-functional calculus and
actual short NS history are analytic in README.md, not new Lean proofs.
No closed Fourier evolution or arbitrary-history payment is asserted.
"""

import json
import math
from fractions import Fraction as Q

import sympy as s

import pressure_history_source as f
from caloric_tangent_projection import normalize
from coercive_vorticity_forecast import add, mean, scaled
from critical_direction_action import cross, heated, heat_mean, sine, Z
from current_spectrum_renewal import nonlinear
from pressure_forecast_payment import require, zero
from strain_shape_history import complete_strain_source


def rational(value):
    return Q(str(value))


def spatial_mean_product(a, b):
    value = f.ZERO
    for k, c in a.items():
        value += c*b.get(tuple(-j for j in k), f.ZERO)
    require(not value.y, 'the complete weighted spatial moment is real')
    return rational(value.x)


def wiener(a):
    return sum((abs(rational(c.x))+abs(rational(c.y)) for c in a.values()), Q(0))


def by_heat_power(a):
    result = {}
    for k, c in a.items():
        degree = k[3]-4
        require(degree >= 0 and degree % 2 == 0, 'all heat powers factor as z^4 times a polynomial in z^2')
        result.setdefault(degree//2, {})[k[:3]] = c
    return result


def phase(a):
    return f.clean({k: (-1 if sum(k[:3]) % 2 else 1)*c for k, c in a.items()})


def cosine(k):
    return {k: Q(1, 2), tuple(-j for j in k): Q(1, 2)}


def jet(gamma):
    u = [sine((0, 1, 0)), f.scale(gamma, sine((0, 0, 1))), sine((1, 0, 0))]
    v = normalize(nonlinear(u))
    acceleration = scaled(Q(1, 2), add(normalize(nonlinear(add(u, v))),
                          scaled(Q(-1), normalize(nonlinear(add(u, scaled(Q(-1), v)))))))
    w, eta, a = [heated(f.curl(field)) for field in (u, v, acceleration)]
    C, C1, C2, CA = [], [], [], []
    for j in range(3):
        dw, de, da = [[f.diff(entry, j) for entry in field] for field in (w, eta, a)]
        C.append(cross(w, dw))
        C1.append(add(cross(eta, dw), cross(w, de)))
        C2.append(cross(eta, de))
        CA.append(add(cross(a, dw), cross(w, da)))
    c = f.add(*(f.dot(entry, entry) for entry in C))
    h = f.add(*(f.dot(left, right) for left, right in zip(C, C1)))
    k = f.dot(w, eta)
    ell = f.add(f.dot(eta, eta), f.dot(w, a))
    n1 = f.add(f.scale(2, f.add(*(f.dot(entry, entry) for entry in C1))),
               f.scale(4, f.add(*(f.dot(left, right) for left, right in zip(C, C2)))),
               f.scale(2, f.add(*(f.dot(left, right) for left, right in zip(C, CA)))))
    n2 = f.add(f.scale(-8, f.mul(k, h)), f.scale(-2, f.mul(ell, c)))
    n3 = f.scale(8, f.mul(f.mul(k, k), c))
    for field in (u, f.curl(u)):
        for entry in field:
            f.equal(phase(entry), f.scale(-1, entry), 'the actual initial shell is odd under the common half-translation')
    for entry in v:
        f.equal(phase(entry), entry, 'the generated parent has the opposite translation parity')
    for entry in (h, k):
        f.equal(phase(entry), f.scale(-1, entry), 'the entire first directional variation has zero spatial mean with its even weight')
    return u, v, acceleration, c, n1, n2, n3


def family_law():
    gamma = s.symbols('gamma', real=True)
    predicted_q = (1+2*gamma**2)*Z**4/2
    predicted = Z**4*(-4*(gamma**4+4*gamma**2+1)
                    +3*(5*gamma**4-gamma**2+5)*Z**2
                    -2*(gamma**4+gamma**2+1)*Z**4)/8
    rows = []
    # The numerator has degree <=6 in gamma: u is affine, N quadratic,
    # DN[N] cubic, and each displayed term has total degree at most6.
    for g in (Q(0), Q(1, 8), Q(1, 4), Q(1, 2), Q(1), Q(2), Q(3)):
        _, _, _, c, n1, _, _ = jet(g)
        zero(heat_mean(c)-predicted_q.subs(gamma, s.Rational(g)), 'the quartic family law is exact')
        zero(heat_mean(n1)-predicted.subs(gamma, s.Rational(g)), 'seven exact cases certify the degree-six family identity')
        rows.append(str(g))
    integral = sum(coefficient/(power[0]-s.Rational(4, 3))
                   for power, coefficient in s.Poly(predicted, Z).terms())
    zero(s.factor(integral)-9*(11*gamma**4-54*gamma**2+11)/560,
         'the complete all-age leading coefficient retains every generated return mode')
    return {'exact_gamma_cases': rows, 'numerator_degree_bound': 6,
            'quartic_law': str(predicted_q), 'second_variation_numerator': str(s.factor(predicted)),
            'large_b_signed_coefficient': '9(11gamma^4-54gamma^2+11)/560',
            'scope': 'the normalized large-b limit of the initial return derivative, not a finite-b sign law for every gamma'}


def bernstein_bounds(coefficients, lo, hi):
    degree = len(coefficients)-1
    shifted = [sum(coefficients[k]*math.comb(k, j)*lo**(k-j) for k in range(j, degree+1))*(hi-lo)**j
               for j in range(degree+1)]
    bernstein = [sum(shifted[j]*Q(math.comb(i, j), math.comb(degree, j)) for j in range(i+1))
                 for i in range(degree+1)]
    return min(bernstein), max(bernstein)


def cube_root_bounds(value, scale=10**6):
    integer = value.numerator*scale**3//value.denominator
    lo, hi = 0, 1 << ((integer.bit_length()+2)//3+1)
    while hi-lo > 1:
        mid = (hi+lo)//2
        if mid**3 <= integer:
            lo = mid
        else:
            hi = mid
    lower, upper = Q(lo, scale), Q(lo+1, scale)
    require(lower**3 <= value <= upper**3, 'the cube-root bounds are outward rational bounds')
    return lower, upper


def round_outward(value, upper=False, scale=10**10):
    integer = value.numerator*scale//value.denominator
    if upper and Q(integer, scale) < value:
        integer += 1
    return Q(integer, scale)


def finite_threshold_certificate(data):
    u, _, _, c, n1, n2, n3 = data
    numerators = [by_heat_power(n) for n in (n1, n2, n3)]
    caps = [sum(wiener(a) for a in group.values()) for group in numerators]
    w = f.curl(u)
    q = f.dot(w, w)
    B = Q(33, 16)
    expected_curl = [f.scale(Q(-1, 4), cosine((0, 0, 1))),
                     f.scale(Q(-1), cosine((1, 0, 0))), f.scale(Q(-1), cosine((0, 1, 0)))]
    for actual, expected in zip(w, expected_curl):
        f.equal(actual, expected, 'the global threshold bound uses the exact three cosine components')
    require(B == 2+Q(1, 4)**2, 'cosine bounds give the global squared-vorticity maximum B')
    centered = f.add(q, {f.ORIGIN: type(f.ZERO)(-B/2, 0)})
    q4 = rational(heat_mean(c).subs(Z, 1))
    require(q4 == Q(9, 16), 'the complete initial angular numerator is nonzero')
    require(Q(3, 11)**2 < Q(9, 20)**3, 'the actual initial cost has the safe upper bound 9/20')
    x = s.symbols('x')
    A = s.Rational(B)*(1+x/2)
    truncation = 16
    power = {f.ORIGIN: f.QQ_I.one}
    numerator = s.Integer(0)
    for n in range(truncation+1):
        for k, group in enumerate(numerators, 1):
            moment = sum(s.Rational(spatial_mean_product(a, power))*x**j for j, a in group.items())
            numerator += (-1)**n*s.binomial(n+k-1, k-1)*x**n*moment*A**(truncation+3-n-k)
        if n < truncation:
            power = f.mul(power, centered)
    poly = s.Poly(s.expand(numerator), x)
    coefficients = [rational(poly.nth(j)) for j in range(poly.degree()+1)]
    rho, error = Q(1, 3), Q(0)
    for k, cap in enumerate(caps, 1):
        tail = (1-rho)**(-k)-sum(Q(math.comb(n+k-1, k-1))*rho**n for n in range(truncation+1))
        require(tail >= 0, 'the full reciprocal-series tail is nonnegative')
        error += cap/B**k*tail
    intervals = 256
    full_lo = full_hi = fine_lo = fine_hi = Q(0)
    root_lo = cube_root_bounds(B/q4)[0]
    for j in range(intervals):
        lo, hi = Q(j, intervals), Q(j+1, intervals)
        xl, xh = lo**6, hi**6
        pl, ph = bernstein_bounds(coefficients, xl, xh)
        denlo, denhi = (B*(1+xl/2))**(truncation+3), (B*(1+xh/2))**(truncation+3)
        choices = [p/d for p in (pl, ph) for d in (denlo, denhi)]
        ll, lh = min(choices)-error, max(choices)+error
        root_hi = cube_root_bounds(B*(1+xh)/q4)[1]
        choices = [p*g for p in (ll, lh) for g in (root_lo, root_hi)]
        gl, gh = round_outward(min(choices)), round_outward(max(choices), upper=True)
        weight = (hi**8-lo**8)/4
        full_lo += weight*gl
        full_hi += weight*gh
        if j >= 7*intervals//8:
            fine_lo += weight*gl
            fine_hi += weight*gh
    require(Q(1, 32) < full_lo <= full_hi < Q(1, 16), 'the complete finite-threshold feedback derivative is positive')
    require(Q(1, 24) < fine_lo <= fine_hi < Q(1, 14), 'the signed fine-return derivative is positive too')
    return {'b_squared': str(B), 'b_is_original_vorticity_maximum': True,
            'full_feedback_coefficient': [str(full_lo), str(full_hi)],
            'full_outward_bracket': ['1/32', '1/16'],
            'fine_feedback_coefficient': [str(fine_lo), str(fine_hi)],
            'fine_outward_bracket': ['1/24', '1/14'],
            'fine_heat_cutoff': '3log(8/7)/nu',
            'reciprocal_degree': truncation, 'Bernstein_intervals': intervals,
            'uniform_error': str(error), 'Wiener_caps': [str(cap) for cap in caps]}


def actual_history_contract(data):
    u, v, acceleration, _, _, _, _ = data
    _, canonical, pressure, report = complete_strain_source(u)
    for a, b in zip(v, normalize(canonical)):
        f.equal(a, b, 'the original nonlinear source has its complete canonical pressure')
    mixed = [[f.add(f.mul(u[i], v[j]), f.mul(v[i], u[j])) for j in range(3)] for i in range(3)]
    pressure_derivative = f.tensor_pressure(mixed)
    target_pressure = f.scale(Q(-1, 2), f.mul(f.mul(cosine((1, 0, 0)), cosine((0, 1, 0))), cosine((0, 0, 1))))
    f.equal(pressure_derivative, target_pressure, 'the generated pressure derivative is the actual mixed triadic pressure')
    raw = [f.add(f.scale(-1, f.adv(u, v[i])), f.scale(-1, f.adv(v, u[i]))) for i in range(3)]
    manual = [f.add(f.scale(-1, f.adv(u, v[i])), f.scale(-1, f.adv(v, u[i])),
                    f.scale(-1, f.diff(pressure_derivative, i))) for i in range(3)]
    for a, b in zip(acceleration, manual):
        f.equal(a, b, 'DN[N] retains the generated canonical pressure derivative')
    require(not pressure and pressure_derivative, 'zero initial pressure does not remove the generated pressure')
    for field, expected in ((u, {1}), (v, {2}), (raw, {1, 3, 5}), (acceleration, {1, 5})):
        require({sum(j*j for j in k) for a in field for k in a} == expected, 'the full source uses all stated shells')
    require({sum(j*j for j in k) for k in pressure_derivative} == {3}, 'the generated pressure has exactly the raw third shell')
    for i in range(3):
        raw_third = f.clean({k: c for k, c in raw[i].items() if sum(j*j for j in k) == 3})
        f.equal(raw_third, f.diff(pressure_derivative, i), 'the true canonical pressure removes the entire raw third-shell branch')
    w, eta, wa = f.curl(u), f.curl(v), f.curl(acceleration)
    E0, Z0 = rational(mean(f.dot(u, u))), rational(mean(f.dot(w, w)))
    energy_N = rational(mean(f.dot(v, v)))
    zero(mean(f.dot(u, acceleration))+s.Rational(energy_N), 'the full nonlinear feedback retains the exact energy cancellation')
    gN = rational(mean(f.dot(eta, eta))+mean(f.dot(w, wa)))
    require(E0 == Z0 == Q(33, 32) and gN == energy_N == Q(9, 32), 'the actual nonlinear enstrophy feedback has its exact coefficient')
    zero(-2*s.Rational(Z0)*32+s.Rational(gN)*32**2-222, 'the later enstrophy exceeds its original value at high Reynolds number')
    zero(2*s.Rational(E0)*32-66, 'the finite event spends positive original kinetic energy')
    zero(-2*s.Rational(Z0)+2*s.Rational(gN)*32-s.Rational(255, 16), 'enstrophy is increasing at the same later time')
    require(32*Q(1, 32)-Q(9, 20) == Q(11, 20), 'the complete stock derivative has a strict positive later margin')
    require(32*Q(1, 24)-Q(9, 20) == Q(53, 60), 'the fine stock has a strict positive later margin too')
    require(-32*Q(9, 20)+Q(32**2, 2)*Q(1, 32) == Q(8, 5), 'the complete stock later exceeds its original value')
    require(-32*Q(9, 20)+Q(32**2, 2)*Q(1, 24) == Q(104, 15), 'the fine stock later exceeds its original value too')
    wp, ep = [s.Matrix([s.Rational(f.evaluate(a)) for a in field]) for field in (w, eta)]
    zero(wp.dot(wp)-s.Rational(33, 16), 'the datum-fixed threshold is exactly the original global maximum')
    zero(2*wp.dot(ep)-s.Rational(3, 2), 'the same peak grows past that original threshold for large Reynolds number')
    zero(s.simplify(wp.cross(ep).dot(wp.cross(ep))/wp.dot(wp)**2)-s.Rational(50, 121),
         'the actual peak direction turns; rigid geometry is not assumed')
    report.update({'generated_pressure_derivative_modes': len(pressure_derivative),
                   'complete_acceleration_modes': sum(len(a) for a in acceleration),
                   'normalization': 'tau=A t, epsilon=nu/A, u=A v, original b=A sqrt(33)/4',
                   'later_physical_time': '32nu/A^2',
                   'amplitude_scope': 'every A/nu sufficiently large; finite threshold from uniform local Sobolev/Taylor bounds, not numerically certified',
                   'actual_transition': 'full and fine stocks initially decrease, later exceed their original values and both increase; enstrophy exceeds its initial value and the peak exceeds its original maximum',
                   'mode_evolution': 'shell1 -> generated shell2 -> incompressible return shells1,5; pressure removes raw shell3; subsequent modes are not truncated',
                   'new_global_or_infinite_renewal_claim': False})
    return report


def main():
    data = jet(Q(1, 4))
    print(json.dumps({'family_large_b_law': family_law(),
                      'finite_original_threshold_feedback': finite_threshold_certificate(data),
                      'actual_unforced_history': actual_history_contract(data),
                      'PDE_history_and_functional_calculus': 'analytic, not newly Lean-certified',
                      'arbitrary_data_R3_and_T3_regularity': 'OPEN'}, indent=2, sort_keys=True))


if __name__ == '__main__':
    main()
