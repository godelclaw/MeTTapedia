"""Exact algebra for signed heat-return payment and an angular-price test.

The heat-moment inequalities, smooth functional calculus and actual NS
interval arguments are analytic in README.md, not new Lean proofs. The
counterexample concerns the stated universal angular-only conversion,
not a full-datum history allowance or the initial-maximum-threshold case.
"""

import json
from fractions import Fraction as Q

import sympy as s

import pressure_history_source as f
from caloric_tangent_projection import normalize
from coercive_vorticity_forecast import add, mean, scaled
from critical_direction_action import cross, heated, heat_mean, sine, Z
from current_spectrum_renewal import nonlinear
from fine_return_feedback import cosine
from pressure_forecast_payment import require, zero
from strain_shape_history import complete_strain_source


def heat_moments():
    a, m0, m1 = s.symbols('a m0 m1', positive=True)
    zero((a*m0+m1)**2/a-4*m0*m1-(a*m0-m1)**2/a,
         'the Holder weight is optimized at a=m1/m0')
    E, En, nu, cutoff, horizon = s.symbols('E Z nu sigma H', positive=True)
    zero(4*(En/(2*nu))*(E/(4*nu**2))-E*En/(2*nu**3),
         'the full critical-action cube has the constant one half')
    # These fixtures test the two moments against genuinely different
    # heat shells and viscosities; neither moment is a future NS bound.
    rows = []
    heat_time = s.symbols('heat_time', nonnegative=True)
    for visc in (s.Integer(1), s.Rational(2, 7)):
        for shells in (((1, Q(1)),), ((1, Q(2, 3)), (2, Q(5, 7)), (5, Q(11, 13)))):
            energy = sum(s.Rational(mass) for _, mass in shells)
            enstrophy = sum(k2*s.Rational(mass) for k2, mass in shells)
            spectrum = sum(k2**2*s.Rational(mass)*s.exp(-2*visc*k2*heat_time)
                           for k2, mass in shells)
            zeroth = s.integrate(spectrum, (heat_time, 0, s.oo))
            first = s.integrate(heat_time*spectrum, (heat_time, 0, s.oo))
            zero(zeroth-enstrophy/(2*visc), 'the full zeroth heat moment is Z/(2nu)')
            zero(first-energy/(4*visc**2), 'the full first heat moment is E/(4nu^2)')
            rows.append({'nu': str(visc), 'squared_shells': [k for k, _ in shells]})
    boundary_cube = E**2/(16*nu**4*cutoff)
    time_cost_cube = horizon*(E/(2*nu))**2/(2*nu*cutoff)**2
    zero(time_cost_cube-E**2*horizon/(16*nu**4*cutoff**2),
         'energy pays the complete physical-time cost at the coarse heat boundary')
    return {'spectral_fixtures': rows,
            'full_action_bound': 'V^3 <= E Z/(2nu^3)',
            'coarse_endpoint_cube': str(boundary_cube),
            'coarse_signed_allowance': 'E0^(2/3)/(2^(4/3)nu^(4/3)) [sigma^(-1/3)+H^(1/3)sigma^(-2/3)]',
            'absolute_coarse_price': 'the earlier separate bound is retained; this new bound is signed',
            'fine_limit': 'diverges as sigma tends to zero; no closure'}


def angular_price_jet():
    base = [sine((0, 1, 0)), {}, cosine((0, 1, 0))]
    p = [{}, {}, f.add(sine((1, 0, 0)), f.scale(Q(-1, 4), sine((1, 1, 0))))]
    u = add(base, p)
    N = normalize(nonlinear(u))
    _, canonical, pressure, report = complete_strain_source(u)
    for left, right in zip(N, normalize(canonical)):
        f.equal(left, right, 'the triangular source retains the complete canonical pressure')
    require(not pressure, 'the canonical pressure is zero for this triangular datum')
    for entry in normalize(nonlinear(base))+normalize(nonlinear(p)):
        require(not entry, 'the nonlinear source is exactly linear in the triangular perturbation')
    manual = [{}, {}, f.scale(-1, f.mul(base[0], f.diff(p[2], 0)))]
    for left, right in zip(N, manual):
        f.equal(left, right, 'the exact physical source advects the vertical component')
    w, v, eta = [heated(f.curl(field)) for field in (base, p, N)]
    require(all(k[:3] == (0, 0, 0) for k in f.dot(w, w)),
            'the base heated squared magnitude is pointwise spatially constant')
    def wiener(field):
        return sum((Q(str(abs(c.x)))+Q(str(abs(c.y)))
                    for entry in field for c in entry.values()), Q(0))
    require(wiener(f.curl(p)) <= Q(3, 2), 'the perturbation curl has the stated uniform heat bound')
    require(wiener(f.curl(N)) <= 4, 'the complete heated source has its pointwise coefficient bound')
    require(all(wiener([f.diff(entry, j) for entry in f.curl(N)]) <= 12 for j in range(3)),
            'the complete heated source gradients have their pointwise bounds')
    C0, C1, E0, E1 = [], [], [], []
    for j in range(3):
        dw, dv, de = [[f.diff(entry, j) for entry in field] for field in (w, v, eta)]
        C0.append(cross(w, dw))
        C1.append(add(cross(w, dv), cross(v, dw)))
        E0.append(add(cross(eta, dw), cross(w, de)))
        E1.append(add(cross(eta, dv), cross(v, de)))
    c0 = f.add(*(f.dot(entry, entry) for entry in C0))
    c1 = f.scale(2, f.add(*(f.dot(left, right) for left, right in zip(C0, C1))))
    h1 = f.scale(2, f.add(*(f.dot(left, right) for left, right in zip(C0, E0))))
    h2 = f.scale(2, f.add(*(f.add(f.dot(a, b), f.dot(c, d))
                           for a, b, c, d in zip(C0, E1, C1, E0))))
    q1, k1, k2 = f.scale(2, f.dot(w, v)), f.dot(w, eta), f.dot(v, eta)
    zero(heat_mean(f.dot(w, w))-Z**2, 'the helical base has constant heated vorticity magnitude')
    zero(heat_mean(c0)-Z**4, 'the base angular numerator has its full magnitude')
    zero(heat_mean(h1), 'the first variation integrates to zero at every heat age')
    zero(heat_mean(f.mul(k1, c0)), 'the first denominator variation integrates to zero too')
    zero(heat_mean(c1)/Z**2-heat_mean(f.mul(c0, q1))/Z**4,
         'the first scalar cost variation vanishes, so no prefactor term is omitted')
    coefficient = (heat_mean(h2)/Z**2-heat_mean(f.mul(h1, q1))/Z**4
                   -2*heat_mean(f.add(f.mul(k2, c0), f.mul(k1, c1)))/Z**4
                   +4*heat_mean(f.mul(f.mul(k1, c0), q1))/Z**6)
    zero(coefficient-Z**2*(11*Z**2-4)/32,
         'the complete second directional variation retains every denominator derivative')
    integral = s.integrate(s.Rational(2, 3)*Z**(-s.Rational(5, 3))*coefficient,
                          (Z, s.Rational(1, 2), 1))
    zero(integral-s.Rational(1, 160)-29*2**s.Rational(2, 3)/2560,
         'the signed fine-return coefficient is integrated over the entire heat window')
    require(Q(1, 160)+Q(29, 2560) > Q(1, 64),
            'the exact coefficient is positive without floating-point root evaluation')
    for field, expected in ((p, Q(17, 32)), (f.curl(p), Q(9, 16))):
        zero(mean(f.dot(field, field))-s.Rational(expected), 'the original quadratic norm is exact')
    grad = [f.diff(entry, j) for entry in f.curl(p) for j in range(3)]
    zero(mean(f.add(*(f.mul(entry, entry) for entry in grad)))-s.Rational(5, 8),
         'the original palinstrophy is exact')
    zero(mean(f.dot(f.curl(p), f.curl(N)))-s.Rational(1, 16),
         'the same actual source has positive enstrophy production')
    for left, right in ((base, p), (f.curl(base), f.curl(p))):
        zero(mean(f.dot(left, right)), 'the original cross norm vanishes by its Fourier support')
    report.update({'finite_heat_window': '0 <= rho <= log2, z=exp(-rho) in [1/2,1]',
                   'source_fixture_parameter': 'epsilon=1 for exact coefficient extraction; actual counterexample epsilon=2^(-40)',
                   'actual_original_norms': 'E=1+17epsilon^2/32, Z=1+9epsilon^2/16, Pal=1+5epsilon^2/8',
                   'second_D_variation': str(s.factor(coefficient)),
                   'fine_return_coefficient': '1/160+29*2^(2/3)/2560 >1/64',
                   'pressure': 'canonically zero for the entire triangular system',
                   'actual_interval': 'analytic positive-viscosity local NS interval, not a Fourier truncation'})
    return report


def finite_small_parameter():
    radius, beta_radius, eps = Q(1, 64), Q(1, 128), Q(1, 2**40)
    # These elementary pointwise complex bounds are derived in README.md.
    # Dot products are analytically bilinear; moduli use the Hermitian norm.
    q_error = 3*radius+Q(9, 4)*radius**2+4*beta_radius**2
    require(q_error < Q(1, 16), 'the denominator stays in its nonzero complex disk')
    D_error = (10*radius+50*radius**2+q_error)/(1-q_error)
    require(D_error < Q(1, 4), 'the integrated cost has a single analytic cube-root branch')
    ratio = Q(16, 15)
    delta_cap = 512*ratio+512*ratio**2
    require(delta_cap < 1200, 'the full nonlinear cost variation has its uniform bound')
    derivative_cap = 512*ratio**2+1024*ratio**3
    require(derivative_cap < 1900, 'the denominator-parameter derivative retains both terms')
    require(32*ratio**2 < 37, 'the scalar cost derivative is controlled')
    require(Q(2, 3)*(Q(4, 3)*37*1200+2*1900)*2*radius < 10**6,
            'the full integrated return derivative in beta squared is below the safe cap')
    remainder = 25*(eps/radius)**3/(1-eps/radius)
    require(1600*radius == 25, 'the integrated complex-return estimate has the stated cap')
    require(remainder < eps**2/4096, 'Cauchy bounds all omitted epsilon coefficients')
    require(10**6*eps**4 < eps**2/4096, 'the beta<=epsilon^2 correction is smaller still')
    require(Q(1, 64)-2*Q(1, 4096) > Q(1, 128),
            'the exact finite-parameter signed fine return remains positive')
    return {'epsilon': '2^(-40)', 'beta_range': '0 <= b/A <= epsilon^2',
            'complex_epsilon_radius': str(radius), 'complex_D_relative_error': str(D_error),
            'Cauchy_return_cap': 25, 'denominator_parameter_derivative_cap': 10**6,
            'finite_fine_return_lower_bound': 'epsilon^2/128',
            'physical_signed_return_lower_bound': 'epsilon^2 A^(7/3)/(128nu)',
            'actual_positive_stock_and_enstrophy': 'A>=max(b/epsilon^2,512nu/epsilon^2)',
            'underpriced_conversion_ratio': 'at least epsilon^2 (A/b)^(2/3)/1024',
            'initial_maximum_threshold_version_refuted': False,
            'full_original_data_allowance_refuted': False}


def main():
    print(json.dumps({'signed_heat_moment_price': heat_moments(),
                      'angular_price_exact_jet': angular_price_jet(),
                      'finite_parameter_certificate': finite_small_parameter(),
                      'PDE_and_function_space_arguments': 'analytic, not new Lean proofs',
                      'arbitrary_data_R3_and_T3_regularity': 'OPEN'}, indent=2, sort_keys=True))


if __name__ == '__main__':
    main()
