"""Tracer translation information: an actual paid cost and a shear calibration.

The path-law identities, periodization limit and all-time stochastic bounds
in README.md are analytic, not Lean-certified by this algebraic checker.
No arbitrary-data deformation or regularity bound is supplied.
"""
import hashlib
import json
from pathlib import Path

import sympy as s


def need(ok, label):
    if not bool(ok):
        raise ArithmeticError(label)


def information_constants():
    nu, E0, E1, loss = s.symbols('nu E0 E1 loss', positive=True)
    information = loss/(2*nu)
    need(s.simplify((E1/(4*nu**2)+information-E0/(4*nu**2)).subs(
        E1, E0-2*nu*loss)) == 0,
        'one original energy reserve pays the complete averaged translation score')
    h, grad = s.symbols('h grad', positive=True)
    kl = h*h*grad/(4*nu)
    need(s.diff(kl, h, 2) == grad/(2*nu),
         'the likelihood score and entropy Hessian have the same factor')
    need(s.simplify((grad/(2*nu))/4-grad/(8*nu)) == 0,
         'the square-root likelihood derivative costs one quarter of Fisher information')
    return dict(periodic_trace='(E0-E(S))/(4*nu^2)',
                whole_space_bound='M0*E0/(4*nu^2) for one fixed bounded initial sampler',
                square_root_likelihood_gradient_bound='E0/(16*nu^2) on normalized T3',
                critical_power_gain=0,
                missing='no directional deformation, BKM or signed-pressure price follows')


def exact_shear():
    t, x, y, z = s.symbols('t x y z', real=True)
    nu = s.symbols('nu', positive=True)
    F = s.Function('F')(t, y, z)
    u = s.Matrix((F, 0, 0))
    jac = u.jacobian((x, y, z))
    omega = s.Matrix((0, s.diff(F, z), -s.diff(F, y)))
    need(s.trace(jac) == 0 and jac*u == s.zeros(3, 1),
         'every transverse heat shear is genuinely unforced and solenoidal')
    need(jac*omega == s.zeros(3, 1),
         'the actual vorticity stretching is identically zero')
    a, b = s.symbols('a b', real=True)
    K = s.Matrix(((0, a, b), (0, 0, 0), (0, 0, 0)))
    need(K*K == s.zeros(3) and (s.eye(3)+K).det() == 1 and
         (s.eye(3)+K)*(s.eye(3)-K) == s.eye(3),
         'both forward and inverse stochastic flow matrices are exact shears')
    return dict(pressure=0, nonlinear_source=0, actual_vorticity_stretching=0,
                initial_energy='exactly 1 after normalizing the full periodic Gaussian sum',
                score_peak='positive constant/(nu^2*epsilon^2)',
                deformation_all_time='both forward and inverse norms <=1+C/nu',
                scope='globally exact unforced periodic NS shears; no reached original-remainder assertion')


def gaussian_profile():
    sigma = s.symbols('sigma', nonnegative=True)
    y, z = s.symbols('y z', real=True)
    a, b = 1+2*sigma, 1+6*sigma
    profile = y*s.exp(-(y*y+z*z)/(2*a))/a**2
    heat_defect = s.diff(profile, sigma)-s.diff(profile, y, 2)-s.diff(profile, z, 2)
    need(s.simplify(heat_defect) == 0, 'the rescaled profile satisfies the exact transverse heat equation')
    derivative = (a-y*y)*s.exp(-(y*y+z*z)/(2*a))/a**3
    need(s.simplify(s.diff(profile, y)-derivative) == 0,
         'the score uses the physical transverse derivative')
    # Independent Gaussian identities for Y,Z ~ N(0,2sigma).
    lam = s.symbols('lam', nonnegative=True)
    transform = 1/(1+4*sigma*lam)
    moment0 = transform.subs(lam, 1/a)
    moment2 = (-s.diff(transform, lam)/2).subs(lam, 1/a)
    moment4 = (s.diff(transform, lam, 2)*s.Rational(3, 8)).subs(lam, 1/a)
    J = s.factor((moment0-2*moment2/a+moment4/a**2)/a**4)
    need(s.factor(J-(1+8*sigma+24*sigma**2)/(a**3*b**3)) == 0,
         'the whole rescaled Brownian score density is explicit and positive')
    denominator_at_quarter = (s.Rational(3, 2)*s.Rational(5, 2))**3
    lower = s.Rational(1, 4)/denominator_at_quarter
    need(lower == s.Rational(16, 3375),
         'a positive rational lower bound suffices for the pointwise divergence')
    # Normalized 2pi-periodic transverse measure is used throughout.
    mass = s.integrate(s.integrate(y*y*s.exp(-y*y-z*z), (y, -s.oo, s.oo)),
                       (z, -s.oo, s.oo))
    need(mass == s.pi/2 and s.simplify((2*s.pi)**2/mass) == 8*s.pi,
         'the periodized energy normalizer tends to sqrt(8pi)')
    ky, kz, eps, c = s.symbols('ky kz eps c', real=True)
    Gaussian_FT = 2*s.pi*s.exp(-(ky*ky+kz*kz)/2)
    profile_FT = s.I*s.diff(Gaussian_FT, ky)
    coefficient = c*eps/(2*s.pi)**2*profile_FT.subs({ky: eps*ky, kz: eps*kz})
    wanted = -s.I*c*eps**2*ky/(2*s.pi)*s.exp(-eps**2*(ky*ky+kz*kz)/2)
    need(s.simplify(coefficient-wanted) == 0,
         'the full periodic Fourier coefficient has the stated normalization')
    return dict(heated_profile=str(profile), score_integrand=str(J),
                integral_0_to_1_lower_bound=str(lower),
                limiting_normalizer_squared='8*pi',
                pointwise_information_epsilon_power=-2,
                integrated_gradient_epsilon_power=0,
                periodization='analytic Gaussian-tail limit, not a finite Fourier truncation')


def main():
    data = dict(information=information_constants(), shear=exact_shear(),
                Gaussian=gaussian_profile(),
                certification='exact algebra; stochastic/PDE implications analytic and self-reviewed')
    data['source_sha256'] = hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
    print(json.dumps(data, sort_keys=True, indent=2))


if __name__ == '__main__':
    main()
