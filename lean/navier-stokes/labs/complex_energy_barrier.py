#!/usr/bin/env python3
"""Exact tests of a proposed complex-energy comparison for Navier--Stokes.

Reference: N. Nadirashvili, Navier-Stokes Equations in Complex Space,
arXiv:2606.02811v4, https://arxiv.org/abs/2606.02811v4,
equations (5.13) and (5.18), printed pages 35--36.

These tests concern those inequalities, not the truth of the final
regularity theorem. They neither construct a singularity nor exclude a
different proof. The PDE and comparison consequences below are analytic
arguments checked by exact algebra; they are NOT Lean certificates.

On the period-2pi torus, nu=1, take the exact unforced entire heat shear
 u_n(t,x)=(0,A exp(-n^2 t) sin(n x1),0),
 A=e/sqrt(16pi (2pi)^3), n>=2.
Its initial real Lp norms are independent of integer n, including p=2
and infinity. At t_n=1/n^2 its complete imaginary-ball energy is
 E_n(r)=[2nr cosh(2nr)-sinh(2nr)]/(128n^3)-r^3/48.
Thus E_n^(5)(0)=k=n^2 and
 E_n'(r)=r^2/16 [sinh(2nr)/(2nr)-1].
The entire nonlinear acceleration, pressure and signed complex nonlinear
flux are zero. This is an actual global unforced solution, not an NS
Galerkin truncation or an independently chosen force. E_t<0, so the test
does NOT assert the nonnegative-time-derivative hypothesis of a separate
comparison step.

At delta=k^(-3/2)=n^(-3), the exact sinh-series bound gives
 0<E_n'(delta)-k delta^4/24 <=(7/820)n^(-14).
For y_k(r)=k r^5/120+r^(41/8), the extra boundary slope is
 (41/8)n^(-99/8), which is strictly larger for every n>=2.
Consequently E_n'(delta)<y_k'(delta), contrary to the static implication
in (5.13) from absolute monotonicity and the real energy bound. The
example has no hypothetical singular endpoint; it tests that stated
static implication rather than reconstructing the whole contradiction.

Independently, fix b=1 and any C>=0 in (5.18). For every m>=1 set
 k=2^(16m), delta=k^(-3/2), r=delta/256. The nonlinear term divided by
the available curvature gap is at least 2^(15m)*sqrt(6)/369>1.
Hence the claimed strict subsolution inequality fails at an interior
point for arbitrarily large k. Multiplication by any fixed b>0 still
gives an unbounded ratio. The small-coefficient inequality (5.12) holds
at these same points. This does not use a fluid example or a
possible typographical error in a time derivative.

Changing only the radius power does not repair this barrier. For
 y=k r^5/120+r^(5+eta), 0<eta<1/2, delta=k^(-alpha),
the subsolution balance requires alpha>=3/(1-2eta), whereas the shear
boundary balance requires alpha<=2/(2-eta). These conditions are
incompatible. For eta>=1/2 the nonlinear term already defeats the gap
as r tends to zero at fixed sufficiently large k.

A more general necessary condition is also useful. If a C2 profile has
positive first/second derivatives, y'(r)/r^4 tends to k/24 at zero, and
 y''>4y'/r+b r^(-3/2)y''sqrt(y'),
then z=y'/r^4 is increasing and
 y'(delta)-k delta^4/24 >= b k^(3/2)delta^(9/2)/(3sqrt(24)).
This follows by integrating z'>=b k^(3/2)r^(-1/2)/(6sqrt(24)).
At the proposed radius it exceeds the exact shear boundary remainder
for arbitrarily large k. Thus replacing only the correction profile at
that radius is insufficient for this static comparison scheme. An
additional dynamical hypothesis or a stronger signed nonlinear estimate
would need its own proof. The general arbitrary-data R3/T3 payment is
still OPEN; no existing continuation theorem or axiom is changed here.
"""
import json

import sympy as s


def require(condition, label):
    if not bool(condition):
        raise ArithmeticError(label)


def zero(expression, label):
    require(s.simplify(s.expand(expression)) == 0, label)


def heat_shear():
    n = s.symbols('n', integer=True, positive=True)
    x, y, z, t, r, B = s.symbols('x y z t r B', positive=True)
    u = s.Matrix([0, B*s.exp(-n*n*t)*s.sin(n*x), 0])
    jac = u.jacobian([x, y, z])
    lap = s.Matrix([sum(s.diff(a, q, 2) for q in [x, y, z]) for a in u])
    zero(s.trace(jac), 'physical incompressibility')
    require(jac*u == s.zeros(3, 1), 'the ENTIRE physical nonlinearity vanishes')
    require(s.simplify(s.diff(u, t)-lap) == s.zeros(3, 1),
            'actual unforced positive-viscosity PDE, pressure zero')
    zero(s.integrate(s.sin(n*x)**2, (x, 0, 2*s.pi))-s.pi,
         'integer-frequency real energy independent of n')
    # cos(nx) sinh(n y1) is the imaginary velocity after extension.
    zero(s.integrate(s.cos(n*x)**3, (x, 0, 2*s.pi)),
         'the entire signed nonlinear imaginary-boundary flux vanishes')
    E = (2*n*r*s.cosh(2*n*r)-s.sinh(2*n*r))/(128*n**3)-r**3/48
    Ep = r*r/s.Integer(16)*(s.sinh(2*n*r)/(2*n*r)-1)
    zero(s.diff(E, r)-Ep, 'exact whole radial boundary energy')
    integrand = (r*r-z*z)*s.sinh(n*z)**2/s.Integer(32)
    zero(s.integrate(integrand, (z, -r, r))-E,
         'complete imaginary ball, not a slab or radial sample')
    series = s.series(E, r, 0, 10).removeO()
    zero(series-(n*n*r**5/120+n**4*r**7/840+n**6*r**9/11340),
         'three complete positive radial moments')
    zero(s.factor(s.diff(series, r, 5).subs(r, 0))-n*n,
         'fifth derivative k=n^2')
    # For any field, the r^5 coefficient is (4pi/15)||grad u||2^2.
    Z = n*n/(32*s.pi)
    zero(n*n-32*s.pi*Z, 'the inventory measures actual enstrophy')
    require(s.limit(E/r**5, r, 0) == n*n/120, 'leading jet is not changed')
    return dict(actual_unforced=True, entire_extension=True,
                initial_real_energy='exp(2)/(32*pi)', initial_Lp_independent_of_n=True,
                nonlinear_acceleration='0', canonical_pressure='0',
                signed_complex_nonlinear_flux='0', k='n^2',
                imaginary_energy=str(E), energy_time_derivative='-2*n^2*E<0')


def slope_comparison():
    # For x<=1 the successive sinh remainder terms from j=2 onward
    # have ratio <=1/42. All terms are nonnegative, at every age/radius.
    tail = s.Rational(1, 120)/(1-s.Rational(1, 42))
    require(tail == s.Rational(7, 820) < s.Rational(1, 100),
            'outward bound for the ENTIRE sinh remainder')
    p = s.Rational(41, 8)
    n = s.symbols('n', positive=True)
    ratio = s.factor((tail*n**(-14))/(p*n**(-s.Rational(99, 8))))
    zero(ratio-s.Rational(14, 8405)*n**(-s.Rational(13, 8)),
         'outward boundary remainder ratio')
    require(s.Rational(14, 8405) < 1, 'strict slope reversal for all n>=2')
    return dict(sinh_tail_bound=str(tail), delta='n^(-3)',
                slope_remainder_upper='(7/820)n^(-14)',
                barrier_remainder='(41/8)n^(-99/8)',
                ratio_upper=str(ratio), static_boundary_claim=False)


def subsolution_comparison():
    x, k = s.symbols('x k', positive=True)
    y = k*x**5/120+x**s.Rational(41, 8)
    yp, ypp = s.diff(y, x), s.diff(y, x, 2)
    gap = s.factor(ypp-4*yp/x)
    zero(gap-s.Rational(41, 64)*x**s.Rational(25, 8),
         'the leading curvature cancels EXACTLY')
    lower = k**s.Rational(3, 2)*x**s.Rational(7, 2)/(6*s.sqrt(24))
    # y''>=kr^3/6 and sqrt(y')>=sqrt(k/24)r^2.
    lower_ratio = s.factor(lower/gap)
    m = s.symbols('m', integer=True, positive=True)
    substituted = s.simplify(lower_ratio.subs({k:2**(16*m), x:2**(-24*m-8)}))
    zero(substituted-2**(15*m)*s.sqrt(6)/369,
         'uniform interior counterexample for arbitrarily large k')
    require(2**15*2 > 369, 'even the outward lower bound sqrt6>2 defeats the gap')
    cases = []
    for j in [1, 2, 3]:
        kv, rv = 2**(16*j), s.Rational(1, 2**(24*j+8))
        delta = s.Rational(1, 2**(24*j))
        require(0 < rv < delta < 1, 'strictly interior comparison point')
        p, pp = yp.subs({k:kv, x:rv}), ypp.subs({k:kv, x:rv})
        require(p**3 < rv**10, 'the stated small-coefficient condition STILL holds')
        g = pp-4*p/rv
        nonlinear_squared = pp**2*p/rv**3
        require(g > 0 and nonlinear_squared > g*g,
                'exact squared comparison, no floating point roots')
        cases.append(dict(k=str(kv), delta=str(delta), r=str(rv),
                          small_coefficient_condition=True,
                          nonlinear_exceeds_curvature=True))
    return dict(b='1', C='any nonnegative value',
                available_gap=str(gap), nonlinear_to_gap_lower=str(substituted),
                claimed_subsolution=False, cases=cases)


def radius_repairs():
    eta, r, k = s.symbols('eta r k', positive=True)
    y = k*r**5/120+r**(5+eta)
    gap = s.simplify(s.diff(y, r, 2)-4*s.diff(y, r)/r)
    zero(gap-eta*(5+eta)*r**(3+eta), 'general power-correction gap')
    needed = 3/(1-2*eta)
    allowed = 2/(2-eta)
    zero(needed-allowed-(4+eta)/((1-2*eta)*(2-eta)),
         'incompatible radius exponents throughout 0<eta<1/2')
    require((needed-allowed).subs(eta, s.Rational(1, 8)) == s.Rational(44, 15),
            'original power requires alpha>=4 and alpha<=16/15')
    return dict(eta_domain='0<eta<1/2', subsolution_requires_alpha=str(needed),
                shear_boundary_allows_alpha=str(allowed),
                strictly_positive_gap='(4+eta)/((1-2eta)(2-eta))',
                changing_only_radius_power=False)


def profile_repairs():
    r, delta, k, b = s.symbols('r delta k b', positive=True)
    production = b*k**s.Rational(3, 2)*r**s.Rational(7, 2)/(6*s.sqrt(24))
    excess = delta**4*s.integrate(production/r**4, (r, 0, delta))
    zero(excess-b*k**s.Rational(3, 2)*delta**s.Rational(9, 2)/(3*s.sqrt(24)),
         'integrated necessary slope from ANY admissible positive profile')
    n = s.symbols('n', positive=True)
    lower = s.simplify(excess.subs({k:n*n, delta:n**(-3), b:1}))
    ratio = s.simplify(lower/(s.Rational(7, 820)*n**(-14)))
    zero(ratio-s.Rational(205, 63)*s.sqrt(6)*n**s.Rational(7, 2),
         'any-profile boundary gap, with exact integrated constant')
    require(s.Rational(205, 63)*2 > 1, 'uniform counter-gap for every n>=2')
    return dict(profile_hypotheses='C2, yprime,ysecond>0, yprime/r^4 -> k/24',
                necessary_boundary_excess=str(excess),
                necessary_to_available_ratio_at_b1=str(ratio),
                changing_only_profile_at_original_radius=False,
                new_signed_estimate_or_dynamical_hypothesis='not supplied')


def main():
    for name, result in [('physical_shear', heat_shear()),
                         ('static_boundary', slope_comparison()),
                         ('interior_subsolution', subsolution_comparison()),
                         ('radius_repair', radius_repairs()),
                         ('general_profile_repair', profile_repairs())]:
        print(json.dumps(dict(test=name, result=result), sort_keys=True))
    print(json.dumps(dict(status='PASS', counterexample_scope='stated comparison scheme',
                          global_regularity='OPEN', new_Lean_declarations=0), sort_keys=True))


if __name__ == '__main__':
    main()
