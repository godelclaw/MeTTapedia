#!/usr/bin/env python3
"""Exact constants for the actual inherited parent's weak-L6 bound.

The drift-independent Nash bound, time splitting, Lorentz projection
and shared-line consumer are analytic in README.md. Finite algebra does
not certify those continuum arguments or the unpaid generated sparseness.
"""

import json
import sympy as s


def require(ok, label):
    if not bool(ok):
        raise ArithmeticError(label)


def zero(value, label):
    require(s.simplify(value) == 0, label)


def main():
    C, nu, delta, energy, level, age = s.symbols(
        'C nu delta E0 level age', positive=True)
    A = energy/(2*nu)
    far = s.sqrt(2)*C*nu**(-s.Rational(3, 4))*s.sqrt(A)/delta
    cutoff = (2*far/level)**4
    zero(far*cutoff**(-s.Rational(1, 4))-level/2,
         'the older ages are bounded by half the observation level')
    measure_bound = s.factor(4*cutoff*A/(delta**2*level**2))
    zero(measure_bound-256*C**4*nu**(-3)*delta**(-6)*A**3/level**6,
         'recent-age Chebyshev and the original time energy give weak L6')
    K = 2**s.Rational(5, 6)*C**s.Rational(2, 3)*s.sqrt(energy)/(nu*delta)
    zero(K**6-level**6*measure_bound, 'the original-data endpoint constant')
    zero(s.integrate(age**(-s.Rational(3, 2)), (age, s.symbols('a', positive=True), s.oo))
         -2/s.sqrt(s.symbols('a', positive=True)), 'the far-age squared kernel is integrable')

    C4, C8, k, ell = s.symbols('C4 C8 k ell', positive=True)
    r = s.symbols('r', positive=True)
    high4 = ell**4*(k/ell)**6+s.integrate(4*r**3*(k/r)**6, (r, ell, s.oo))
    low8 = s.integrate(8*r**7*(k/r)**6, (r, 0, ell))
    zero(high4-3*k**6/ell**2, 'the large-input part has a strong L4 bound')
    zero(low8-4*k**6*ell**2, 'the small-input part has a strong L8 bound')
    projected_distribution = C4**4*high4/ell**4+C8**8*low8/ell**8
    CQ = 2*(3*C4**4+4*C8**8)**s.Rational(1, 6)
    zero((2*ell)**6*projected_distribution-(CQ*k)**6,
         'the exact weak-L6 projection constant uses the same input')

    V, eps, c, omega, v3, q = s.symbols('V eps c Omega v3 q', positive=True)
    curlK = s.sqrt(2)*CQ*K
    physicalK = V**s.Rational(1, 6)*curlK
    radius = c*s.sqrt(nu/omega)
    fraction = physicalK**6/((eps*omega)**6*v3*radius**3)
    zero(fraction-physicalK**6/(v3*eps**6*c**3*nu**s.Rational(3, 2)*omega**s.Rational(9, 2)),
         'physical volume and the critical ball give the parent exponent nine halves')
    threshold = (2*physicalK**6/(v3*eps**6*c**3*nu**s.Rational(3, 2)*q**3))**s.Rational(2, 9)
    zero(fraction.subs(omega, threshold)-q**3/2,
         'one original threshold pays the prescribed parent bad-volume fraction')
    require(s.Rational(9, 10) < s.Rational(15, 16),
            'the same jointly selected line fits the old analytic slice constant')
    zero(s.Rational(32, 65)-s.Rational(16, 65)-s.Rational(16, 65),
         'the component threshold retains one shared parent error')

    # Whole-space NS scaling changes the original fixed window as well.
    zero(2-s.Rational(3, 6)-s.Rational(3, 2), 'the physical gradient weak-L6 degree')
    zero(-s.Rational(1, 2)+2-s.Rational(3, 2), 'the original-data constant has the same degree')
    zero(6*s.Rational(3, 2)-2*s.Rational(9, 2),
         'the critical parent bad-volume fraction is scale invariant')
    return {
        'actual_parent': 'M(t)=delta^-1 integral_(t-delta)^t P_(s,t)grad u(s)ds, same actual incompressible drift',
        'original_energy_budget': str(A),
        'input_smoothing': '||P_(s,t)||_(L2->Linfinity)<=C[nu(t-s)]^(-3/4); mean-zero input on T3',
        'recent_age_L2_square': 'min(a,delta) A_energy/delta^2',
        'older_age_Linfinity': 'sqrt2 C nu^(-3/4) sqrt(A_energy) a^(-1/4)/delta, zero if a>=delta',
        'distribution_bound': str(measure_bound),
        'original_weak_L6_constant': str(K),
        'projection_weak_L6_constant': str(CQ),
        'physical_curl_parent_constant': str(physicalK),
        'critical_parent_volume_fraction': str(s.factor(fraction)),
        'parent_record_threshold': str(threshold),
        'same_line_parameters': 'lambda=32/65, eps=16/65, q=9/10; union generated and inherited bad sets in volume BEFORE selecting one diameter',
        'still_unpaid': 'generated eta critical-volume sparseness and compatible physical holomorphic slice; PGR6',
        'scope': 'analytic all-amplitude, all-prefix inherited-parent estimate on R3/T3; not a strong-L6 assertion or arbitrary-data continuation theorem',
    }


if __name__ == '__main__':
    print(json.dumps(main(), indent=2, sort_keys=True))
