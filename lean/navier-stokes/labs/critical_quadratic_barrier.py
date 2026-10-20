#!/usr/bin/env python3
"""Exact fixtures for a fixed critical quadratic-reserve obstruction.

All Fourier outputs of the actual NS tangent are retained. The global
triangular flow, whole-space localization, symbol classification and
rotation averaging are analytic in README.md, not Lean certificates.
The result does not exclude reserves depending on initial data or history.
"""

import itertools
import json
from math import isqrt

import sympy as s

from solenoidal_geometric_cost import (
    Q, add, cross, eqv, f, harmonic, pm, projection, scale, velocity_time_jets,
)
from vorticity_direction_payment import zero


def critical_multiplier(field):
    result = {}
    for k, value in field.items():
        radius2 = sum(j*j for j in k)
        radius = isqrt(radius2)
        if radius*radius != radius2:
            raise ArithmeticError(('initial carrier norm is not an exact integer', k))
        result[k] = value*Q(radius)
    return f.clean(result)


def quadratic_gram(basis, transform):
    return s.Matrix(len(basis), len(basis), lambda i, j:
                    s.Rational(pm.mean(f.dot(transform(basis[i]), basis[j]))))


def complete_triad():
    basis = [
        [{}, harmonic((3, 0, 0)), {}],
        [{}, {}, harmonic((0, 4, 0), 'cos')],
        [{}, {}, harmonic((3, 4, 0), 'cos')],
    ]
    a, b, c, nu = s.symbols('a b c nu', real=True)
    coefficients = [a, b, c]
    lam = lambda v: [critical_multiplier(q) for q in v]
    gram = quadratic_gram(basis, lam)
    if gram != s.diag(s.Rational(3, 2), 2, s.Rational(5, 2)):
        raise ArithmeticError('complete critical Gram matrix')
    euler_rate, helicity_rate, enstrophy_euler_rate = 0, 0, 0
    for i, j, k in itertools.product(range(3), repeat=3):
        source = projection(cross(basis[j], f.curl(basis[k])))
        factor = coefficients[i]*coefficients[j]*coefficients[k]
        euler_rate += 2*s.Rational(pm.mean(f.dot(lam(basis[i]), source)))*factor
        helicity_rate += 2*s.Rational(pm.mean(f.dot(f.curl(basis[i]), source)))*factor
        enstrophy_euler_rate += 2*s.Rational(pm.mean(
            f.dot(f.curl(basis[i]), f.curl(source))))*factor
    zero(euler_rate+2*a*b*c, 'the complete Euler cubic coefficient')
    zero(helicity_rate, 'helicity retains every nonlinear output')
    zero(enstrophy_euler_rate+18*a*b*c, 'the entire enstrophy production polynomial')
    viscous_gram = quadratic_gram(basis, lambda v:
        [critical_multiplier(f.lap(q)) for q in v])
    vector = s.Matrix(coefficients)
    viscous_rate = 2*nu*(vector.T*viscous_gram*vector)[0]
    zero(viscous_rate+nu*(27*a*a+64*b*b+125*c*c),
         'all physical viscosity coefficients')
    helicity_gram = quadratic_gram(basis, f.curl)
    if helicity_gram != s.zeros(3):
        raise ArithmeticError('zero initial helicity on the full family')
    viscous_helicity_gram = quadratic_gram(basis, lambda v:
        f.curl([f.lap(q) for q in v]))
    if viscous_helicity_gram != s.zeros(3):
        raise ArithmeticError('zero complete viscous helicity rate')
    enstrophy_viscous_gram = s.Matrix(3, 3, lambda i, j:
        s.Rational(pm.mean(f.dot(f.curl(basis[i]),
                                  f.curl([f.lap(q) for q in basis[j]])))))
    zero(2*nu*(vector.T*enstrophy_viscous_gram*vector)[0]
         +nu*(81*a*a+256*b*b+625*c*c),
         'the entire physical enstrophy diffusion polynomial')
    sample = add(basis[0], basis[1], scale(-1, basis[2]))
    jets, pressures = velocity_time_jets(sample, Q(1), 1)
    if any(pressures[0]):
        raise ArithmeticError('canonical pressure must vanish')
    direct_M_rate = s.Rational(2*pm.mean(f.dot(lam(sample), jets[1])))
    zero(direct_M_rate+214, 'independent full positive-viscosity tangent')
    nonlinear = projection(cross(sample, f.curl(sample)))
    eqv(nonlinear, add(jets[1], scale(-1, [f.lap(q) for q in sample])),
        'the same actual momentum equation, not a triad evolution')
    w = f.curl(sample)
    g = s.Rational(pm.mean(f.dot(w, f.matvec(f.jac(sample), w))))
    zero(g-9, 'genuine vorticity stretching at the selected phase')
    Zrate = s.Rational(2*pm.mean(f.dot(w, f.curl(jets[1]))))
    zero(Zrate+944, 'the entire enstrophy rate at unit amplitude')
    A, viscosity = s.symbols('A viscosity', positive=True)
    complete_rate = s.expand((euler_rate+viscous_rate).subs(
        {a: A, b: A, c: -A, nu: viscosity}))
    zero(complete_rate-(2*A**3-216*viscosity*A*A),
         'all-amplitude critical growth polynomial')
    zero(complete_rate.subs(A, 216*viscosity)-216**3*viscosity**3,
         'strict actual viscous growth at a fixed explicit amplitude')
    return {
        'datum': 'u=(0,a*sin(3x),b*cos(4y)+c*cos(3x+4y))',
        'critical_energy': '(3a^2+4b^2+5c^2)/2',
        'complete_rate': '-2abc-nu*(27a^2+64b^2+125c^2)',
        'initial_helicity_and_rate': 'both exactly zero',
        'positive_case': 'a=b=A,c=-A,A=216nu; Mprime=216^3*nu^3>0',
        'vorticity_stretching': '-9abc',
        'enstrophy_rate': '-18abc-nu*(81a^2+256b^2+625c^2)',
        'nonlinear_output_mode_count': len(set().union(*(q.keys() for q in nonlinear))),
        'full_viscous_tangent_mode_count': len(set().union(*(q.keys() for q in jets[1]))),
        'canonical_pressure': 'zero; the full-cost Xi is nonpositive along the actual triangular flow',
        'scope': 'full initial algebra exact; positive interval and global triangular regularity analytic',
    }


def symbol_stabilizer():
    alpha, gamma, x, y = s.symbols('alpha gamma x y', real=True)
    K = s.Matrix([[alpha, x+s.I*y], [x-s.I*y, gamma]])
    J = s.Matrix([[0, -1], [1, 0]])
    commutator = K*J-J*K
    expected = s.Matrix([[2*x, gamma-alpha], [gamma-alpha, -2*x]])
    if commutator != expected:
        raise ArithmeticError('complete Hermitian stabilizer equations')
    c, d, angle = s.symbols('c d angle', real=True)
    critical = s.Matrix([[c, -s.I*d], [s.I*d, c]])
    rotation = s.Matrix([[s.cos(angle), -s.sin(angle)],
                         [s.sin(angle), s.cos(angle)]])
    for entry in critical*rotation-rotation*critical:
        zero(entry, 'the complete transverse metric commutes with all axis rotations')
    for sign in (-1, 1):
        vector = s.Matrix([1, sign*s.I])
        for entry in critical*vector-(c+sign*d)*vector:
            zero(entry, 'both helicity eigenvalues and coercivity')
    return {
        'assumptions': 'continuous Hermitian translation-invariant symbol, SO(3) covariance, degree-one NS scaling; coercive on k-perp; rotation-averaging extension uses one symbol for all data',
        'classified_symbol': 'c*|k|*Pi_k+d*i*[k]_cross',
        'quadratic_form': 'c*||Lambda^(1/2)u||_2^2+d*integral u.curl(u)',
        'coercivity': 'c>|d|; the eigenvalues on k-perp are (c+d)|k| and (c-d)|k|',
        'scope': '2x2 identities exact; Fourier-symbol classification and R3 rotational averaging analytic',
    }


def whole_space_localization():
    amplitude, nu, I2, I3 = s.symbols('amplitude nu I2 I3', positive=True)
    cubic = 2*amplitude**3*I3
    viscosity = -216*nu*amplitude**2*I2
    chosen = 216*nu*I2/I3
    rate = s.factor((cubic+viscosity).subs(amplitude, chosen))
    zero(rate-216**3*nu**3*I2**3/I3**2,
         'the localized finite-energy field retains a strict sign')
    r, a = s.symbols('r a', positive=True)
    zero((r**-3)*(r**3)*(2*a**3*I3-216*nu*a*a*I2)
         -(2*a**3*I3-216*nu*a*a*I2), 'the physical-volume normalization')
    return {
        'field': 'u_R=Pi_sol[chi(x/R)*U], with chi_hat real, even, nonnegative and compact smooth',
        'initial_class': 'real divergence-free Schwartz; disjoint nonzero Fourier packets for large R',
        'normalized_critical_rate_limit': '2*A^3*I3-216*nu*A^2*I2, Ij=integral chi^j>0 for j=2,3',
        'positive_choice': 'A=216*nu*I2/I3',
        'helicity': 'zero per packet; initial viscous helicity rate zero; full Euler helicity rate cancels',
        'scope': 'localization estimates and actual local interval analytic; no R3 global regularity claim',
    }


def main():
    print(json.dumps({
        'complete_actual_triad': complete_triad(),
        'symbol_stabilizer': symbol_stabilizer(),
        'whole_space_localization': whole_space_localization(),
        'status': 'fixed coercive critical quadratic metric rejected; data-dependent/history payment OPEN',
    }, indent=2, sort_keys=True))


if __name__ == '__main__':
    main()
