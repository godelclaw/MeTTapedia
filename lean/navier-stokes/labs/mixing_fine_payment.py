"""Exact constants for a uniform complete triangular fine-history price.

The actual PDE, stochastic representation and functional estimates are
analytic arguments in README.md, not new Lean proofs. The result covers
the stated periodic shear/passive-scalar family, not arbitrary data.
"""
import json

import sympy as s

from pressure_forecast_payment import require, zero


def entropy_geometry():
    q, G, c = s.symbols('q G c', nonnegative=True)
    b = s.symbols('b', positive=True)
    den = q + b*b
    zero(s.together(q*(b*b*G+c)/den**2-c/den
                    -b*b*(q*G-c)/den**2),
         'the complete entropy dominates D with coefficient |omega|^2/r')
    w = s.Matrix(s.symbols('w0:3', real=True))
    d = s.Matrix(s.symbols('d0:3', real=True))
    zero(s.expand(w.dot(w)*d.dot(d)-w.cross(d).dot(w.cross(d))-w.dot(d)**2),
         'the Gram deficit is a square for each actual spatial derivative')
    zero(q*(q+b*b)-q*q-b*b*q, 'q/sqrt(q+b^2)<=sqrt(q)')
    require(s.Rational(17,4)**3 < 81, 'the arc denominator power is below nine')
    zero((2*s.Rational(3,4))/9-s.Rational(1,6), 'the arc density lower bound')
    delta, g, pi, M = s.symbols('delta g pi M', positive=True)
    zero(4*delta/(2*pi)*g*g/6-delta*g*g/(3*pi), 'normalized arc integration')
    zero((delta*g*g/(3*pi)).subs({pi:4,delta:1/(2*M)})-g*g/(24*M),
         'pi<4 and delta=1/(2max(1,g)) give the fixed arc constant')
    cb = s.Rational(5,16)**2*s.Rational(1,3)*s.Rational(1,24)
    a = 3*cb/8
    zero(cb-s.Rational(25,18432), 'the mixing entropy density lower bound')
    zero(a-s.Rational(25,49152), 'the integrated account keeps its original credit')
    return a


def characteristic_constants():
    tau, eps, z = s.symbols('tau eps z', positive=True)
    zero(s.integrate(s.exp(-eps*(tau-z))*s.exp(-eps*z), (z,0,tau))
         -tau*s.exp(-eps*tau), 'the actual backward-time parent coefficient')
    zero(tau*s.integrate(2*eps*z, (z,0,tau))-eps*tau**3,
         'the Brownian reference-phase second moment')
    zero(s.Rational(3,4)*s.Rational(1,2)-s.Rational(1,16)-s.Rational(5,16),
         'the common patch cos y>=1/2 retains its derivative amplitude')
    moment = s.integrate((tau*tau+2)*s.exp(-2*eps*tau), (tau,0,s.oo))
    zero(moment-1/(4*eps**3)-1/eps, 'the complete original-parameter tail price')
    require(s.Rational(1,4)+s.Rational(1,64)**2 < 1,
            'the small-viscosity tail has a parameter-uniform coefficient')


def every_prefix(a):
    require(8**2*3 < 14**2, '8sqrt3<14 on all early prefixes')
    require(1/a < 13**3, 'the entropy lower-bound cube root')
    early_large = 1/(2*a)+s.Rational(13,8)
    require(early_large < 1000, 'the whole interval 2<=S<=T has a fixed price')
    require(4/a < 20**3, 'the late entropy-account cube root')
    late = 4/a+20
    require(late < 8000, 'the entire tail S>=T has a fixed price')
    zero((1/s.Rational(1,64)**2+2)/2-2049,
         'moderate viscosity gives an original-parameter peak bound')
    require(2050 < 46**2 and 46**4 < 5_000_000,
            'the moderate-Re complete source price has a uniform coefficient')
    zero(s.Rational(7,3)-1-s.Rational(4,3), 'physical signed-bill amplitude')
    zero(s.Rational(2,3)+s.Rational(2,3)+1-1-s.Rational(4,3),
         'the original-data payment has the same physical amplitude')
    return {'mixing_interval_price_upper_bound': str(early_large),
            'complete_tail_price_upper_bound': str(late),
            'moderate_Re_source_multiplier_upper_bound': 5_000_000}


def main():
    a = entropy_geometry()
    characteristic_constants()
    prices = every_prefix(a)
    print(json.dumps({
        'class': 'actual unforced periodic shear/passive scalar, initial (sin y,0,sin x)',
        'viscosity': 'every epsilon>0', 'prefix': 'every S>0',
        'original_energy': 1, 'original_threshold': 'sqrt2, fixed',
        'fine_heat_window': '0<=rho<=log2, fixed',
        'paid_entropy_during_mixing': 'A_b>=25tau/18432 for 1<=tau<=T',
        'integrated_entropy_coercivity': str(a),
        'complete_price_constant': '5,000,000(1+C_*), independent of epsilon,S',
        'C_*': 'existing fixed-torus complete heat-source constant at unit heat clock',
        'candidate_JF3_on_this_entire_family': 'analytic proof',
        'PDE_stochastic_and_function_space_arguments': 'analytic, not new Lean proofs',
        'arbitrary_data_R3_and_T3': 'OPEN',
        'reciprocally_amplifying_parents': 'OPEN', **prices
    }, indent=2, sort_keys=True))


if __name__ == '__main__':
    main()
