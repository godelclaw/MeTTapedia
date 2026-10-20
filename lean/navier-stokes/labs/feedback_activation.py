#!/usr/bin/env python3
"""Exact data for activation of an actual unforced feedback remainder.

The global maximum argument, Euler interval, uniform local inviscid limit
and positive-viscosity scalar comparison are analytic in README.md.
The reference uses the original heat head, not the intrinsic-lag cap.
No cascade, singularity or newly Lean-certified theorem is asserted.
"""

import json

import sympy as s

from green_history_payment import datum
from solenoidal_geometric_cost import Q, f, harmonic, pm, velocity_time_jets
from vorticity_direction_payment import zero


def at_peak(field, c, sign):
    phases = [sign*(1-s.I*c)/s.sqrt(2), s.Integer(c), s.Integer(c)]
    value = s.simplify(s.expand_complex(sum(
        (s.Rational(a.x)+s.I*s.Rational(a.y))
        *s.prod(phases[j]**k[j] for j in range(3))
        for k, a in field.items())))
    zero(s.im(value), 'the peak evaluation is real')
    return s.simplify(s.re(value))


def full_peak_geometry():
    u = datum(-1)
    f.equal(pm.divergence(u), {},
            'the full initial field is solenoidal')
    jets, pressures = velocity_time_jets(u, Q(0), 1)
    if not jets[1][1]:
        raise ArithmeticError('the full equation must retain the generated transverse component')
    p = f.mul(f.add(harmonic((1, 0, 0)),
                   f.scale(Q(2, 3), f.mul(harmonic((1, 0, 0), 'cos'),
                                         harmonic((0, 1, 0), 'cos')))),
              harmonic((0, 0, 1)))
    f.equal(pressures[0], p, 'all canonical pressure modes')
    energy = f.scale(Q(1, 2), f.dot(u, u))
    B = f.jac(u)
    w = f.curl(u)
    G = f.jac(w)
    values = []
    for c in (-1, 1):
        for sign in (-1, 1):
            evaluate = lambda field: at_peak(field, c, sign)
            v = s.Matrix([evaluate(a) for a in u])
            gradient = s.Matrix([[evaluate(a) for a in row] for row in B])
            grad_p = s.Matrix([evaluate(a) for a in f.grad(p)])
            tangent = s.Matrix([evaluate(a) for a in jets[1]])
            hessian = s.Matrix(3, 3, lambda i, j:
                               evaluate(f.diff(f.diff(energy, i), j)))
            if gradient != s.zeros(3) or hessian != s.diag(-2, -3, -2):
                raise ArithmeticError(('full global peak geometry', c, sign))
            zero(v.dot(v)-6, 'global peak value')
            for a in tangent+grad_p:
                zero(a, 'the complete Euler tangent is pressure acceleration at the peak')
            zero(-v.dot(grad_p)-s.Rational(1, 3), 'global peak speed production')
            zero(grad_p.dot(grad_p)-s.Rational(1, 18), 'generated pressure self-pairing')
            heat = s.Matrix([evaluate(f.lap(a)) for a in u])
            zero(v.dot(heat)+7, 'the entire positive-viscosity peak correction')
            zero(sum(evaluate(a)**2 for row in G for a in row)-s.Rational(9, 2),
                 'the retained initial vorticity diffusion at every maximum')
            values.append({'cos_y': c, 'cos_z': c, 'peak_sign': sign,
                           'pressure_production': '1/3', 'kinetic_diffusion_pairing': '-7'})
    x, c = s.symbols('x c', real=True)
    zero(1+c*c-(s.cos(x)-c*s.sin(x))**2
         -(s.sin(x)+c*s.cos(x))**2, 'exact transverse square for the global maximum')
    d = s.symbols('d', nonnegative=True)
    zero(6-((1+d)**2+1+d*d)-2*(1-d)*(d+2),
         'the remaining global bound for d=abs(cos y)<=1')
    return {
        'datum': 'U=(cos y+cos z,0,cos x-sin x*cos y)',
        'global_speed': 'sqrt(6)',
        'all_global_maxima': values,
        'Euler_global_speed_derivative': '1/(3sqrt(6))',
        'positive_viscosity_derivative': '(1/3-7*epsilon)/sqrt(6)',
        'initial_vorticity_gradient_squared': '9/2',
        'generated_transverse_component_modes': len(jets[1][1]),
        'scope': 'exact full initial geometry; positive intervals require the analytic local argument',
    }


def leading_activation():
    tau = s.symbols('tau', positive=True)
    M0 = s.sqrt(6)
    Mprime = 1/(3*s.sqrt(6))
    ratio_slope = s.simplify(Mprime/M0)
    zero(ratio_slope-s.Rational(1, 18), 'the global speed ratio starts growing')
    cutoff_coefficient = 3*ratio_slope**2
    zero(cutoff_coefficient-s.Rational(1, 108), 'the actual C1 cutoff activation')
    source_coefficient = cutoff_coefficient/(18*s.sqrt(2))
    zero(source_coefficient-1/(1944*s.sqrt(2)), 'the complete leading pressure source')
    scalar_coefficient = source_coefficient/4
    zero(scalar_coefficient-1/(7776*s.sqrt(2)), 'the transported scalar leading coefficient')
    zero(s.diff(scalar_coefficient*tau**4, tau)-source_coefficient*tau**3,
         'transport only changes the next order for a zero-initial scalar')
    return {
        'head': 'original heat head; equivalently lag>=prescribed H and A=M0',
        'Euler_cutoff': '1-beta=tau^2/108+o(tau^2)',
        'Euler_source_at_peak': 'tau^3/(1944sqrt(2))+o(tau^3)',
        'Euler_scalar_at_peak': 'X0=tau^4/(7776sqrt(2))+o(tau^4)>0 on a short interval',
        'scope': 'expansion and interval analytic; coefficient identities exact',
    }


def physical_viscous_limit():
    a, nu, delta = s.symbols('a nu delta', positive=True)
    eps = nu/a
    # u=a V(a t,x), p=a^2 P(a t,x), Xi=(a^2/nu)X(a t,x).
    zero(a*(a*a/nu)/(a**3/nu)-1, 'the actual scalar transport factor')
    zero((a**3/nu)/(a**3/nu)-1, 'the normalized pressure source')
    zero((nu*a)/(a**3/nu)-eps**2, 'all magnitude diffusion is retained')
    zero(a*a/(a**3/nu)-eps, 'all geometric depletion is retained')
    zero(s.sqrt(a*a*s.Symbol('omega2', nonnegative=True)+delta)/a
         -s.sqrt(s.Symbol('omega2', nonnegative=True)+delta/a**2),
         'the fixed physical regularizer is rescaled correctly')
    zero(eps**2/s.sqrt(delta/a**2)-nu**2/(a*s.sqrt(delta)),
         'the possible vorticity-zero diffusion remains uniformly small')
    initial_rate = -eps**2*s.Rational(9, 2)/s.sqrt(delta/a**2)
    zero(initial_rate+9*nu**2/(2*a*s.sqrt(delta)),
         'the same actual remainder first becomes negative before its positive return')
    zero((a*a/nu)/a-a/nu, 'the actual positive-history interval cost')
    return {
        'physical_datum': 'a U, fixed nu>0 and fixed prescribed H>0, delta=H^-2',
        'normalized_equation': 'L_(V_epsilon,epsilon)X=-C_epsilon.grad P_epsilon/sqrt(2)-epsilon*J_(delta/a^2)-epsilon^2*A_(delta/a^2)',
        'complete_sink_bound': 'O(nu/a)+O(nu^2/(a*sqrt(delta))) -> 0, including vorticity zeros',
        'actual_unforced_conclusion': 'for every sufficiently large finite a, integral||(Xi_feedback)_+||_infinity >= c*a/nu on a short prefix within H',
        'initial_normalized_scalar_rate_at_peak': '-9*nu^2/(2*a*sqrt(delta))<0; all negative history is retained',
        'limitation': 'finite bursts; not a Q0 refutation, growing-vorticity claim, intrinsic-lag activation or an infinite cascade',
        'scope': 'local PDE existence, inviscid limit and scalar comparison analytic, not Lean-certified',
    }


def main():
    print(json.dumps({
        'full_global_peak_geometry': full_peak_geometry(),
        'leading_activation': leading_activation(),
        'physical_viscous_limit': physical_viscous_limit(),
        'status': 'actual unforced activation analytic; arbitrary-data signed-history payment OPEN',
    }, indent=2, sort_keys=True))


if __name__ == '__main__':
    main()
