#!/usr/bin/env python3
"""Exact fixtures for an unforced parent-transition speed limit.

The weak-momentum identity, total-variation reserve and hidden-parent
application are analytic in README.md, not Lean-certified. Gaussian
endpoint pairs here are kinematic probes, not constructed NS trajectories.
The Fourier fixture retains the complete pressure and nonlinear tangent.
"""

import json

import sympy as s

from green_history_payment import datum
from solenoidal_geometric_cost import (
    f, pm, Q, cross, projection, velocity_time_jets,
)
from renewal_scale_toll import X, gaussian_integral, derivative
from vorticity_direction_payment import zero


def gaussian_probe():
    x, y, z = X
    P = s.Matrix([-y, x, 0])
    B = s.Matrix(3, 3, lambda i, j: derivative(P[i], j))
    lap = s.Matrix([sum(derivative(derivative(a, j), j) for j in range(3))
                    for a in P])
    zero(s.trace(B), 'the actual Gaussian probe is solenoidal')
    potential = s.Matrix([0, 0, s.Rational(1, 2)])
    curl_potential = s.Matrix([
        derivative(potential[2], 1)-derivative(potential[1], 2),
        derivative(potential[0], 2)-derivative(potential[2], 0),
        derivative(potential[1], 0)-derivative(potential[0], 1)])
    for a in curl_potential-P:
        zero(a, 'Gaussian vector potential gives the exact probe')
    E = gaussian_integral(P.dot(P), 2)
    D = gaussian_integral(sum(a*a for a in B), 2)
    G = gaussian_integral(lap.dot(lap), 2)
    zero(E-s.pi**s.Rational(3, 2)/(4*s.sqrt(2)), 'unnormalized probe energy')
    zero(D/E-5, 'normalized squared gradient norm')
    zero(G/E-35, 'normalized squared Laplacian norm')
    sym_B = (B+B.T)/2
    v = s.Matrix(X)
    for a in sym_B+P*v.T+v*P.T:
        zero(a, 'symmetric-gradient rank-two form')
    zero(P.dot(v), 'orthogonal factors in the symmetric gradient')
    mu = s.symbols('mu', real=True)
    radius2 = x*x+y*y+z*z
    zero((mu*s.eye(3)-sym_B).det()
         -mu*(mu*mu-radius2*(x*x+y*y)),
         'full symmetric-gradient eigenvalue polynomial')
    q = s.symbols('q', nonnegative=True)
    zero(s.diff(q*s.exp(-q), q)-s.exp(-q)*(1-q),
         'radial operator-norm maximum is at squared radius one')
    zero(s.limit(q*s.exp(-q), q, s.oo), 'decay at large radius')
    L, lam = s.symbols('L lambda', positive=True)
    overlap = (L*lam)**s.Rational(5, 2)*gaussian_integral(P.dot(P), L*L+lam*lam)/E
    zero(overlap-(2*L*lam/(L*L+lam*lam))**s.Rational(5, 2),
         'exact joint observation of two differently scaled shapes')
    ratio_base = 2*L**3/(1+L**6)
    zero(s.diff(ratio_base, L)-6*L*L*(1-L**6)/(1+L**6)**2,
         'overlap decreases for separated quartic scales')
    if not ratio_base.subs(L, 2) < s.Rational(1, 2):
        raise ArithmeticError('smallest displayed old-scale overlap')
    return {
        'probe_before_normalization': '(-y,x,0)*exp(-|x|^2)',
        'energy_before_normalization': str(E),
        'normalized_gradient_L2': 'sqrt(5)',
        'normalized_Laplacian_L2': 'sqrt(35)',
        'normalized_symmetric_gradient_operator_Linfinity': '1/(e*sqrt(E_probe))',
        'scaled_overlap': '(2*L*lambda/(L^2+lambda^2))^(5/2)',
        'endpoint_scope': 'kinematic endpoint pairs only, not NS histories',
    }


def full_unforced_weak_tangent():
    def mean(poly):
        return Q(str(pm.mean(poly)))

    u = datum(-1)
    nu = Q(1)/7
    probe = projection(cross(u, f.curl(u)))
    f.equal(pm.divergence(probe), {}, 'fixed periodic probe is solenoidal')
    jets, pressures = velocity_time_jets(u, nu, 2)
    direct = mean(f.dot(jets[1], probe))
    gradient_pair = sum(mean(f.mul(f.diff(u[i], j), f.diff(probe[i], j)))
                        for i in range(3) for j in range(3))
    stress = mean(f.dot(u, [f.adv(u, a) for a in probe]))
    pressure = mean(f.dot(f.grad(pressures[0]), probe))
    if pressure != 0 or direct != -nu*gradient_pair+stress:
        raise ArithmeticError('complete physical weak-momentum identity')
    norm2 = mean(f.dot(probe, probe))
    if stress != norm2 or norm2 <= 0:
        raise ArithmeticError('all nonlinear modes enter the stress pairing')
    energy_force_work = mean(f.dot(u, probe))
    if energy_force_work != 0:
        raise ArithmeticError('force fixture has zero total instantaneous kinetic work')
    forced_direct = mean(f.dot([
        f.add(jets[1][i], probe[i]) for i in range(3)], probe))
    if forced_direct-direct != norm2:
        raise ArithmeticError('zero kinetic work does not remove the force observation')
    return {
        'measure': 'normalized period-2pi torus volume',
        'viscosity': str(nu),
        'unforced_observation_rate': str(direct),
        'nonlinear_stress_pairing': str(stress),
        'pressure_pairing': str(pressure),
        'extra_rate_from_zero_work_force': str(norm2),
        'scope': 'complete initial Fourier tangent; no autonomous projection or numerical evolution',
    }


def causal_reserve():
    nu, eta, D, Cg, Cs, E, E0, H = s.symbols(
        'nu eta D Cg Cs E E0 H', positive=True)
    constant = nu*Cg*Cg/(4*eta)+Cs*E0
    minus_Jprime = eta*nu*D+constant
    rate_upper = nu*Cg*s.sqrt(D)+Cs*E
    slack = nu*(s.sqrt(eta*D)-Cg/(2*s.sqrt(eta)))**2+Cs*(E0-E)
    zero(minus_Jprime-rate_upper-slack,
         'the physical energy identity makes the reserve decrease pay variation')
    eta_opt = Cg*s.sqrt(nu*H/(2*E0))
    J0 = eta*E0/2+constant*H
    zero(J0.subs(eta, eta_opt)-(Cg*s.sqrt(nu*E0*H/2)+Cs*E0*H),
         'optimized finite original-data allowance')
    m, lam, duration, loss, action = s.symbols(
        'm lambda duration loss action', positive=True)
    viscous_upper = Cg*lam*s.sqrt(nu*duration*loss/2)
    loss_toll = m*m/(2*nu*Cg*Cg*duration*lam**3)
    zero(viscous_upper.subs(loss, loss_toll)-m/(2*s.sqrt(lam)),
         'exact dissipation toll for half the observed transition')
    action_toll = m/(2*Cs*lam**3)
    zero(Cs*lam**s.Rational(5, 2)*action_toll-m/(2*s.sqrt(lam)),
         'exact energy-time toll for the other half')
    return {
        'reserve': 'J(t)=eta*E(t)/2+(nu*Cg^2/(4eta)+Cs*E0)*(H-t)',
        'variation_payment': 'TV(q;[0,S])+J(S)<=J(0)',
        'original_allowance_optimized': 'Cg*sqrt(nu*E0*H/2)+Cs*E0*H',
        'event_alternative': 'energy loss>=m^2/(2nu*Cg^2*duration*lambda^3), or energy-time action>=m/(2Cs*lambda^3)',
        'scope': 'fixed-probe variation, not the BKM integral',
    }


def transition_scaling():
    lam, nu, E0, Cd, Cs, m, c = s.symbols(
        'lambda nu E0 Cd Cs m c', positive=True)
    duration = c*lam**-8
    gap = m*lam**(-s.Rational(1, 2))
    viscous = nu*Cd*s.sqrt(E0)*lam**2*duration
    nonlinear = Cs*E0*lam**s.Rational(5, 2)*duration
    zero(viscous/gap-c*nu*Cd*s.sqrt(E0)/m*lam**(-s.Rational(11, 2)),
         'rapid-transfer viscous ratio')
    zero(nonlinear/gap-c*Cs*E0/m*lam**-5,
         'rapid-transfer nonlinear ratio')
    if s.limit((viscous+nonlinear)/gap, lam, s.oo) != 0:
        raise ArithmeticError('one finite-energy unforced fluid cannot realize all rapid transitions')
    E_viscous = (gap/(2*nu*Cd*lam**2*duration))**2
    E_nonlinear = gap/(2*Cs*lam**s.Rational(5, 2)*duration)
    zero(E_viscous-m*m*lam**11/(4*c*c*nu*nu*Cd*Cd),
         'pure viscous necessary-energy branch')
    zero(E_nonlinear-m*lam**5/(2*c*Cs),
         'nonlinear necessary-energy branch')
    slower_duration = c*lam**-2
    slower_viscous = (gap/(2*nu*Cd*lam**2*slower_duration))**2
    slower_nonlinear = gap/(2*Cs*lam**s.Rational(5, 2)*slower_duration)
    zero(slower_viscous-m*m/(4*c*c*nu*nu*Cd*Cd*lam),
         'critical-duration viscous branch is only lambda^-1')
    zero(slower_nonlinear-m/(2*c*Cs*lam),
         'critical-duration nonlinear branch is only lambda^-1')
    n = s.symbols('n', integer=True, positive=True)
    for power in (1, 2, 3):
        zero(s.summation(2**(-power*n), (n, 1, s.oo))-1/(s.Integer(2)**power-1),
             ('geometrically decreasing tolls can have a finite sum', power))
    return {
        'rapid_duration': 'c*lambda^-8',
        'observed_increment': 'at least m*lambda^-1/2',
        'necessary_total_initial_energy': 'min(m^2*lambda^11/(4c^2*nu^2*Cd^2),m*lambda^5/(2c*Cs))',
        'late_rapid_transfer_energy_lower_bound': 'C*lambda^5',
        'critical_duration_lambda_minus_2': 'only a C*lambda^-1 energy requirement; geometric sums remain finite',
        'scope': 'necessary realizability conditions, not a construction of an unforced cascade',
    }


def main():
    print(json.dumps({
        'gaussian_probe': gaussian_probe(),
        'full_unforced_weak_tangent': full_unforced_weak_tangent(),
        'causal_reserve': causal_reserve(),
        'transition_scaling': transition_scaling(),
        'status': 'analytic full-unforced parent obstruction; arbitrary-data high-speed payment OPEN',
    }, indent=2, sort_keys=True))


if __name__ == '__main__':
    main()
