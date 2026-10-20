#!/usr/bin/env python3
"""Exact fixtures for a forced, zero-net-work pressure-history test.

The localization, short unforced reference interval, parabolic response,
smooth concatenation and infinite-time-limit argument are analytic in
README.md. The resulting concatenated flow is FORCED before its terminal
time, even though it has exactly the unforced kinetic-energy identity.
These fixtures are not an unforced counterexample or a Lean certificate.
"""

import json

import sympy as s

from green_history_payment import datum
from solenoidal_geometric_cost import (
    f, pm, Q, add, scale, cross, harmonic, projection, eqv,
)
from vorticity_direction_payment import zero


def at_receiver(field):
    phases = [(1-s.I)/s.sqrt(2), s.Integer(1),
              (3*s.sqrt(11)+s.I)/10]
    result = s.simplify(s.expand_complex(sum(
        (s.Rational(a.x)+s.I*s.Rational(a.y))
        *s.prod(phases[j]**k[j] for j in range(3))
        for k, a in field.items())))
    zero(s.im(result), 'real algebraic receiver evaluation')
    return s.simplify(s.re(result))


def positive_complete_source():
    u = datum(-1)
    f.equal(pm.divergence(u), {}, 'complete seed incompressibility')
    w = f.curl(u)
    B = f.jac(u)
    q = f.add(*(f.mul(B[i][j], B[j][i])
                for i in range(3) for j in range(3)))
    p = f.green(q)
    sx, cx, cy, sz = [harmonic(k, kind) for k, kind in
                      [((1, 0, 0), 'sin'), ((1, 0, 0), 'cos'),
                       ((0, 1, 0), 'cos'), ((0, 0, 1), 'sin')]]
    f.equal(p, f.mul(f.add(sx, f.scale(Q(2)/3, f.mul(cx, cy))), sz),
            'all canonical pressure modes retained')
    f.equal(f.scale(-1, f.lap(p)), q, 'full pressure equation')
    potential = [f.green(a) for a in w]
    eqv(f.curl(potential), u,
        'actual periodic vector potential for divergence-free localization')
    w0 = s.Matrix([at_receiver(a) for a in w])
    B0 = s.Matrix([[at_receiver(a) for a in row] for row in B])
    G0 = s.Matrix([[at_receiver(f.diff(a, j)) for j in range(3)] for a in w])
    if w0 != s.Matrix([0, -s.Rational(1, 10), 0]):
        raise ArithmeticError('nonzero receiver vorticity')
    if B0 != s.Matrix([[0, 0, -s.Rational(1, 10)], [0, 0, 0], [0, 0, 0]]):
        raise ArithmeticError('complete receiver velocity gradient')
    omega2 = w0.dot(w0)
    gradient2 = s.simplify(sum(a*a for a in G0))
    zero(gradient2-s.Rational(449, 100), 'full vorticity-gradient norm')
    stretch = s.simplify(w0.dot(B0*w0))
    zero(stretch, 'longitudinal stretching vanishes at this receiver')
    A0 = s.simplify(sum(G0[:, j].dot(G0[:, j])/s.sqrt(omega2)
        -w0.dot(G0[:, j])**2/omega2**s.Rational(3, 2) for j in range(3)))
    J0 = sum(a*a for a in B0)/s.sqrt(2)-stretch/s.sqrt(omega2)
    zero(A0-15, 'complete zero-regularization diffusion cost')
    zero(J0-1/(100*s.sqrt(2)), 'complete geometric cost')
    P = at_receiver(f.scale(-1, f.dot(u, f.grad(p))))
    zero(P-(12*s.sqrt(11)-10*s.sqrt(2)-3*s.sqrt(22))/120,
         'strictly positive full pressure production')
    intervals = {2: (s.Rational(1414, 1000), s.Rational(1415, 1000)),
                 11: (s.Rational(3316, 1000), s.Rational(3317, 1000)),
                 22: (s.Rational(4690, 1000), s.Rational(4691, 1000))}
    for n, (lo, hi) in intervals.items():
        if not 0 < lo*lo < n < hi*hi:
            raise ArithmeticError(('rational radical enclosure', n))
    lower_P = (12*intervals[11][0]-10*intervals[2][1]
               -3*intervals[22][1])/120
    if not lower_P > s.Rational(12, 125):
        raise ArithmeticError('rational positive-pressure lower bound')
    a = s.Integer(20)
    F0 = s.simplify(a**3*P/s.sqrt(2)-(a*A0+a*a*J0)/2)
    zero(F0-(-s.Rational(2450, 3)-200*s.sqrt(11)-s.sqrt(2)+400*s.sqrt(22)),
         'all complete-source terms at amplitude twenty')
    lower_F0 = (-s.Rational(2450, 3)-200*intervals[11][1]
                -intervals[2][1]+400*intervals[22][0])
    if not lower_F0 > 390:
        raise ArithmeticError('strict complete-source lower bound')
    # For EVERY delta>0, A_delta <= |grad omega|^2/|omega|.
    # At this receiver the stretch term is zero, so J_delta=J_0.
    rough_diffusion_upper = a*gradient2/s.sqrt(omega2)
    zero(rough_diffusion_upper-898, 'uniform regularized diffusion upper bound')
    rough_F_lower = a**3*s.Rational(12, 125)/s.sqrt(2)
    rough_F_lower -= rough_diffusion_upper/2+a*a*J0/2
    zero(rough_F_lower-(383*s.sqrt(2)-449),
         'source stays positive without taking delta to zero')
    if not 383*intervals[2][0]-449 > 90:
        raise ArithmeticError('uniform all-regularizers positive margin')
    radius, R = s.symbols('radius R', positive=True)
    zero(s.integrate(4*s.pi*radius**-2, (radius, R, s.oo))-4*s.pi/R,
         'integrable third-Newtonian-derivative localization tail')
    return {
        'seed': '(cos(y)+cos(z),0,cos(x)-sin(x)*cos(y))',
        'receiver': 'x=-pi/4, y=0, sin(z)=1/10, cos(z)>0',
        'amplitude': 20,
        'source_at_delta_zero': str(F0),
        'source_lower_bound_every_delta_positive': '>90, before localization',
        'scope': 'exact periodic algebra; compact localization and PDE interval analytic',
    }


def forcing_defect():
    u = datum(-1)
    force = [f.scale(-1, harmonic((0, 1, 1))), {}, harmonic((1, 0, 0))]
    f.equal(pm.divergence(force), {}, 'force fixture is solenoidal')
    if pm.mean(f.dot(u, force)) != 0:
        raise ArithmeticError('zero instantaneous total kinetic work')
    N = projection(cross(u, f.curl(u)))
    tangent = add([f.lap(a) for a in u], N, force)

    def DN(direction):
        return projection(add(cross(direction, f.curl(u)),
                              cross(u, f.curl(direction))))

    left = add(DN(tangent), scale(-1, [f.lap(a) for a in N]))
    commutator = [{}, {}, {}]
    for j in range(3):
        du = [f.diff(a, j) for a in u]
        commutator = add(commutator, scale(-2, projection(cross(du, f.curl(du)))))
    eqv(left, add(DN(N), DN(force), commutator),
        'full forced caloric renewal retains DN[force]')
    missing_norm2 = pm.mean(f.dot(DN(force), DN(force)))
    if missing_norm2 <= 0:
        raise ArithmeticError('zero kinetic work does not remove the renewal defect')
    r, nu = s.symbols('r nu', positive=True)
    omega_force, kinetic_force = s.symbols('omega_force kinetic_force', real=True)
    density_force = omega_force/r+kinetic_force/(s.sqrt(2)*nu)
    zero(density_force.subs(kinetic_force, 0)-omega_force/r,
         'even pointwise zero kinetic work leaves vorticity forcing')
    return {
        'fixture_kinetic_work': '0',
        'nonzero_DN_force_squared_L2': str(missing_norm2),
        'forced_recent_source': 'N(u)+f, not N(u)',
        'forced_density_terms': 'omega.curl(f)/r_delta+u.f/(sqrt(2)*nu)',
        'scope': 'instantaneous complete Fourier identity, not a forced trajectory integration',
    }


def energy_path_and_scaling():
    t, nu, d, E0 = s.symbols('t nu d E0', positive=True)
    E = E0*s.exp(-2*nu*d*t)
    zero(s.diff(E, t)+2*nu*d*E, 'normalized-shape energy-compatible amplitude')
    lam = s.symbols('lambda', positive=True)
    zero(lam**2*lam**-3-lam**-1, 'physical kinetic-energy scaling')
    zero(lam**4*lam**-3-lam, 'physical enstrophy scaling')
    zero(lam**6*lam**-3-lam**3, 'squared vorticity-gradient scaling')
    zero(lam**2*lam**-2-1, 'BKM cost per reference burst is invariant')
    zero(lam*lam*lam**-2-1, 'speed-weighted dissipation per burst is invariant')
    zero(lam**2*lam**-2-1, 'causal scalar maximum cost per burst is invariant')
    omega2, grad2, parallel2, delta = s.symbols(
        'omega2 grad2 parallel2 delta', positive=True)
    radius = s.sqrt(lam**4*omega2+delta)
    scaled_A = lam**6*grad2/radius-lam**10*parallel2/radius**3
    effective_delta = delta/lam**4
    reference_A = grad2/s.sqrt(omega2+effective_delta)
    reference_A -= parallel2/(omega2+effective_delta)**s.Rational(3, 2)
    zero(scaled_A-lam**4*reference_A, 'regularizer rescales by lambda^-4')
    L = s.symbols('L', positive=True)
    Lnew = L**4
    inherited = L**4*s.log(Lnew)/Lnew**2
    transfer = Lnew**6*Lnew**-8/Lnew**2
    zero(inherited-4*s.log(L)/L**4, 'old scalar retained then diluted')
    zero(transfer-L**-16, 'rapid transition memory is negligible at the new scale')
    if s.limit(inherited, L, s.oo) != 0 or s.limit(transfer, L, s.oo) != 0:
        raise ArithmeticError('memory estimates must vanish at the actual next scale')
    ratio = (L**4*s.log(L))/(Lnew**4*s.log(Lnew))
    zero(ratio-1/(4*L**12), 'inherited-stock sum is dominated by its last stage')
    if s.limit(s.log(Lnew)/L**2, L, s.oo) != 0:
        raise ArithmeticError('waiting times must shrink')
    return {
        'energy_law': 'E_prime=-2nu*D with ||V||2=1 and a_prime=-nu*||grad V||2^2*a',
        'burst_scaling': {'energy': 'lambda^-1', 'duration': 'lambda^-2',
                          'BKM_cost': 'constant', 'pressure_response_cost': 'constant'},
        'new_scale': 'lambda_new=lambda_old^4',
        'inherited_scalar_after_rescaling': 'O_delta(log(lambda_old)/lambda_old^4)',
        'rapid_transfer_after_rescaling': 'O_delta(lambda_old^-16)',
        'scope': 'scaling identities; smooth shape paths and response lower bounds analytic',
    }


def whole_fluid_smallness_check():
    Enew, dold, lam = s.symbols('Enew dold lambda', positive=True)
    Lnew = lam**4
    # Just before transfer the entire field still has the OLD spatial shape.
    old_D = Enew*dold
    zero(Enew*old_D-Enew**2*dold, 'the criterion concerns the complete field')
    ratio = lam**2/Lnew**2
    zero(ratio-lam**-6, 'pre-transfer E*D scaling')
    if s.limit(ratio, lam, s.oo) != 0:
        raise ArithmeticError('complete-field small-data obstruction')
    nu, C3, C6, ED, G = s.symbols('nu C3 C6 ED G', positive=True)
    production_upper = C3*C6*ED**s.Rational(1, 4)*G
    zero(production_upper.subs(ED, (nu/(2*C3*C6))**4)-nu*G/2,
         'standard unforced enstrophy absorption threshold')
    return {
        'pre_transfer_E_times_D': 'O((lambda_old/lambda_new)^2)->0',
        'unforced_obstruction': 'small E*D forces subsequent D to be nonincreasing',
        'scope': 'excludes this reset after this complete-field small state; not arbitrary parent renewal',
    }


def main():
    print(json.dumps({
        'positive_complete_source': positive_complete_source(),
        'forcing_defect': forcing_defect(),
        'energy_path_and_scaling': energy_path_and_scaling(),
        'whole_fluid_smallness_check': whole_fluid_smallness_check(),
        'status': 'analytic forced adversarial construction with exact finite fixtures; unforced payment OPEN',
    }, indent=2, sort_keys=True))


if __name__ == '__main__':
    main()
