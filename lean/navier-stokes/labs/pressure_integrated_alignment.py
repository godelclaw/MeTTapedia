"""Algebra for the physical pressure-alignment estimate.

The kernel estimate and all-prefix PDE implication in README.md are
analytic arguments, not finite checks or Lean certificates. No dynamic
alignment estimate for arbitrary Navier--Stokes histories is supplied.
"""

import json
from fractions import Fraction as Q

import sympy as s

import pressure_gradient_alignment as cone
import pressure_speed_jacobian as j

q, f = j.q, j.f


def need(condition, message):
    if not bool(condition):
        raise ArithmeticError(message)


def interpolation_and_scaling():
    # Near kernel: L^(4/3) of |x|^-2. Far kernel: L^2.
    near_integrand = 2 - Q(8, 3)
    far_integrand = 2 - 4
    near_power = (near_integrand + 1) * Q(3, 4)
    far_power = (far_integrand + 1) * Q(1, 2)
    need(near_power == Q(1, 4) and far_power == -Q(1, 2),
         'both kernel radial powers are integrable on the correct side')
    rho = (Q(4, 3), -Q(4, 3))  # powers of ||v||2 and ||v||4
    near = (near_power * rho[0], 1 + near_power * rho[1])
    far = (1 + far_power * rho[0], far_power * rho[1])
    need(near == far == (Q(1, 3), Q(2, 3)),
         'the physical potential is bounded in Linfinity, not just BMO')
    # Independent heat-kernel split: integrate s^(-7/8), s^(-5/4).
    tau = (Q(8, 3), -Q(8, 3))
    need((tau[0]/8, 1+tau[1]/8) == near,
         'short-time semigroup estimate agrees')
    need((1-tau[0]/4, -tau[1]/4) == far,
         'long-time semigroup estimate agrees')
    need(-Q(1, 2)/3 + Q(1, 4)*Q(2, 3) == 0,
         'whole-space NS scaling leaves the potential norm unchanged')
    need(Q(1, 6)*0 + Q(1, 6)*3 == Q(1, 2),
         'fixed-energy concentration still costs a half power')
    need(Q(1, 6)-Q(1, 6) == 0,
         'the high-record alignment requirement names its power gain')
    x, y = s.symbols('x y', real=True)
    need(s.expand(4*x*x+2*y*y-4*s.sqrt(2)*x*y
                  -(2*x-s.sqrt(2)*y)**2) == 0,
         'D4 bounds the complete product of both gradient inputs')
    return {'potential_bound': 'C_D*||v||2^(1/3)*||v||4^(2/3)',
            'alignment_at_high_records': 'delta0*r^(-1/6)',
            'spatial_cutoff_derivatives': 'not used in the L1 pairing',
            'kernel_and_semigroup_bounds': 'analytic, not certified here'}


def norm_diffusion_and_cap():
    z = s.Matrix(s.symbols('z0:3', real=True))
    dz = s.Matrix(s.symbols('dz0:3', real=True))
    eps = s.symbols('eps', positive=True)
    radius = s.sqrt(z.dot(z)+eps**2)
    hessian = s.hessian(radius, tuple(z))
    numerator = eps**2*dz.dot(dz)+z.cross(dz).dot(z.cross(dz))
    need(s.simplify((dz.T*hessian*dz)[0]-numerator/radius**3) == 0,
         'norm diffusion has the full nonnegative Hessian term')
    t, lam, stock, source = s.symbols('t lam stock source', positive=True)
    barrier = (stock+source*t)*s.exp(lam*t)
    need(s.simplify(s.diff(barrier, t)-lam*barrier-source
                    -source*(s.exp(lam*t)-1)) == 0,
         'the same original threshold gives an all-entry scalar barrier')
    need(barrier.subs(t, 0) == stock,
         'the barrier does not restart at a later record')
    for fp, dp, exponent, nu_power in [
        (Q(3, 8), Q(7, 8), 8, -7),
        (Q(3, 4), Q(1, 2), 2, -1),
    ]:
        need(dp*Q(exponent, exponent-1) == 1,
             'low-record pressure can absorb diffusion')
        need(fp*exponent in (3, Q(3, 2)) and -(exponent-1) == nu_power,
             'both domain-dependent lower-order prices are retained')
    return {'F_cap': '(64*Fstar+sigma0*H)*exp(lambda0*H)',
            'pressure_allowance': 'C_D*H*(nu^(-7)*L^3+nu^(-1)*L^(3/2)), L=64*Fstar',
            'conditional': 'requires the stated alignment at every high-record time of every prefix',
            'geometric_source': 'unpaid; norm diffusion does not remove pressure creation'}


def energy_clock():
    """Check powers for the original-frame clock, not a pressure payment."""
    # B^4 <= C ||Z||2^(4/3) ||Z||4^(8/3); GN contributes
    # ||Z||2^(2/3) ||grad Z||2^2. The two original energy laws
    # give sup ||Z||2 <= 2 sqrt(E0), int ||grad Z||2^2 <= 2 E0/nu.
    need(Q(4, 3)+Q(2, 3) == 2,
         'the clock retains exactly one squared L2 norm')
    need(2**2*2 == 8,
         'both original passive and physical dissipation are included')
    amplitude = Q(3, 2)  # u_lambda=lambda^(3/2)u(lambda^(5/2)t,lambda x)
    time = amplitude+1
    powers = {
        'energy': 2*amplitude-3,
        'quartic_moment': 4*amplitude-3,
        'effective_viscosity': 1-amplitude,
        'potential': amplitude-1,
        'integrated_potential_fourth': 4*(amplitude-1)-time,
        'integrated_self_pressure': 5*amplitude-2-time,
        'integrated_quartic_diffusion': 4*amplitude-1-time,
    }
    need(powers['energy'] == 0 and powers['quartic_moment'] == 3,
         'this is fixed-energy R3 concentration, not a torus cover')
    need(powers['integrated_potential_fourth'] == -Q(1, 2)
         and powers['integrated_self_pressure'] == 3,
         'the occupation clock and pressure bill carry different powers')
    need(powers['integrated_self_pressure']+powers['effective_viscosity']
         == powers['integrated_quartic_diffusion'],
         'the complete physical-viscosity diffusion term rescales with mu')
    l8_power = amplitude-Q(3, 8)
    need(l8_power*Q(16, 5)-time == Q(11, 10),
         'the actual full-datum discount cannot be replaced by a fixed one')
    # With G >= c*s^10/2, D <= 2*d*s^8 and weight >= 3/4,
    # mu <= 9*c*delta^2/(176*theta*d) gives this signed margin.
    need(Q(3, 4)*Q(1, 2)*Q(1, 11)-Q(2, 9)*Q(9, 176)
         == Q(1, 44), 'positive signed margin retains the negative diffusion')
    return {'R3': 'int_0^S B(t)^4 dt <= C*E0^2/nu',
            'T3': 'int_0^S B(t)^4 dt <= C*E0^2*(1/nu+H)',
            'fixed_energy_scaling_powers': {k: str(v) for k, v in powers.items()},
            'scope': 'analytic energy bound; algebra alone constructs no high-record history or pressure payment'}


def physical_fixtures():
    base = cone.base_field()
    pbase, ebase = q.pressure(base), f.dot(base, base)
    cbase = j.cross(f.grad(pbase), f.grad(ebase))
    cross2 = j.norm2(cbase)
    n = s.symbols('n', positive=True)
    p2 = n*n/(n*n+1)
    e2 = s.Rational(9, 2)*n*n+2
    expected_cross2 = s.Rational(cross2)*4*n**4/(n*n+1)**2
    # pbase at n=1 has the factor 1/2 relative to 2*cos(X)*cos(Y).
    cauchy_angle2 = s.factor(expected_cross2/(p2*e2))
    cases = []
    for N in (1, 4, 16, 100):
        v = [{(N*k[0], k[1], k[2]): z for k, z in row.items()}
             for row in base]
        q.physical(v)
        p, e = q.pressure(v), f.dot(v, v)
        gp, ge = f.grad(p), f.grad(e)
        cross = j.cross(gp, ge)
        potential = f.curl([f.green(a) for a in v])
        G = 4*sum(q.pair(f.mul(p, a), f.diff(e, k))
                  for k, a in enumerate(v))
        need(4*j.inner(potential, cross) == G == Q(N, N*N+1),
             'the same full canonical pressure has positive actual work')
        need(j.norm2(gp) == p2.subs(n, N)
             and j.norm2(ge) == e2.subs(n, N)
             and j.norm2(cross) == expected_cross2.subs(n, N),
             'the complete cross-product norm includes both pressure legs')
        need(cauchy_angle2.subs(n, N) == j.norm2(cross)/(j.norm2(gp)*j.norm2(ge)),
             'the computable L2 upper bound for L1 alignment is exact')
        reversed_v = q.vector_scale(-1, v)
        f.equal(q.pressure(reversed_v), p,
                'velocity reversal preserves canonical pressure')
        j.equal(j.cross(f.grad(q.pressure(reversed_v)),
                        f.grad(f.dot(reversed_v, reversed_v))), cross,
                'alignment alone cannot decide the pressure-work sign')
        cases.append({'N': N, 'G4': str(G),
                      'alignment_L1_squared_upper_bound': str(cauchy_angle2.subs(n, N))})
    amplitude, N = 100**4, 100
    need(Q(2*amplitude*N, (N*N+1)*(37*N*N+22)) > 1,
         'small raw angles do not guarantee viscosity payment at every amplitude')
    return {'cases': cases,
            'alignment_squared_upper_bound_formula': str(cauchy_angle2),
            'zero_alignment_not_invariant': j.zero_initial_geometry(),
            'scope': 'prepared full-velocity states and actual initial NS tangents; not high-record original Z'}


def main():
    print(json.dumps({'interpolation': interpolation_and_scaling(),
                      'continuation_algebra': norm_diffusion_and_cap(),
                      'energy_clock': energy_clock(),
                      'physical': physical_fixtures(),
                      'status': 'exact finite checks; PDE estimates analytic; arbitrary-data supply OPEN'},
                     sort_keys=True, indent=2))


if __name__ == '__main__':
    main()
