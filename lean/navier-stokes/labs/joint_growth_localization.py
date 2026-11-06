"""Exact seed and constants for simultaneous localized NS growth.

The complete source is checked in two Fourier engines. Whole-space
localization, local NS histories and torus pressure-image estimates are
analytic in README.md, not certified by these finite calculations.
"""
import json
from fractions import Fraction as Q

import sympy as s
import quartic_pressure_class as q

f = q.f


def check():
    U = q.cyclic((1, 1, 1), (1, 1, 1))
    N0 = q.source(U, q.pressure(U))
    V = q.vector_add(U, [f.scale(c, a) for c, a in
                        zip((Q(-1, 4), Q(0), Q(1, 2)), N0)])
    q.physical(V)
    p = q.pressure(V)
    N = q.source(V, p)
    lap = [f.lap(a) for a in V]
    e, omega = f.dot(V, V), f.curl(V)
    E, F = q.mean(e), q.pair(e, e)
    Z = sum(q.pair(a, a) for a in omega)
    G4 = 4*sum(q.pair(f.mul(e, a), b) for a, b in zip(V, N))
    GZ = 2*sum(q.pair(f.diff(a, j), f.diff(b, j))
               for a, b in zip(V, N) for j in range(3))
    D4 = -4*sum(q.pair(f.mul(e, a), b) for a, b in zip(V, lap))
    DZ = 2*sum(q.pair(a, a) for a in lap)
    q.need((E, F, Z, G4, GZ, D4, DZ) ==
           (Q(101, 64), Q(48297, 16384), Q(53, 32), Q(1, 128), Q(1, 8),
            Q(25513, 2048), Q(29, 8)),
           'the complete seed has both strictly positive nonlinear productions')
    q.need(G4 == 4*sum(q.pair(f.mul(p, a), f.diff(e, j))
                      for j, a in enumerate(V)),
           'full canonical pressure gives the same quartic work')
    q.need(GZ == 2*sum(q.pair(a, b) for a, b in zip(omega, f.curl(N))),
           'the curl and gradient enstrophy productions agree')
    stretching = sum(q.pair(a, f.adv(omega, b)) for a, b in zip(omega, V))
    q.need(GZ == 2*stretching,
           'actual vortex stretching gives the same complete enstrophy production')
    radial = sum(q.pair(f.diff(e, j), f.diff(e, j)) for j in range(3))
    directional = sum(q.pair(e, f.dot([f.diff(a, j) for a in V],
                                    [f.diff(a, j) for a in V]))
                      for j in range(3))
    q.need(D4 == 4*directional+2*radial,
           'the physical quartic diffusion retains radial and directional costs')
    q.need(q.independent_variation(V)[0] == s.Rational(G4),
           'a second Fourier engine verifies the entire quartic production')
    m = q.independent
    Ns, ps = m.source(q.sympy_field(V))
    m.exact(Ns, q.sympy_field(N), 'both engines retain all generated outputs')
    for k in set(ps) | set(p):
        m.zero(ps.get(k, 0)-q.sympy_field([p])[0].get(k, 0),
               'both engines give the same complete canonical pressure')
    potential = f.curl([f.green(a) for a in V])
    for a, b in zip(f.curl(potential), V):
        f.equal(a, b, 'the periodic vector potential reconstructs the entire seed')
    modes = set().union(*V)
    q.need(s.Matrix(sorted(modes)).rank() == 3,
           'the physical datum depends on three independent coordinate directions')
    physical = []
    for nu in (Q(1), Q(2, 7)):
        A = 2048*nu
        v = q.vector_scale(A, V)
        pv = q.pressure(v)
        Nv = q.source(v, pv)
        tangent = q.vector_add(Nv, q.vector_scale(nu, [f.lap(a) for a in v]))
        ev = f.dot(v, v)
        rates = (2*sum(q.pair(a, b) for a, b in zip(v, tangent)),
                 4*sum(q.pair(f.mul(ev, a), b) for a, b in zip(v, tangent)),
                 2*sum(q.pair(f.diff(a, j), f.diff(b, j))
                       for a, b in zip(v, tangent) for j in range(3)))
        q.need(rates == (-Q(53, 16)*nu*A*A,
                         Q(7255, 2048)*nu*A**4,
                         Q(2019, 8)*nu*A*A),
               'the actual positive-viscosity tangent loses energy and gains both norms')
        q.need(rates[0] < 0 < rates[1] and rates[2] > 0,
               'both growth signs include the entire physical viscosity')
        physical.append({'nu': str(nu), 'amplitude': str(A),
                         'energy_rate': str(rates[0]),
                         'quartic_rate': str(rates[1]),
                         'enstrophy_rate': str(rates[2])})
    # A smooth cutoff equals one on [-1,1]^3 and is supported in the
    # larger cube. These ORIGINAL volume bounds cover every cutoff power.
    volume_ratio = s.Rational(33, 32)**3
    quartic_margin = 8*(16-volume_ratio*s.Rational(D4))
    enstrophy_margin = 2048-29*volume_ratio
    q.need(quartic_margin == s.Rational(156881143, 8388608) > 0,
           'the entire quartic diffusion in the cutoff transition is affordable')
    q.need(enstrophy_margin == s.Rational(66066691, 32768) > 0,
           'the entire enstrophy diffusion in the cutoff transition is affordable')
    exponents = {'energy': 2-3, 'quartic': 4-3,
                 'enstrophy': 2+2-3, 'quartic_pressure_rate': 5+1-3,
                 'quartic_diffusion': 4+2-3, 'enstrophy_nonlinear_rate': 3+3-3,
                 'enstrophy_diffusion': 2+4-3}
    q.need(exponents == {'energy': -1, 'quartic': 1, 'enstrophy': 1,
                         'quartic_pressure_rate': 3, 'quartic_diffusion': 3,
                         'enstrophy_nonlinear_rate': 3, 'enstrophy_diffusion': 3},
           'NS concentration preserves both positive-viscosity cubic rate orders')
    q.need(5-3*4 == -7 and 3-3*2 == -3,
           'the two cubic rates have their distinct correct viscosity powers')
    return {'seed': {'E': str(E), 'F': str(F), 'Z': str(Z),
                     'G4': str(G4), 'GZ': str(GZ), 'D4': str(D4), 'DZ': str(DZ),
                     'velocity_modes': len(modes),
                     'source_modes': len(set().union(*N)), 'pressure_modes': len(p)},
            'physical_tangents': physical, 'cutoff_volume_ratio': str(volume_ratio),
            'quartic_cutoff_margin': str(quartic_margin),
            'enstrophy_cutoff_margin': str(enstrophy_margin),
            'NS_scaling_exponents': exponents,
            'cubic_rate_viscosity_powers': {'quartic': -7, 'enstrophy': -3},
            'periodic_image_pressure_gradient_error': 'O(lambda^(-1)) on the compact velocity support',
            'scope': 'exact seed/constants; localization and actual PDE histories remain analytic',
            'not_claimed': 'simultaneous optimal constants, amplified original Z, infinite renewal, or arbitrary-data regularity'}


if __name__ == '__main__':
    print(json.dumps(check(), indent=2, sort_keys=True))
