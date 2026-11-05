"""Exact independent fourth-moment/enstrophy signs for unforced NS data.

All Fourier convolution outputs and the canonical pressure are retained.
Transfer of strict initial signs to actual short PDE intervals is analytic;
no closed Fourier evolution, continuation bound or blowup is asserted.
"""
from fractions import Fraction
from math import comb
from pathlib import Path
import hashlib
import json

import passive_projection_return as p

f, Q = p.f, p.Q


def need(condition, label):
    if not bool(condition):
        raise ArithmeticError(label)


def cover(v, n):
    return [{tuple(n*j for j in k): a for k, a in c.items()} for c in v]


def spectrum(v):
    modes = set().union(*v)
    return {k: sum((a*Q(a.x, -a.y) for a in
                    (c.get(k, f.ZERO) for c in v)), f.ZERO) for k in modes}


def wiener(v, derivative=False):
    # These odd real fields have purely imaginary Fourier coefficients.
    value = f.ZERO
    for c in v:
        for k, a in c.items():
            need(not a.x, 'the explicit seed is purely imaginary in Fourier space')
            value += Q(abs(a.y))*(sum(abs(j) for j in k) if derivative else 1)
    return value


def measurements(v):
    p.physical(v)
    need(all(f.ORIGIN not in c for c in v), 'the complete datum has zero mean')
    speed = f.dot(v, v)
    receiver = [f.mul(speed, c) for c in v]
    pressure = f.tensor_pressure(f.tensor(v, v))
    nonlinear = p.source(v)
    need(p.inner(receiver, p.adv(v, v)) == f.ZERO,
         'full self-convection has zero quartic work')
    G = -4*p.inner(receiver, f.grad(pressure))
    need(G == 4*p.inner(receiver, nonlinear),
         'canonical pressure and full projected source give the same quartic rate')
    omega = f.curl(v)
    T = p.inner(omega, p.adv(omega, v))
    need(T == p.inner(omega, f.curl(nonlinear)),
         'stretching equals the complete projected enstrophy production')
    lap = p.lap(v)
    D4 = p.quartic_diffusion(v)
    need(D4 == -4*p.inner(receiver, lap),
         'positive quartic diffusion agrees with its Laplacian pairing')
    E, F = p.inner(v, v), p.meanprod(speed, speed)
    Z, D2 = p.inner(omega, omega), p.inner(lap, lap)
    need(Z == -p.inner(v, lap), 'curl and gradient enstrophy agree')
    need(p.inner(v, nonlinear) == f.ZERO, 'nonlinear kinetic work cancels')
    for nu in (Q(1), Q(2)/7):
        A = 2048*nu
        rhs = p.vsum(p.scale(A*A, nonlinear), p.scale(nu*A, lap))
        need(4*A**3*p.inner(receiver, rhs) == nu*A**4*(2048*G-D4),
             'the complete physical fourth-moment derivative has the stated factor')
        need(2*A*p.inner(omega, f.curl(rhs)) == 2*nu*A*A*(2048*T-D2),
             'the complete physical enstrophy derivative has the stated factor')
        need(2*A*p.inner(v, rhs) == -2*nu*A*A*Z,
             'physical kinetic energy strictly decreases at positive viscosity')
    return dict(E=E, F=F, Z=Z, G=G, T=T, D4=D4, D2=D2)


def main():
    U = p.vsum(p.sine((0, 1, 0), (1, 0, 0)),
               p.sine((0, 0, 1), (0, 1, 0)),
               p.sine((1, 0, 0), (0, 0, 1)))
    N = p.source(U)
    low = p.vsum(U, p.scale(-Q(1)/2, N))
    high = p.vsum(U, p.scale(Q(1)/4, N))
    ml, mh = measurements(low), measurements(high)
    need((ml['G'], ml['T']) == (Q(1)/8, -Q(3)/8),
         'the low seed has favorable quartic work and negative stretching')
    need((mh['G'], mh['T']) == (-Q(1)/64, Q(3)/16),
         'the high seed has negative quartic work and positive stretching')
    need((wiener(low), wiener(high)) == (Q(9)/2, Q(15)/4),
         'the two undifferentiated Wiener constants are explicit')
    need((wiener(low, True), wiener(high, True)) == (Q(6), Q(9)/2),
         'the two differentiated Wiener constants are explicit')
    need(all(sum(abs(j) for j in k) <= 2 for k in set().union(*low, *high)),
         'each seed input has frequency l1 norm at most two')

    rows = []
    for n in (5, 7):
        high_n = cover(high, n)
        reference, reference_spectrum = None, None
        for sigma, tau in ((1, 1), (1, -1), (-1, 1), (-1, -1)):
            v = p.vsum(p.scale(Q(sigma), low), p.scale(Q(2*tau)/n, high_n))
            m = measurements(v)
            scalar = tuple(m[key] for key in ('E', 'F', 'Z', 'D4', 'D2'))
            if reference is None:
                reference, reference_spectrum = scalar, spectrum(v)
            need(scalar == reference and spectrum(v) == reference_spectrum,
                 'all phases have identical scalar norms, dissipations and full kinetic spectrum')
            need(m['E'] == (Q(27)+Q(99)/(n*n))/16 and m['Z'] == Q(33)/4,
                 'the orthogonal scales have the exact energy and enstrophy')
            need(m['D2'] == (Q(9)+27*n*n)/4,
                 'the complete enstrophy diffusion retains the high scale')
            need(m['T'] == -Q(3*sigma)/8+Q(3*tau)/2,
                 'nonresonant mixed cubic terms vanish exactly')
            r4, r2 = 2048*m['G']-m['D4'], 2048*m['T']-m['D2']
            need(sigma*r4.x > 0 and tau*r2.x > 0,
                 'the two phase choices independently set both physical growth signs')
            if n == 5:
                g = Q(2917903)/23715000 if sigma == tau else Q(21030929)/166005000
                need(m['G'] == sigma*g, 'the first four exact pressure coefficients agree')
                need(scalar == (Q(387)/200, Q(1560747)/320000, Q(33)/4,
                                Q(156111)/1600, Q(171)),
                     'the common initial observations have their stated exact values')
            rows.append(dict(n=n, sigma=sigma, tau=tau,
                             **{key: str(val.x) for key, val in m.items()},
                             fourth_rate_factor=str(r4.x),
                             enstrophy_rate_factor=str(r2.x)))

    # These constants check arithmetic in the separate frequency/Wiener proof;
    # finitely many fixtures alone do not prove the unbounded-family statement.
    L, H = Fraction(9, 2), Fraction(15, 4)
    C = 16*sum(comb(5, r)*L**(5-r)*(2*H)**r for r in range(2, 6))
    K4 = 12*12**2*15**2
    need(C == 3705750 and K4 == 388800, 'the analytic uniform bounds have explicit constants')
    n0 = int(16*C)+1
    need(C/n0 < Fraction(1, 16), 'the uniform pressure sign has a strict margin')
    result = {
        'field': 'W=sigma V_-1/2+(2 tau/n)V_1/4(n x), V_c=U+c N(U)',
        'physical_data': 'u0=A W, A=2048nu for n=5,7, at any nu>0',
        'rate_normalization': ['Fprime=nu A^4 fourth_rate_factor',
                               'Zprime=2nu A^2 enstrophy_rate_factor',
                               'Eprime=-2nu A^2 Z'],
        'rows': rows,
        'analytic_unbounded_family': {
            'C': int(C), 'K4': K4, 'n0': n0,
            'bound': '|G(W)-sigma/8|<=C/n; D4(W)<=K4',
            'amplitude': 'A=nu(16 K4+(8/9)D2(W)+1)',
            'status': 'frequency-separation argument in README; not proved by finite fixtures'},
        'scope': 'exact Fourier identities; actual short-time PDE transfer is analytic, not Lean-certified',
        'not_established': ['large generated F/Fstar', 'repeated renewal',
                            'failure of any full-original-data allowance', 'singularity'],
        'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        'dependency_sha256': {Path(q).name: hashlib.sha256(Path(q).read_bytes()).hexdigest()
                              for q in (p.__file__, f.__file__)},
    }
    print(json.dumps(result, indent=2, sort_keys=True))


if __name__ == '__main__':
    main()
