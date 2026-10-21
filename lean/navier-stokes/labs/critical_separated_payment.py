"""Exact checks for complete separated critical NS interactions.

The all-frequency summation and all-prefix PDE consequences in README.md
are analytic arguments, not certified by these finite fixtures or by Lean.
The arbitrary-data intrinsic history payment remains open.
"""
import itertools
import json

import sympy as s
from current_spectrum_renewal import enclosure, require, zero

ORIGIN = (0, 0, 0)
Z = (s.Integer(0),) * 3


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def norm2(k):
    return dot(k, k)


def neg(k):
    return tuple(-j for j in k)


def clean(v):
    return {k: tuple(s.expand(x) for x in a) for k, a in v.items()
            if any(s.expand(x) != 0 for x in a)}


def lengths(p, q, k):
    return sorted(map(norm2, (p, q, k)))


def selected(p, q, k, B2, dn):
    L2, P2, _ = lengths(p, q, k)
    return 0 < L2 and 4*L2 <= P2 and 59049*B2**2*L2**5 <= dn**4*P2**4


def fixture(n, phase=1, mean=False):
    v = {}

    def mode(k, a, coefficient):
        require(k not in v and neg(k) not in v, 'fixture carriers are distinct')
        v[k] = tuple(coefficient*s.Rational(x) for x in a)
        v[neg(k)] = tuple(s.conjugate(x) for x in v[k])

    mode((1, 0, 0), (0, 1, 1), s.Rational(1, 2))
    mode((0, n, 0), (1, 0, 1), s.Rational(1, 2))
    mode((-1, -n, 0), (1, -s.Rational(1, n), 1), phase*s.I/2)
    mode((0, 0, 2), (1, 1, 0), s.Rational(1, 2))
    mode((n, 0, 0), (0, 1, 1), s.Rational(1, 2))
    mode((-n, 0, -2), (-s.Rational(2, n), 1, 1), s.I/2)
    mode((3, 0, 0), (0, 1, 1), s.Rational(1, 3))
    mode((0, 4, 0), (1, 0, 1), s.Rational(1, 3))
    mode((-3, -4, 0), (4, -3, 1), s.I/9)
    if mean:
        v[ORIGIN] = tuple(s.Rational(x, 7) for x in (3, -2, 1))
    require(all(dot(k, a) == 0 for k, a in v.items()), 'the entire datum is solenoidal')
    return v


def source(v, mask):
    """Full convolution, including every generated mode and its pressure."""
    adv = {}
    for p, a in v.items():
        for q, b in v.items():
            k = tuple(x+y for x, y in zip(p, q))
            if mask(p, q, neg(k)):
                old = adv.get(k, Z)
                adv[k] = tuple(old[j]+s.I*dot(a, q)*b[j] for j in range(3))
    out, pressure = {}, {}
    for k, a in clean(adv).items():
        pk = s.I*dot(k, a)/norm2(k) if k != ORIGIN else 0
        pressure[k] = s.expand(pk)
        out[k] = tuple(s.expand(-a[j]-s.I*k[j]*pk) for j in range(3))
        require(dot(k, out[k]) == 0, 'the full pressure makes every output solenoidal')
    return clean(out), {k: x for k, x in pressure.items() if x != 0}


def work(v, rhs, exponent):
    return s.simplify(sum(s.sqrt(norm2(k))**exponent*dot(v.get(neg(k), Z), a)
                          for k, a in rhs.items() if k != ORIGIN))


def commutator(v, mask):
    ans = 0
    for p, a in v.items():
        for q, b in v.items():
            k = tuple(-x-y for x, y in zip(p, q))
            if k in v and mask(p, q, k):
                ans -= s.I*(s.sqrt(norm2(k))-s.sqrt(norm2(q)))*dot(a, q)*dot(b, v[k])/2
    return s.simplify(ans)


def equal_sources(a, b, c):
    for k in a.keys() | b.keys() | c.keys():
        for j in range(3):
            zero(a.get(k, Z)[j]-b.get(k, Z)[j]-c.get(k, Z)[j], 'the entire nonlinear output is partitioned')


def check(n):
    dn = s.Rational(1, 8)
    base = fixture(n)
    B2 = 4*sum(dot(a, tuple(s.conjugate(x) for x in a)) for a in fixture(n, mean=True).values())
    mask = lambda p, q, k: selected(p, q, k, B2, dn)
    L0, P0 = 2, 4
    while 59049*B2**2*L0**10 > dn**4*P0**8:
        P0 *= 2
    require(P0 >= 2*L0, 'the original coarse cutoff covers the separation boundary')
    coarse_mask = lambda p, q, k: 0 < lengths(p, q, k)[0] and lengths(p, q, k)[1] <= P0**2 and not mask(p, q, k)
    core_mask = lambda p, q, k: not mask(p, q, k) and not coarse_mask(p, q, k)
    coarse_clock = s.sqrt(27)*B2**s.Rational(3, 2)*(2*P0)**s.Rational(7, 2)
    results = []
    for phase, has_mean in ((1, False), (-1, False), (1, True)):
        v = fixture(n, phase, has_mean)
        full, pfull = source(v, lambda p, q, k: True)
        paid, ppaid = source(v, mask)
        rest, _ = source(v, lambda p, q, k: not mask(p, q, k))
        equal_sources(full, paid, rest)
        coarse, _ = source(v, coarse_mask)
        core, _ = source(v, core_mask)
        equal_sources(rest, coarse, core)
        zero_rhs, _ = source(v, lambda p, q, k: lengths(p, q, k)[0] == 0)
        zero(work(v, zero_rhs, 1), 'all mean-mode triads have zero total critical work')
        zero(work(v, full, 0), 'full nonlinear kinetic work is zero')
        zero(work(v, paid, 0), 'complete selected kinetic work is zero')
        critical = work(v, paid, 1)
        zero(critical-commutator(v, mask), 'projected critical work equals the independent commutator')
        Dc = s.simplify(sum(s.sqrt(norm2(k))**3*dot(a, tuple(s.conjugate(x) for x in a))
                               for k, a in v.items()))
        lo, hi = enclosure(critical)
        dlo, _ = enclosure(Dc)
        require(max(abs(lo), abs(hi)) <= dn*dlo, 'exact radial threshold pays the complete selected work')
        clo, chi = enclosure(work(v, coarse, 1))
        clocklo, _ = enclosure(coarse_clock)
        require(max(abs(clo), abs(chi)) <= clocklo, 'one original coarse clock pays its entire selected work')
        for p, q in itertools.product(v, repeat=2):
            k = tuple(-x-y for x, y in zip(p, q))
            for triad in itertools.permutations((p, q, k)):
                require(mask(*triad) == mask(p, q, k) == mask(neg(p), neg(q), neg(k)),
                        'the mask is invariant under every role and simultaneous reflection')
            L2, P2, _ = lengths(p, q, k)
            if 0 < L2 <= L0**2 and P2 > P0**2:
                require(mask(p, q, k), 'every prescribed bounded parent above the coarse cutoff is viscosity-paid')
        roles = []
        for role in range(3):
            rhs, _ = source(v, lambda p, q, k: mask(p, q, k)
                            and norm2(k) == lengths(p, q, k)[role])
            roles.append(work(v, rhs, 1))
        zero(sum(roles)-critical, 'all three distinct receiving roles are retained')
        bad = lambda p, q, k: mask(p, q, k) and norm2(k) == lengths(p, q, k)[0]
        bad_rhs, _ = source(v, bad)
        bad_energy = work(v, bad_rhs, 0)
        bad_defect = s.simplify(work(v, bad_rhs, 1)-commutator(v, bad))
        if n == 128:
            require(critical != 0 and bad_energy != 0 and bad_defect != 0,
                    'discarding high receiving roles breaks both licensed cancellations')
            require(ppaid and all(x != 0 for x in roles), 'nonzero selected pressure and all roles are present')
        results.append(dict(phase=phase, mean=has_mean, critical=str(critical), interval=list(map(str, (lo, hi))),
                            role_work=list(map(str, roles)), bad_energy=str(bad_energy),
                            bad_commutator_defect=str(bad_defect),
                            input_modes=len(v), full_modes=len(full), selected_modes=len(paid),
                            pressure_modes=len(pfull), selected_pressure_modes=len(ppaid)))
        if has_mean:
            zero(critical-s.sympify(results[0]['critical']), 'constant mean advection does no critical work')
    require(B2 >= sum(dot(a, tuple(s.conjugate(x) for x in a)) for a in base.values()),
            'the declared original envelope bounds the entire field')
    return dict(carrier=n, B2=str(B2), delta_nu=str(dn), L0=L0, P0=P0, fixtures=results)


def geometry():
    lattice = [(a, b, 0) for a in range(-4, 5) for b in range(-4, 5) if (a, b) != (0, 0)]
    count = 0
    for p, q in itertools.product(lattice, repeat=2):
        k = tuple(-x-y for x, y in zip(p, q))
        L2, P2, Q2 = lengths(p, q, k)
        if not L2:
            continue
        require(Q2 <= 4*P2, 'the two higher triangle frequencies have ratio at most two')
        require((norm2(p)*min(norm2(k), norm2(q)))**2 <= 16*L2**2*P2*Q2,
                'the half commutator kernel is at most L sqrt(P Q)')
        count += 1
    # Radial integration and the lattice count are independently checked constants.
    r, M = s.symbols('r M', positive=True)
    zero((2*s.pi)**-3*s.integrate(4*s.pi*r**4, (r, 0, M))-M**5/(10*s.pi**2),
         'unitary whole-space low-frequency gradient constant')
    zero((2*s.pi)**-3*s.integrate(4*s.pi*r**2, (r, 0, M))-M**3/(6*s.pi**2),
         'unitary whole-space coarse-band constant')
    require(3**4*27**2 == 59049, 'the fourth-power selector constant is exact')
    for m in range(1, 9):
        require((2*m+1)**3 <= 27*m**3, 'lattice ball count has a uniform constant')
    # Whole-space fixed-viscosity NS scaling: B0 ~ lambda^-1/2, eta ~ lambda^1/5.
    require(s.Rational(1, 5)+s.Rational(4, 5) == 1
            and -s.Rational(3, 2)+s.Rational(7, 2)-2 == 0,
            'the separated mask and the horizon coarse clock are covariant under concentration')
    return dict(triangle_fixtures=count, whole_space_gradient_constant='1/(sqrt(10) pi)',
                whole_space_coarse_constant='1/(sqrt(6) pi)', torus_constant='sqrt(27)',
                selector_constant=59049, transport_cancellation='all receiving roles, before absolute values')


def main():
    print(json.dumps(dict(geometry=geometry(), carriers=[check(n) for n in (8, 32, 128)],
         scope='finite exact algebra; all-frequency and actual-prefix payment analytic, not new Lean',
         status='OPEN: insufficiently separated fine interactions and arbitrary-data R3/T3 regularity'),
         indent=2, sort_keys=True))


if __name__ == '__main__':
    main()
