"""A damped carrier leaves a descendant with positive viscous quartic growth.

The initial-layer construction and transfer to actual local NS histories
reuse the analytic argument in README.md, not a new Lean certificate.
Every Fourier output and the carrier's pressure-generated return remain.
This is a finite burst, not an arbitrary-data reserve or an infinite cycle.
"""
import hashlib
import json
from fractions import Fraction
from pathlib import Path

import fourier_interactions as rational
import oscillatory_parent_release as release
import passive_projection_return as p

f, Q = p.f, p.Q
PINS = {
    'fourier_interactions.py': '6730cb8a6d0f7a2668d5fbe1fb624cea404ab37192628ae7bcffff0460203241',
    'oscillatory_parent_release.py': '058a06209d48401fcca67ecac4fdd1ecbf2d00a7a00b66812c5bda9e4baf959d',
    'passive_projection_return.py': '5dcd7988b9b111dbe05b2baf1ab7d5c6a0d1eac7716960f8d4cdc9cde3ba6f8e',
    'pressure_history_source.py': 'd3310b3afa4bdf02edf9eee8f523edfea9b04f51d1e5f27c01e41c01634a6e42',
    'reciprocal_pattern_cycles.py': 'cf3e44749952fbd3542436424e63e4c0f2efbce2a36cfa514798e41f33a5f97b',
}


def seed(last):
    waves = ((1, 0, 1), (1, -1, 1), (2, 0, 1), (2, -1, 1))
    V = [{}, {}, {}]
    for k, c in zip(waves, (-1, 2, 1, last)):
        for j, a in enumerate((-k[1], k[0], 0)):
            V[j] = f.add(V[j], release.mode(k, c*a))
    p.physical(V)
    p.need(not V[2] and all(f.ORIGIN not in v for v in V),
           'the envelope is horizontal and mean zero')
    return V


def observations(W):
    p.physical(W)
    e = f.dot(W, W)
    C = [f.mul(e, z) for z in W]
    N = p.source(W)
    pressure = f.tensor_pressure(f.tensor(W, W))
    p.need(p.inner(C, p.adv(W, W)) == f.ZERO,
           'self-transport has zero integrated fourth-moment work')
    G = -4*p.inner(C, f.grad(pressure))
    p.need(G == 4*p.inner(C, N),
           'the complete canonical pressure gives the projected-source work')
    D4 = p.quartic_diffusion(W)
    p.need(D4 == -4*p.inner(C, p.lap(W)),
           'every quartic diffusion term is retained')
    omega = f.curl(W)
    T = p.inner(omega, f.curl(N))
    D2 = p.inner(p.lap(W), p.lap(W))
    return dict(E=p.inner(W, W), F=p.meanprod(e, e), G=G, D4=D4,
                T=T, D2=D2), C


def independent_work(V, W, observations):
    # Independent rational vector convolutions use hat(W)=i*a. The source
    # of the real/even V has the opposite sign to B's imaginary/odd inputs.
    modes = set().union(*V)
    vr = {k:tuple(Fraction(str(c.get(k, f.ZERO).x)) for c in V) for k in modes}
    p.need(all(not z.y for c in V for z in c.values()), 'the input coefficients are real')
    wr = rational.scale(-1, rational.B(vr, vr))
    rational.validate(wr)
    for k in set(wr).union(*W):
        p.need(tuple(Fraction(str(c.get(k, f.ZERO).y)) for c in W) == wr.get(k, rational.ZERO)
               and all(not c.get(k, f.ZERO).x for c in W),
               'independent rational Leray convolution reconstructs the descendant')
    cubic = {}
    for k, a in wr.items():
        for ell, b in wr.items():
            for m, c in wr.items():
                output = tuple(x+y+z for x,y,z in zip(k, ell, m))
                value = -rational.dot(a, b)
                cubic[output] = tuple(x+value*y for x,y in zip(cubic.get(output, rational.ZERO), c))
    cubic = {k:a for k,a in cubic.items() if any(a)}
    values = dict(G=4*rational.pair(cubic, rational.B(wr, wr)),
                  D4=4*rational.pair(cubic, rational.A(wr)),
                  F=rational.pair(cubic, wr), E=rational.pair(wr, wr))
    p.need(all(value == Fraction(str(observations[key].x)) for key,value in values.items()),
           'independent rational fifth-degree work and complete diffusion agree')


def fixture(last):
    V = seed(last)
    W = p.source(V)
    release.field_equal(W, release.s.nonlinear(V),
                        'the existing release theorem uses the same full source')
    o, C = observations(W)
    independent_work(V, W, o)
    p.need(p.inner(V, V) == Q(29), 'both phase choices retain the original kinetic spectrum')
    p.need(o['G'].x > 0 if last == -3 else o['G'].x < 0,
           'the selected phase controls the signed descendant pressure work')
    if last == -3:
        p.need(o['G'] == Q(5202231308832870872709673)/5507402952107265484275,
               'exact positive descendant pressure coefficient')
        p.need(o['D4'] == Q(243766511456)/2676429,
               'exact complete fourth-moment diffusion')
        p.need(o['E'] == Q(20875)/306 and o['F'] == Q(1064290779233)/149880024,
               'exact descendant energy and fourth moment')
        p.need(o['T'] == Q(3510)/119 and o['D2'] == Q(1968),
               'the same descendant also has positive enstrophy production')
        p.need(144*o['G']-o['D4'] == Q(27501387096785567717744368)/611933661345251720475
               and (144*o['G']-o['D4']).x > 0,
               'viscosity is subtracted before claiming fourth-moment growth')
        p.need(o['G'].x > 940 and o['D4'].x < 92000
               and (144*o['G']-o['D4']).x > 44000,
               'the displayed simpler strict margins hold in exact arithmetic')

    carriers = []
    for n in (8, 11):
        u = [f.mul(release.mode((0, 0, n), n), v) for v in V]
        p.physical(u)
        source = p.source(u)
        low = [{k:a for k, a in row.items() if abs(k[2]) <= 2} for row in source]
        p.equal(low, p.scale(Q(n*n)/2, W),
                'all slow difference outputs give the full mean pressure source')
        p.need(any(p.vsum(source, p.scale(-Q(1), low))),
               'the higher sum outputs are present, rather than truncated')
        p.need(p.inner(u, u) == Q(29*n*n)/2,
               'the finite original energy pays the generated motion')
        speed = f.dot(u, u)
        Vspeed = f.dot(V, V)
        p.need(p.meanprod(speed, speed) == Q(3*n**4)/8*p.meanprod(Vspeed, Vspeed),
               'the original fourth moment grows like the fourth power of carrier frequency')
        carriers.append(n)

    rates = []
    for nu in (Q(1), Q(2)/7):
        # epsilon=24 nu releases alpha W, alpha=epsilon^2/(4 nu)=144 nu.
        alpha = 144*nu
        tangent = p.vsum(p.scale(alpha*alpha, p.source(W)),
                         p.scale(nu*alpha, p.lap(W)))
        rate4 = 4*alpha**3*p.inner(C, tangent)
        rate2 = 2*alpha*p.inner(f.curl(W), f.curl(tangent))
        kinetic = 2*alpha*p.inner(W, tangent)
        p.need(rate4 == nu*alpha**4*(144*o['G']-o['D4']),
               'the full positive-viscosity fourth-moment tangent agrees')
        p.need(rate2 == 2*nu*alpha**2*(144*o['T']-o['D2']),
               'the full enstrophy tangent agrees at nonunit viscosity')
        p.need(kinetic.x < 0, 'whole-fluid kinetic energy is strictly decreasing')
        p.need(rate4.x > 0 if last == -3 else rate4.x < 0,
               'the strict viscous growth sign survives the complete tangent')
        rates.append(dict(nu=str(nu.x), fourth_rate_sign=1 if rate4.x > 0 else -1,
                          enstrophy_rate_sign=1 if rate2.x > 0 else -1,
                          kinetic_rate_sign=-1))

    # Reuse the complete three-channel layer, including its vertical feedback.
    profile = release.profile_checks(V)
    projections = release.projection_checks(V)
    return dict(last_coefficient=last, carrier_samples=carriers,
                observations={k:str(v.x) for k,v in o.items()},
                physical_tangents=rates, full_layer=profile,
                pressure_projection_checks=projections)


def main():
    root = Path(__file__).resolve().parent
    for name, pin in PINS.items():
        p.need(hashlib.sha256((root/name).read_bytes()).hexdigest() == pin,
               'the reused algebra source has its recorded content')
    a, b = seed(-3), seed(3)
    modes = set().union(*a, *b)
    for k in modes:
        squared = lambda v: sum((z*Q(z.x, -z.y) for z in (c.get(k, f.ZERO) for c in v)), f.ZERO)
        p.need(squared(a) == squared(b), 'the entire original kinetic spectrum is phase-blind')
    result = dict(fixtures=[fixture(-3), fixture(3)], dependency_sha256=PINS,
                  source_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
                  analytic_reuse='oscillatory initial layer (262)--(268), including the return channel',
                  certificate_scope='exact Fourier identities; local PDE transfer remains analytic',
                  not_claimed=['an infinite renewal chain', 'an original-data PPC5 payment',
                               'a reached amplified-regime r>64 history', 'a new Lean theorem'])
    print(json.dumps(result, indent=2, sort_keys=True))


if __name__ == '__main__':
    main()
