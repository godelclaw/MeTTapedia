#!/usr/bin/env python3
"""Quartic pressure renewal precedes every kinetic mode-transfer channel.

A sum-free initial Fourier support has a quintic pressure interaction.
Exact Fourier and independent Laurent-polynomial calculations support
the local actual-history obstruction. A separate analytic energy bound
pays a fixed original cubic receiver on every smooth solution prefix.
Complete evolving-receiver payment remains open.
"""
import argparse
import json
from pathlib import Path

import sympy as s
import phase_locked_renewal as incoming

f, rc, m, Q = incoming.f, incoming.rc, incoming.m, incoming.Q
add, scale, require = incoming.add, incoming.scale, incoming.require
ROOT = Path(__file__).resolve().parent
INPUT_PIN = '4e5a2d56813075f1c9a8aaec9eac5fd8487834812cdfd8ee137d733a32d094ae'
WAVES = [(3, 0, 0), (0, 3, 0), (0, 0, 3), (-1, -2, -2), (-2, -1, -1)]
VECTORS = [(0, 1, 0), (1, 0, 0), (1, 0, 0), (2, -1, 0), (1, -2, 0)]


def digest(path):
    return m.p.incoming.c.digest(path)


def inputs():
    path = ROOT/'phase_locked_renewal_results.json'
    require(digest(path) == INPUT_PIN, 'KPP1: preceding accepted receipt')
    row = json.loads(path.read_text())
    require(digest(ROOT/'phase_locked_renewal.py') == row['source_sha256'],
            'KPP1: preceding accepted source')
    for name, pin in row['dependencies_sha256'].items():
        require(Path(name).name == name and digest(ROOT/name) == pin,
                'KPP1: inherited source and receipt pins')
    incoming.inputs()
    return row


def field(sign=1):
    u = [{}, {}, {}]
    for i, (k, a) in enumerate(zip(WAVES, VECTORS)):
        mode = rc.mode(k, Q(-sign if i == 4 else 1), i == 4)
        u = add(u, [f.scale(a[j], mode) for j in range(3)])
    return u


def pair(a, b):
    return sum(m.pair(x, y) for x, y in zip(a, b))


def moments(u):
    N = rc.bilinear(u, u)
    p = f.tensor_pressure(f.tensor(u, u))
    X = f.add(*(f.mul(a, a) for a in u))
    receiver = [f.mul(X, a) for a in u]
    omega = incoming.curl(u)
    return N, p, receiver, dict(
        E=pair(u, u), Z=pair(omega, omega), F=m.pair(X, X),
        P4=4*pair(receiver, N),
        D4=-4*pair(receiver, [f.lap(a) for a in u]),
        g=pair(omega, incoming.curl(N)))


def physical():
    support = set(WAVES) | {tuple(-x for x in k) for k in WAVES}
    require(len(support) == 10 and all(4 < sum(x*x for x in k) < 16 for k in support),
            'KPP2: ten initial modes in one open dyadic annulus')
    require(s.Matrix(WAVES[:3]).det() == 27 and all(sum(k[j] for k in WAVES) == 0 for j in range(3)),
            'KPP2: full spatial rank and a five-mode resonance')
    require(not any(tuple(a+b for a, b in zip(p, q)) in support for p in support for q in support),
            'KPP2: every ordered kinetic triad product initially vanishes')
    rows = []
    for sign in (1, -1):
        u = field(sign)
        N, p, receiver, obs = moments(u)
        require(not rc.divergence(u) and all(f.ORIGIN not in a for a in u),
                'KPP3: mean-zero solenoidal actual initial data')
        for a in u:
            for k, z in a.items():
                require(a.get(tuple(-x for x in k), 0) == f.QQ_I(z.x, -z.y),
                        'KPP3: Hermitian reality')
        require(all(not a.get(k, 0) for a in N for k in support),
                'KPP3: no full nonlinear output overlaps the initial support')
        literal = add(scale(-1, [f.adv(u, a) for a in u]), scale(-1, f.grad(p)))
        rc.equal_vectors(N, literal, 'KPP3: complete advection and canonical pressure')
        expected = dict(E=Q(13, 2), Z=Q(51), F=Q(731, 8), P4=Q(sign*191, 14), D4=Q(2862), g=Q(0))
        require(all(obs[k] == f.QQ_I.convert(v) for k, v in expected.items()),
                'KPP4: both physical phase choices retain exact complete observations')
        nu = Q(1, 4000)
        rate = add(N, scale(nu, [f.lap(a) for a in u]))
        for k in support:
            work = sum(f.QQ_I(a[k].x, -a[k].y)*b.get(k, f.QQ_I.zero)
                       for a, b in zip(u, rate) if k in a)
            norm = sum(a[k].x*a[k].x+a[k].y*a[k].y for a in u if k in a)
            require(work.x == -f.QQ_I.convert(nu).x*sum(x*x for x in k)*norm,
                    'KPP4: every initially occupied modal energy has only viscous change')
        rows.append(dict(sign=sign, **{k: str(v) for k, v in obs.items()},
                         F_rate=str(obs['P4']-nu*obs['D4']),
                         all_kinetic_triad_products_zero=True))
    u = field()
    N, p, receiver, obs = moments(u)
    require((obs['P4']-Q(1, 4000)*obs['D4']) == f.QQ_I.convert(Q(180983, 14000)),
            'KPP4: strict actual fourth-moment gain after full positive viscosity')
    rescaled = [{tuple(2*x for x in k): 2*c for k, c in a.items()} for a in u]
    scaled_N, _, _, scaled_obs = moments(rescaled)
    rc.equal_vectors(scaled_N,
                     [{tuple(2*x for x in k): 8*c for k, c in a.items()} for a in N],
                     'KPP4: actual NS rescaling retains every nonlinear output')
    require(scaled_obs['F'] == 16*obs['F']
            and scaled_obs['P4'] == 64*obs['P4'] and scaled_obs['D4'] == 64*obs['D4'],
            'KPP4: the finite-translation-invariant sector retains the same price obstruction')
    k = (1, -1, 2)
    nk = [f.QQ_I.convert(a.get(k, 0)) for a in N]
    ck = [f.QQ_I.convert(a.get(k, 0)) for a in receiver]
    require(nk == [f.QQ_I(0, -1), f.QQ_I.zero, f.QQ_I(0, Q(1, 2))]
            and ck == [f.QQ_I(0, Q(-5, 2)), f.QQ_I(0, Q(3, 2)), f.QQ_I.zero],
            'KPP5: newborn three-dimensional velocity and existing cubic receiver')
    gain = 8*sum(f.QQ_I(c.x, -c.y)*n for c, n in zip(ck, nk)).x
    require(gain == 20 and 2*sum(z.x*z.x+z.y*z.y for z in nk) == f.QQ_I.convert(Q(5, 2)).x,
            'KPP5: linear-order quartic work and quadratic-order newborn kinetic energy')
    chi = rc.project(receiver)
    require(not rc.divergence(chi) and pair(chi, N) == pair(receiver, N),
            'KPP6: the original solenoidal cubic receiver observes the complete work')
    require(not pair(chi, f.grad(p))
            and pair(chi, N) == -pair(chi, [f.adv(u, a) for a in u]),
            'KPP6: fixed-receiver pressure cancels before its energy estimate')
    bound = sum(abs(c.x)+abs(c.y) for a in chi for c in a.values())
    require(bound == f.QQ_I.convert(Q(2588727347, 7354710)).x,
            'KPP6: explicit original Fourier bound for the receiver supremum')
    result = dict(phases=rows, pressure_modes=len(p),
                  nonlinear_modes=len(set().union(*(set(a) for a in N))),
                  selected_mode=list(k), selected_nonlinearity=list(map(str, nk)),
                  selected_receiver=list(map(str, ck)), selected_quartic_pair_work='20',
                  selected_kinetic_pair_t2='5/2',
                  generated_vertical_source_L2_sq=str(m.pair(N[2], N[2])),
                  invariant_rescaling='u(x,t)=2 v(2x,4t): Q_G=F, full pressure and diffusion multiply by 64',
                  receiver_supremum_upper_bound=str(bound),
                  periodic_original_receiver_allowance=str(52000*bound))
    return u, N, p, result


def heat_forecast():
    ring = f.QQ_I.poly_ring('q')
    q = ring.gens[0]
    u = [{k: c*q**sum(a*a for a in k) for k, c in component.items()} for component in field()]
    _, _, _, obs = moments(u)
    require(obs['P4'] == ring.convert(Q(191, 14))*q**42,
            'KPP7: complete quintic pressure forecast while support stays sum-free')
    return dict(pressure_curve='(191/14) exp(-42 tau)',
                kinetic_triad_envelope='zero for every heat time',
                heat_curve_is_NS_history=False)


def independent_laurent(u, N, p):
    x = s.symbols('x y z', nonzero=True)
    monomial = lambda k: s.prod(a**b for a, b in zip(x, k))
    cosine = lambda k: (monomial(k)+monomial(tuple(-a for a in k)))/2
    sine = lambda k: (monomial(k)-monomial(tuple(-a for a in k)))/(2*s.I)
    c = cosine((1, 2, 2)); d = sine((2, 1, 1))
    actual = [cosine((0, 3, 0))+cosine((0, 0, 3))+2*c+d,
              cosine((3, 0, 0))-c-2*d, s.Integer(0)]
    polynomial = lambda a: s.expand(sum(s.sympify(str(z))*monomial(k) for k, z in a.items()))
    derivative = lambda a, j: s.expand(s.I*x[j]*s.diff(a, x[j]))
    zero = lambda a: require(s.expand(a) == 0, 'KPP8: independent physical Laurent identity')
    def integral(a):
        a = s.expand(a)
        for variable in x:
            a = a.coeff(variable, 0)
        return s.simplify(a)
    for a, b in zip(actual, u):
        zero(a-polynomial(b))
    G = [[derivative(actual[i], j) for j in range(3)] for i in range(3)]
    zero(sum(G[i][i] for i in range(3)))
    pressure = polynomial(p)
    require(integral(pressure) == 0, 'KPP8: canonical pressure normalization')
    zero(sum(derivative(derivative(pressure, j), j) for j in range(3))
         +sum(G[i][j]*G[j][i] for i in range(3) for j in range(3)))
    for i in range(3):
        zero(-sum(actual[j]*G[i][j] for j in range(3))-derivative(pressure, i)-polynomial(N[i]))
    X = s.expand(sum(a*a for a in actual))
    pressure_work = -4*integral(X*sum(actual[j]*derivative(pressure, j) for j in range(3)))
    diffusion = (4*integral(X*sum(G[i][j]**2 for i in range(3) for j in range(3)))
                 +2*integral(sum(derivative(X, j)**2 for j in range(3))))
    require(integral(X) == s.Rational(13, 2) and integral(X*X) == s.Rational(731, 8),
            'KPP8: independent kinetic and quartic moments')
    require(pressure_work == s.Rational(191, 14) and diffusion == 2862,
            'KPP8: independent complete pressure work and viscous diffusion')
    return dict(pressure_poisson=True, full_nonlinearity=True,
                pressure_work=str(pressure_work), diffusion=str(diffusion),
                independent_physical_coordinates='exp(ix), exp(iy), exp(iz)')


def main(write):
    row = inputs()
    u, N, p, actual = physical()
    heat = heat_forecast()
    laurent = independent_laurent(u, N, p)
    dependencies = dict(row['dependencies_sha256'])
    for name in ('phase_locked_renewal.py', 'phase_locked_renewal_results.json'):
        dependencies[name] = digest(ROOT/name)
    result = dict(source_sha256=digest(Path(__file__)), input_receipt_sha256=INPUT_PIN,
                  dependencies_sha256=dependencies, physical=actual, heat=heat, independent=laurent,
                  failed_price='integral(P4-theta nu D4) <= finite original coefficient times integral of the complete absolute kinetic triad envelope; no additive allowance',
                  actual_history_argument='analytic local H8 solution, weighted Fourier l1 continuity: envelope O(t), integrated envelope O(t^2), pressure excess c t+o(t)',
                  fixed_original_receiver=dict(definition='chi0=P_sol(|u0|^2 u0)',
                      periodic_all_prefix_price='integral |4<chi0,N(u)>| <= 2 ||u0||2^2 ||chi0||infinity/nu for mean-zero period-2pi data',
                      finite_horizon_price='integral |4<chi0,N(u)>| <= 4 ||chi0||infinity ||u0||2^2 sqrt(H/(2nu))',
                      residual='4<|u|^2u-chi0,N(u)> retains complete evolving geometry and remains unpaid',
                      PDE_proof_analytic=True),
                  arbitrary_original_allowance_refuted=False, complete_family_paid=False,
                  arbitrary_data_paid=False, new_Lean_declarations=False)
    payload = json.dumps(result, indent=2)+'\n'
    target = ROOT/'kinetic_port_pressure_results.json'
    if write:
        target.write_text(payload)
    else:
        require(target.read_text() == payload, 'KPP9: fresh accepted receipt replay')
    print(json.dumps(dict(dependency_pins=len(dependencies), full_physical_checks=True,
                         independent_Laurent_checks=True, kinetic_price_refuted_analytic=True,
                         complete_history_payment=False), indent=2), flush=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write', action='store_true')
    main(parser.parse_args().write)
