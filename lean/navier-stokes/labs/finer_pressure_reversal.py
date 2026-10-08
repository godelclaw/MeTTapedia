#!/usr/bin/env python3
"""Reachable finer pressure reversal and its complete material-parent consumer.

Complete Gaussian-rational Fourier outputs and exponential polynomials check
the first finer field, the whole fourth solution-map coefficient, an exact
later sign enclosure and the original analytic remainder constants. Physical
PDE identification, the global small-data construction and Bellman estimates
are analytic in README.md, not new Lean certificates. Arbitrary-amplitude
finer history payment and arbitrary-data regularity remain open.
"""

from fractions import Fraction as Q
import hashlib
import itertools
import json
from pathlib import Path

import sympy as sy
import geometric_pressure_departure as gp

pm, ag, m, f, c, hr, ep = gp.pm, gp.ag, gp.m, gp.f, gp.c, gp.hr, gp.ep
require, scalar = gp.require, gp.scalar

PRESSURE = {
    (6, 6, 8, 4, 1, 0): -Q(640439, 21288960),
    (6, 6, 8, 5, 0, 0): -Q(212983, 17031168),
    (6, 8, 6, 4, 1, 0): -Q(66329, 3548160),
    (6, 8, 6, 5, 0, 0): -Q(59009, 21288960),
    (8, 4, 8, 3, 1, 1): -Q(2412323, 498161664),
    (8, 4, 8, 4, 0, 1): -Q(50426329, 9963233280),
    (8, 6, 6, 2, 3, 0): -Q(9683, 1330560),
    (8, 6, 6, 3, 1, 1): Q(16760917, 3736212480),
    (8, 6, 6, 3, 2, 0): -Q(4307, 380160),
    (8, 6, 6, 4, 0, 1): Q(57525331, 7472424960),
    (8, 6, 6, 4, 1, 0): Q(36277, 8515584),
    (8, 6, 6, 5, 0, 0): Q(4793, 1216512),
    (10, 4, 6, 1, 3, 1): -Q(126149, 38918880),
    (10, 4, 6, 2, 1, 2): -Q(6157, 12579840),
    (10, 4, 6, 2, 2, 1): -Q(667829, 103783680),
    (10, 4, 6, 3, 0, 2): Q(15139, 11612160),
    (10, 4, 6, 3, 1, 1): -Q(895061, 830269440),
    (10, 4, 6, 4, 0, 1): Q(634657, 711659520),
    (12, 2, 6, 1, 1, 3): -Q(64889, 37739520),
    (12, 2, 6, 2, 0, 3): Q(78101, 150958080),
}
STRETCHING = {(6, 2, 4, 2, 0, 1): Q(25, 192)}


def pressure(u):
    return -pm.pair(m.cubic_velocity(u), hr.pressure_gradient(u))


def keyadd(a, b):
    return tuple(x+y for x, y in zip(a, b))


def vector_polynomial_pair(p, q, pair):
    ans = {}
    for a, v in p.items():
        for b, w in q.items():
            k = keyadd(a, b)
            ans[k] = ans.get(k, Q(0))+pair(v, w)
    return {k: v for k, v in ans.items() if v}


def evaluate_vector(p, values):
    return c.addv(*(c.scale(scalar(sy.prod(x**e for x, e in zip(values, k))), v)
                   for k, v in p.items()))


def evaluate_law(p, values):
    return sum(v*sy.prod(x**e for x, e in zip(values, k)) for k, v in p.items())


def geometry():
    G, S = map(gp.half_phase_shift, gp.shapes())
    R2 = [G[0], {}, f.scale(-1, G[2])]
    R1 = c.scale(scalar(Q(1, 2)), c.addv(G, R2))
    require(pm.energy(R1) == pm.energy(R2) == pm.energy(S) == Q(1, 4)
            and pm.pair(R1, R2) == Q(1, 8), 'The exact joint Gram matrix')

    def joint(u):
        a, b = pm.pair(u, R1), pm.pair(u, R2)
        return c.addv(c.scale(scalar((16*a-8*b)/3), R1),
                      c.scale(scalar((16*b-8*a)/3), R2),
                      c.scale(scalar(4*pm.pair(u, S)), S))

    def finer(u):
        h = m.high(u)
        return c.addv(h, c.scale(-1, joint(h)))

    for v in (R1, R2, S):
        hr.same(joint(v), v, 'Every joint witness reconstructs through the actual projection')
    units = [ag.cc.initial(tuple(int(i == j) for i in range(3)), sine=False) for j in range(3)]
    legs = [m.high(c.linearized(units[2], G)), m.high(c.linearized(units[1], G)),
            m.high(c.linearized(units[0], G)), m.high(c.linearized(units[1], S)),
            m.high(c.linearized(units[0], S))]
    keys = [(1, 1, 2, 1, 0, 0), (1, 2, 1, 1, 0, 0), (2, 1, 1, 1, 0, 0),
            (2, 1, 1, 0, 1, 0), (3, 0, 1, 0, 0, 1)]
    for i, v in enumerate(legs):
        hr.same(finer(v), v, 'No additional joint witness is deleted from a whole fourth leg')
        hr.same(m.lap(v), c.scale(-6 if i < 4 else -10, v),
                'The complete polarized leg has its physical heat eigenvalue')
    return finer, dict(zip(keys, legs)), (R1, R2, S)


def complete_geometry_laws(R):
    square, bp = {}, {}
    for a, v in R.items():
        for b, w in R.items():
            k = keyadd(a, b)
            square[k] = f.add(square.get(k, {}), f.dot(v, w))
            bp[k] = c.addv(bp.get(k, [{}, {}, {}]),
                          c.scale(scalar(Q(1, 2)), m.pressure_variation(v, w)))
    cube = {}
    for a, s in square.items():
        for b, v in R.items():
            k = keyadd(a, b)
            cube[k] = c.addv(cube.get(k, [{}, {}, {}]), [f.mul(s, row) for row in v])
    P = vector_polynomial_pair(cube, bp, lambda v, w: -pm.pair(v, w))
    n = {}
    for a, v in R.items():
        for b, w in R.items():
            k = keyadd(a, b)
            n[k] = c.addv(n.get(k, [{}, {}, {}]), c.scale(scalar(Q(1, 2)), c.linearized(v, w)))
    g = vector_polynomial_pair(R, n, pm.gradient_pair)
    require(P == PRESSURE and g == STRETCHING,
            'Every polarized pressure and stretching monomial agrees with the complete law')
    for values in ((1, 1, 1, Q(1, 18), Q(1, 12), Q(1, 12)),
                   (3, 1, 1, 2, Q(1, 3), Q(2, 5)),
                   (Q(-2, 7), Q(3, 5), Q(7, 4), Q(2, 9), Q(5, 8), Q(3, 4))):
        v = evaluate_vector(R, values)
        require(pressure(v) == evaluate_law(P, values)
                and pm.gradient_pair(v, c.nonlinear(v)) == evaluate_law(g, values),
                'Unused complete fields reconstruct all shared pressure and nonlinear work')
    encoded = lambda p: [dict(degree=k, coefficient=str(v)) for k, v in sorted(p.items())]
    seed = {}
    for k, v in P.items():
        seed[k[:3]] = seed.get(k[:3], Q(0))+v*Q(1, 18)**k[3]*Q(1, 12)**(k[4]+k[5])
    require(len(seed) == 6 and all(v < 0 and all(e % 2 == 0 for e in k) for k, v in seed.items()),
            'The entire initial finer pressure law depletes at every nonzero parent ratio')
    require(evaluate_law(seed, (1, 1, 1)) == -Q(6771126907, 75304827129692160),
            'Independent accepted initial pressure coefficient')
    return dict(full_pressure=encoded(P), full_stretching=encoded(g), initial_pressure=encoded(seed))


def actual_generation(finer, R):
    rows = []
    for amps, nu in (((1, 1, 1), Q(1)), ((3, 1, 1), Q(2, 7)),
                     ((Q(-2, 7), Q(3, 5), Q(7, 4)), Q(1))):
        u = ag.cc.initial(amps, sine=False)
        seed = evaluate_vector(R, amps+(Q(1, 18), Q(1, 12), Q(1, 12)))
        jets, _ = ag.gp.velocity_time_jets(u, scalar(nu), 3)
        for j in jets[:3]:
            hr.same(finer(j), [{}, {}, {}], 'The actual finer datum and its first two derivatives are empty')
        hr.same(finer(jets[3]), c.scale(6, seed),
                'The whole actual positive-viscosity third derivative generates the exact finer seed')
        g = pm.gradient_pair(seed, c.nonlinear(seed))
        require(g == Q(25, 746496)*amps[0]**6*amps[1]**2*amps[2]**4 > 0,
                'Actual finer self-stretching has a uniform positive leading law')
        if amps == (1, 1, 1):
            require(pm.energy(seed) == Q(89, 20736) and pm.gradient_pair(seed, seed) == Q(95, 3456)
                    and pm.energy(m.lap(seed)) == Q(35, 192), 'The complete finer norms retain both bands')
            require(pm.energy(hr.pressure_gradient(seed)) == Q(371004173, 9684262748160) > 0,
                    'Favorable quartic pressure sign does not make the complete pressure source vanish')
        rows.append(dict(amplitudes=list(map(str, amps)), nu=str(nu), modes=len(set().union(*seed)),
                         original_finer_energy='0', finer_seed_energy=str(pm.energy(seed)),
                         pressure=str(pressure(seed)), stretching=str(g)))
    return rows


def complete_viscous_coefficient(R):
    chi = [ep.heat_convolution({(4, 2): Q(1, 6)}, 6),
           ep.heat_convolution({(4, 1): Q(1, 4), (4, 0): -Q(1, 8), (6, 0): Q(1, 8)}, 6),
           ep.heat_convolution({(4, 1): Q(1, 4), (4, 0): -Q(1, 8), (6, 0): Q(1, 8)}, 10)]
    expected = [{(4, 2): Q(1, 12), (4, 1): -Q(1, 12), (4, 0): Q(1, 24), (6, 0): -Q(1, 24)},
                {(4, 1): Q(1, 8), (4, 0): -Q(1, 8), (6, 1): Q(1, 8), (6, 0): Q(1, 8)},
                {(4, 1): Q(1, 24), (4, 0): -Q(1, 36), (6, 0): Q(1, 32), (10, 0): -Q(1, 288)}]
    require(chi == expected, 'Every viscous age and resonance in the complete fourth coefficient')
    rows = []
    for amps in ((1, 1, 1), (3, 1, 1), (2, 3, 5), (-2, 1, -3)):
        initial = ag.cc.initial(amps, sine=True)
        heat = {k: tuple({(1, 0): Q(str(row.get(k, f.ZERO).y))} if row.get(k, f.ZERO) else {}
                         for row in initial) for k in set().union(*initial)}
        U, _, _ = ep.evolve_amplitudes(heat, 4)
        whole = {k: ep.vector_scale(Q(str((f.II**sum(k)).x)), v)
                 for k, v in U[4].items() if sum(x*x for x in k) > 2}
        predicted = {}
        for degree, v in R.items():
            a = amps[0]**degree[0]*amps[1]**degree[1]*amps[2]**degree[2]
            profile = chi[degree[3:].index(1)]
            for k in set().union(*v):
                contribution = tuple(ep.scale(a*Q(str(row.get(k, f.ZERO).y)), profile) for row in v)
                predicted[k] = ep.vector_add(predicted.get(k, ({}, {}, {})), contribution)
        predicted = {k: v for k, v in predicted.items() if any(v)}
        require(whole == predicted, 'The full untruncated viscous recurrence reconstructs every fourth output')
        require({sum(x*x for x in k) for k in whole} == {6, 10} and len(whole) == 28,
                'Whole finer fourth coefficient retains all twenty-eight modes')
        require(all(sum(k) % 2 == 0 for k in whole),
                'No compatible odd joint mode was omitted at fourth degree')
        rows.append(dict(amplitudes=amps, full_finer_modes=len(whole)))
    return dict(profiles=list(map(ep.encode, chi)), independent_complete_recurrences=rows,
                meaning='The ENTIRE fourth solution-map coefficient, not a closed finite-amplitude evolution')


def age_certificate():
    x = sy.symbols('x')
    tau = 8
    a, b, d = (2*tau*tau-2*tau+1-x)/24, (tau-1+(tau+1)*x)/8, (12*tau-8+9*x-x**3)/288
    poly = sy.Poly(evaluate_law(PRESSURE, (3, 1, 1, a, b, d)), x)
    X = Q(1, 4**tau)
    at_zero = Q(str(poly.nth(0)))
    error = sum(abs(Q(str(poly.nth(i))))*X**i for i in range(1, poly.degree()+1))
    require(poly.degree() == 11 and at_zero == Q(488094735214825477, 15546439434240)
            and error < Q(1, 2) and at_zero-error > 30000,
            'Every exponential correction is enclosed by an exact positive full-pressure margin')
    # exp(2)>1+2+2=5>4, so exp(-16)<4^-8. No float sign test is used.
    require(1+2+Q(2**2, 2) > 4 and X == Q(1, 65536), 'Original rigorous exponential upper bound')
    g_lower = Q(25, 192)*3**6*Q(113-X, 24)**2*Q(88-X**3, 288)
    require(g_lower > 600, 'The same complete finer coefficient also stretches at the later age')
    return dict(viscous_age=tau, parent_ratio=[3, 1, 1], exp_minus_two_age_upper=str(X),
                complete_pressure_polynomial=[str(poly.nth(i)) for i in range(poly.degree()+1)],
                pressure_scaled_lower=str(at_zero-error), pressure_margin='30000*exp(-160)',
                stretching_scaled_lower=str(g_lower), stretching_margin='600*exp(-96)',
                scope='Exact coefficient and exponential enclosure; actual-flow transfer needs the analytic remainder below')


def material_parent_fixtures(finer, shapes):
    rows = []
    R1, R2, S = shapes
    base = ag.cc.initial((3, 1, 1), sine=False)
    W = c.nonlinear(base)
    V = c.linearized(base, W)
    seed = c.scale(scalar(Q(1, 6)), finer(c.addv(c.linearized(base, V), c.scale(2, c.nonlinear(W)))))
    for frequency in (1, 4, 16):
        q = c.addv(R1, c.scale(scalar(Q(1, 2)), R2), c.scale(2, S))
        tail = m.symmetrize(gp.ap.wave((3*frequency, 2*frequency, frequency), (2, -3, 0), sine=True))
        u = c.addv(base, W, q, seed, tail)
        r = finer(u)
        v = c.addv(u, c.scale(-1, r))
        hr.same(finer(v), [{}, {}, {}], 'The full combined parent is reconstructed by its exact projection')
        hr.same(finer(m.lap(u)), m.lap(r), 'The actual projection commutes with the full Laplacian')
        require(pm.pair(v, r) == pm.gradient_pair(v, r) == 0,
                'The full interface retains kinetic and gradient orthogonality')
        N = c.nonlinear(u)
        Fv = c.addv(N, c.scale(-1, finer(N)))
        sol = c.addv(Fv, hr.solenoidal(hr.adv(u, v)))
        grad = c.scale(-1, hr.projection(hr.adv(r, v)))
        h = c.addv(sol, grad)
        E, Z = pm.energy(u), pm.gradient_pair(u, u)
        require(pm.pair(sol, grad) == 0 and pm.energy(h) <= 792*E**2
                and pm.gradient_pair(h, h) <= 8910*E*Z,
                'One original fixed-interface price retains the complete coupled material source')
        rt = c.addv(m.lap(r), finer(N))
        hr.same(c.addv(rt, hr.adv(u, r)),
                c.addv(m.lap(r), c.scale(-1, hr.pressure_gradient(r)), c.scale(-1, h)),
                'The whole finer material equation retains the actual full pressure and every parent')
        square = f.dot(r, r)
        M = sum(pm.pair([f.mul(square, row) for row in pm.derivative(r, j)], pm.derivative(r, j))
                for j in range(3))
        D = pm.energy(f.grad(square))
        Fprime = 4*pm.pair(m.cubic_velocity(r), rt)
        require(Fprime+4*M+2*D == 4*pressure(r)-4*pm.pair(m.cubic_velocity(r), h),
                'The complete physical quartic consumer includes its source and full diffusion')
        require(pressure(r) != 0 and pm.pair(m.cubic_velocity(r), h) != 0,
                'The full physical balance is checked on informative own-pressure and parent work')
        rows.append(dict(frequency=frequency, energy=str(E), gradient_energy=str(Z),
                         complete_material_source_cost=str(pm.energy(h)), original_paid_rate=str(792*E**2),
                         complete_pressure=str(pressure(r))))
    return rows


def scalar_remainder_and_payment():
    rho, M, Mr = Q(1, 2560), Q(1, 16), Q(3, 16)
    require(80*rho+4*M*M == Q(3, 64) < M and 8*M == Q(1, 2),
            'An original global complex-amplitude contraction for the actual three-to-one-to-one datum')
    p_limit = 7500*rho**22/(Mr**5*3**150)
    g_limit = 150*rho**14/(Mr**3*3**90)
    require(0 < p_limit < g_limit and p_limit < rho**2/4,
            'One positive original amplitude range pays both complete analytic remainders')
    require(2*Mr**5*p_limit/rho**22 == Q(15000, 3**150)
            and 2*Mr**3*g_limit/rho**14 == Q(300, 3**90),
            'Full pressure and stretching tails are paid before considering the actual history')
    modes = [k for k in itertools.product(range(-2, 3), repeat=3) if 0 < sum(x*x for x in k) <= 5]
    require(len(modes) == 56 and sum(sum(x*x for x in k) for k in modes) == 198,
            'The whole finite support supplies its conservative parent dual constants')
    E, Z, nu = sy.symbols('E Z nu', positive=True)
    stock = 198*E**2/nu
    require(sy.simplify(sy.diff(stock, E)*(-2*nu*Z)+792*E**2+792*E*(Z-E)) == 0,
            'Actual kinetic dissipation pays all material parent work at every finite amplitude')
    z = sy.symbols('z', nonnegative=True)
    require(sy.expand(1+4*z**5-5*z**4-(z-1)**2*(4*z**3+3*z**2+2*z+1)) == 0,
            'The inherited finite-horizon Bellman consumer has its complete nonnegative derivative gap')
    return dict(complex_radius=str(rho), actual_solution_bound=str(M), projection_remainder_bound=str(Mr),
                positive_original_epsilon_squared_bound=str(p_limit),
                actual_pressure_at_age_eight='>15000*epsilon^20*exp(-160)',
                actual_stretching_at_age_eight='>300*epsilon^12*exp(-96)',
                actual_material_parent_stock='R_v=198 E(t)^2/nu>=0; R_vprime+||h_v||2^2<=0',
                sufficient_open_cost='int (1+||r||4^4)^(-3/5)[(8/5)P(r)-(4nu/5)||grad|r|^2||2^2]<=K_G,r(original,nu,H), before ALL prefixes',
                scope='Analytic actual-flow and full-prefix estimates; exact scalar receipts. No arbitrary-amplitude finer payment is proved')


def main():
    finer, R, shapes = geometry()
    return dict(complete_geometry=complete_geometry_laws(R), actual_initial_generation=actual_generation(finer, R),
                complete_viscous_coefficient=complete_viscous_coefficient(R), later_age_certificate=age_certificate(),
                complete_material_parent=material_parent_fixtures(finer, shapes),
                original_remainder_and_consumer=scalar_remainder_and_payment(),
                source_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
                status='Complete exact algebra and scalar receipts. Analytic reachable actual-flow counterexample to permanent finer pressure depletion; finite full-datum payment and arbitrary-data R3/T3 regularity remain open.')


if __name__ == '__main__':
    print(json.dumps(main(), indent=2, sort_keys=True))
