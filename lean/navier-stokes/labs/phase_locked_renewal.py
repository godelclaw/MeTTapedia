#!/usr/bin/env python3
"""Symmetry preserves triadic phases during actual three-dimensional transfer.

Exact Fourier and independent physical-space checks support an analytic
local NS history: planar helical phases stay fixed, a generated stress
feeds a parent, and enstrophy and the fourth moment increase. This tests
phase-variation payment, not an arbitrary original-data allowance.
"""
import argparse
import itertools
import json
import math
from pathlib import Path

import sympy as s
import unit_speed_pressure_renewal as incoming

f, rc, m, Q = incoming.f, incoming.rc, incoming.m, incoming.Q
add, scale = incoming.incoming.add, incoming.incoming.scale
require, expr = incoming.require, incoming.expr
ROOT = Path(__file__).resolve().parent
INPUT_PIN = '4c8c3be1055cfc98155fa03aa65ca29b4de4e856d4f8e7a656e12f6cfbdeb696'


def inputs():
    digest = m.p.incoming.c.digest
    path = ROOT/'unit_speed_pressure_renewal_results.json'
    require(digest(path) == INPUT_PIN, 'PLR1: accepted preceding receipt')
    row = json.loads(path.read_text())
    require(digest(ROOT/'unit_speed_pressure_renewal.py') == row['source_sha256'],
            'PLR1: accepted preceding source')
    for name, pin in row['dependencies_sha256'].items():
        require(Path(name).name == name and digest(ROOT/name) == pin,
                'PLR1: inherited source and receipt pins')
    incoming.inputs()
    return row


def curl(u):
    return [f.add(f.diff(u[2], 1), f.scale(-1, f.diff(u[1], 2))),
            f.add(f.diff(u[0], 2), f.scale(-1, f.diff(u[2], 0))),
            f.add(f.diff(u[1], 0), f.scale(-1, f.diff(u[0], 1)))]


def fields():
    co = lambda k: rc.mode(k, Q(1), False)
    si = lambda k: rc.mode(k, Q(1), True)
    psi = f.add(co((6, 0, 0)), f.scale(2, co((0, 5, 0))), co((6, 5, 0)))
    v = [f.diff(psi, 1), f.scale(-1, f.diff(psi, 0)), {}]
    z = f.mul(si((3, 0, 0)), co((0, 0, 3)))
    w = [z, f.scale(-1, z), f.scale(-1, f.mul(co((3, 0, 0)), si((0, 0, 3))))]
    return add(v, w), v, w


def symmetry(u):
    require(not rc.divergence(u), 'PLR2: exact solenoidality')
    for j, a in enumerate(u):
        require(f.ORIGIN not in a, 'PLR2: zero spatial mean')
        for k, z in a.items():
            require(not z.x, 'PLR2: central inversion gives imaginary coefficients')
            kr = (k[0], k[1], -k[2])
            require(a.get(kr, 0) == (-z if j == 2 else z),
                    'PLR2: vector reflection in the third coordinate')


def physical():
    u, v, w = fields()
    N = rc.bilinear(u, u)
    pressure = f.tensor_pressure(f.tensor(u, u))
    literal = add(scale(-1, [f.adv(u, a) for a in u]), scale(-1, f.grad(pressure)))
    rc.equal_vectors(N, literal, 'PLR3: entire transport and canonical pressure')
    symmetry(u)
    symmetry(N)
    nu = Q(1, 4000)
    rate = add(N, scale(nu, [f.lap(a) for a in u]))
    second = add(scale(nu, [f.lap(a) for a in rate]),
                 rc.bilinear(rate, u), rc.bilinear(u, rate))
    symmetry(rate)
    symmetry(second)
    support = sorted(set().union(*(set(a) for a in u)))
    require(all(16 < sum(x*x for x in k) < 64 for k in support),
            'PLR3: all original modes lie in one open dyadic annulus')
    require(s.Matrix([[6, 0, 0], [0, 5, 0], [3, 0, 3]]).det() == 90,
            'PLR3: original wave vectors span three dimensions')
    pair = lambda a, b: sum(m.pair(x, y) for x, y in zip(a, b))
    omega = curl(u)
    E, Z = pair(u, u), pair(omega, omega)
    g = pair(omega, curl(N))
    D = sum(m.pair(f.diff(a, j), f.diff(a, j)) for a in omega for j in range(3))
    X = f.add(*(f.mul(a, a) for a in u))
    F = m.pair(X, X)
    P4 = 4*sum(m.pair(f.mul(X, a), b) for a, b in zip(u, N))
    D4 = -4*sum(m.pair(f.mul(X, a), f.lap(a)) for a in u)
    require((E, Z, g, D, F, P4, D4) == tuple(map(f.QQ_I.convert,
            (Q(397, 4), Q(3772), Q(81), Q(336623, 2), Q(997433, 64),
             Q(107097539283, 5682794), Q(19586473, 8)))),
            'PLR4: complete physical observations and rates')
    require(not pair(u, N) and (g-nu*D).x > 0 and (P4-nu*D4).x > 0,
            'PLR4: kinetic conservation and actual positive-viscosity growth')
    nw = rc.bilinear(w, w)
    expected = [{}, f.scale(Q(3, 2), rc.mode((6, 0, 0), Q(1), True)), {}]
    rc.equal_vectors(nw, expected, 'PLR5: full hidden-parent acceleration')
    require(pair(v, nw) == f.QQ_I.convert(Q(9, 2)), 'PLR5: nonzero original parent energy input')
    zeta_source = curl(nw)[2]
    f.equal(zeta_source, f.scale(9, rc.mode((6, 0, 0), Q(1), False)),
            'PLR5: averaged planar vorticity has a genuine source')
    zeta = curl(v)[2]
    require(sum(zeta.values()) == f.QQ_I.convert(147)
            and sum(f.lap(zeta).values()) == f.QQ_I.convert(-6267),
            'PLR5: exact initial planar-vorticity maximum and Laplacian')
    require(9-nu*6267 == Q(29733, 4000),
            'PLR5: the original planar maximum increases despite viscosity')
    p, q, k = (6, 0, 0), (0, 5, 0), (6, 5, 0)
    up = [{j: a for j, a in component.items() if j in (p, tuple(-x for x in p))}
          for component in u]
    uq = [{j: a for j, a in component.items() if j in (q, tuple(-x for x in q))}
          for component in u]
    triad = add(rc.bilinear(up, uq), rc.bilinear(uq, up))
    require(all(a.get(k, 0) == b.get(k, 0) for a, b in zip(N, triad)),
            'PLR6: selected initial output retains the full convolution')
    uk = s.Matrix([s.sympify(str(a.get(k, 0))) for a in u])
    bk = s.Matrix([s.sympify(str(a.get(k, 0))) for a in triad])
    transfer = s.simplify(4*s.re(s.conjugate(uk).dot(bk)))
    require(transfer == 330, 'PLR6: selected real mode pair receives energy')
    return u, pressure, N, dict(
        support=support, source_modes=len(set().union(*(set(a) for a in N))),
        pressure_modes=len(pressure), energy=str(E), enstrophy=str(Z),
        stretching=str(g), enstrophy_diffusion=str(D),
        viscosity='1/4000', enstrophy_rate=str(2*(g-nu*D)),
        fourth_moment=str(F), fourth_moment_pressure=str(P4),
        fourth_moment_diffusion=str(D4), fourth_moment_rate=str(P4-nu*D4),
        triad_energy_transfer=str(transfer), hidden_parent_energy_input='9',
        planar_vorticity_maximum='147', planar_maximum_rate='29733/4000')


def helicity():
    p, q = s.Matrix([6, 0, 0]), s.Matrix([0, 5, 0])
    k, z = p+q, s.Matrix([0, 0, 1])
    norm = lambda a: s.sqrt(a.dot(a))
    tangent = lambda a: s.Matrix([-a[1], a[0], 0])/norm(a)
    h = lambda a, sign: (tangent(a)+s.I*sign*z)/s.sqrt(2)
    up, uq, uk = s.I*s.Matrix([0, -3, 0]), s.I*s.Matrix([5, 0, 0]), s.I*s.Matrix([s.Rational(5, 2), -3, 0])
    projection = s.eye(3)-k*k.T/k.dot(k)
    rows = []
    for sk, sp, sq in itertools.product((1, -1), repeat=3):
        ap, aq, ak = [s.conjugate(h(a, sign)).dot(b)
                      for a, sign, b in ((p, sp, up), (q, sq, uq), (k, sk, uk))]
        source = -s.I*projection*(q.dot(h(p, sp))*h(q, sq)+p.dot(h(q, sq))*h(p, sp))
        coefficient = s.simplify(s.conjugate(h(k, sk)).dot(source))
        require(s.re(coefficient) == 0 and coefficient != 0,
                'PLR7: nonzero helical interaction coefficient with fixed argument')
        require(all(s.re(a) == 0 and s.im(a) < 0 for a in (ap, aq, ak)),
                'PLR7: all selected helical amplitudes have the same initial argument')
        work = s.simplify(4*s.re(s.conjugate(ak)*coefficient*ap*aq))
        rows.append(dict(signs=[sk, sp, sq], coefficient=str(coefficient), transfer=str(work)))
    require(s.simplify(sum(s.sympify(row['transfer']) for row in rows)) == 330,
            'PLR7: all eight helical interactions reconstruct the full transfer')
    require(s.simplify(s.sympify(rows[0]['transfer'])-(165+15*s.sqrt(61))/4) == 0,
            'PLR7: positive transfer in the selected positive-helicity triad')
    return rows


def independent_polynomial(u, pressure, source):
    sx, cx, sy, cy, sz, cz = s.symbols('sx cx sy cy sz cz', real=True)
    variables = (sx, cx, sy, cy, sz, cz)
    ideal = s.groebner([sx*sx+cx*cx-1, sy*sy+cy*cy-1, sz*sz+cz*cz-1],
                      sx, sy, sz, cx, cy, cz, domain=s.QQ)
    derivative = [lambda a: s.expand(3*(cx*s.diff(a, sx)-sx*s.diff(a, cx))),
                  lambda a: s.expand(5*(cy*s.diff(a, sy)-sy*s.diff(a, cy))),
                  lambda a: s.expand(3*(cz*s.diff(a, sz)-sz*s.diff(a, cz)))]
    zero = lambda a: require(ideal.reduce(s.expand(a))[1] == 0,
                             'PLR8: independent circle-polynomial physical identity')
    sin2, cos2 = 2*sx*cx, 2*cx*cx-1
    mix = sin2*cy+cos2*sy
    actual = [-10*sy-5*mix+sx*cz, 6*sin2+6*mix-sx*cz, -cx*sz]

    def polynomial(a):
        result = 0
        for k, value in a.items():
            term = s.sympify(str(value))
            for j, (sn, cs, frequency) in enumerate(((sx, cx, 3), (sy, cy, 5), (sz, cz, 3))):
                require(k[j] % frequency == 0, 'PLR8: exact common circle coordinates')
                n = k[j]//frequency
                term *= (cs+(s.I if n >= 0 else -s.I)*sn)**abs(n)
            result += term
        result = s.expand(result)
        require(s.im(result) == 0, 'PLR8: physical polynomial is real')
        return result

    for a, b in zip(actual, u):
        zero(a-polynomial(b))
    zero(sum(derivative[j](actual[j]) for j in range(3)))
    p = polynomial(pressure)
    G = [[derivative[j](actual[i]) for j in range(3)] for i in range(3)]
    zero(sum(derivative[j](derivative[j](p)) for j in range(3))
         +sum(G[i][j]*G[j][i] for i in range(3) for j in range(3)))
    for i in range(3):
        zero(-sum(actual[j]*G[i][j] for j in range(3))-derivative[i](p)-polynomial(source[i]))

    def moment(a, b):
        if a % 2 or b % 2:
            return 0
        j, k = a//2, b//2
        return s.Rational(math.factorial(2*j)*math.factorial(2*k),
                          4**(j+k)*math.factorial(j)*math.factorial(k)*math.factorial(j+k))

    def integrate(a):
        return sum(coefficient*moment(powers[0], powers[1])*moment(powers[2], powers[3])
                   *moment(powers[4], powers[5])
                   for powers, coefficient in s.Poly(s.expand(a), *variables).terms())

    omega = [G[2][1]-G[1][2], G[0][2]-G[2][0], G[1][0]-G[0][1]]
    g = integrate(sum(omega[i]*G[i][j]*omega[j] for i in range(3) for j in range(3)))
    require(g == 81, 'PLR8: independent full vortex-stretching integral')
    require(integrate(sum(a*a for a in actual)) == s.Rational(397, 4),
            'PLR8: independent kinetic energy')
    require(integrate(sum(a*a for a in omega)) == 3772,
            'PLR8: independent enstrophy')
    X = sum(a*a for a in actual)
    require(integrate(X*X) == s.Rational(997433, 64),
            'PLR8: independent full fourth moment')
    pressure_work = -4*integrate(X*sum(actual[j]*derivative[j](p) for j in range(3)))
    require(pressure_work == s.Rational(107097539283, 5682794),
            'PLR8: independent complete fourth-moment pressure work')
    diffusion = (4*integrate(X*sum(G[i][j]**2 for i in range(3) for j in range(3)))
                 +8*integrate(sum(sum(actual[i]*G[i][j] for i in range(3))**2
                                   for j in range(3))))
    require(diffusion == s.Rational(19586473, 8),
            'PLR8: independent complete fourth-moment diffusion')
    return dict(full_pressure_poisson=True, full_nonlinearity=True,
                independent_stretching=str(g), independent_pressure_work=str(pressure_work),
                independent_fourth_diffusion=str(diffusion), circle_coordinates='(3x,5y,3z)')


def main(write):
    previous = inputs()
    u, p, N, physical_result = physical()
    rows = helicity()
    polynomial_result = independent_polynomial(u, p, N)
    dependencies = dict(previous['dependencies_sha256'])
    for name in ('unit_speed_pressure_renewal.py', 'unit_speed_pressure_renewal_results.json'):
        dependencies[name] = m.p.incoming.c.digest(ROOT/name)
    result = dict(source_sha256=m.p.incoming.c.digest(Path(__file__)), input_receipt_sha256=INPUT_PIN,
                  dependencies_sha256=dependencies, physical=physical_result,
                  helical_interactions=rows, polynomial=polynomial_result,
                  symmetry_and_local_PDE_persistence='analytic, not Lean-certified',
                  failed_price='positive selected triad transfer <= C times total variation of its relative phase',
                  arbitrary_original_allowance_refuted=False,
                  indefinitely_active_coherence_proved=False,
                  complete_independent_family_paid=False, arbitrary_data_paid=False,
                  new_Lean_declarations=False)
    payload = json.dumps(result, indent=2)+'\n'
    target = ROOT/'phase_locked_renewal_results.json'
    if write:
        target.write_text(payload)
    else:
        require(target.read_text() == payload, 'PLR9: fresh receipt replay')
    print(json.dumps(dict(dependency_pins=len(dependencies), exact_physical_checks=True,
                         independent_polynomial_checks=True, helical_reconstruction=True,
                         actual_phase_persistence_analytic=True,
                         complete_history_payment=False), indent=2), flush=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write', action='store_true')
    main(parser.parse_args().write)
