#!/usr/bin/env python3
"""A signed relative Bernoulli stock on complete unforced NS histories.

Exact Fourier checks retain both pressure legs, every convolution output,
heat defects and the complete triangular reference. The local PDE payment
and stochastic interpretation in README.md are analytic, not new Lean
certificates or an arbitrary-horizon family regularity proof.
"""

import argparse
from fractions import Fraction as Q
import hashlib
import json
from math import factorial
from pathlib import Path
import sys

import sympy as s
import relative_pressure_stock as old
from reciprocal_pattern_cycles import inner, mean, mode, vector_add, vector_scale

r, f, rc, cy = old.r, old.f, old.rc, old.cy
require, zero = r.require, r.zero


def pair(a, b):
    """Exact zero Fourier coefficient, without forming unused nonzero outputs."""
    return sum((value*b.get(tuple(-q for q in k), f.ZERO)
                for k, value in a.items()), f.ZERO)


def variation(w, tangent):
    p, square = r.pressure(w), f.dot(w, w)
    dp = old.pressure_variation(w, tangent)
    ds = f.scale(2, f.dot(w, tangent))
    dF = 2*mean(f.mul(square, ds))
    dM = mean(f.add(f.mul(square, dp), f.mul(p, ds)))
    dV = 2*mean(f.mul(p, dp))
    return (dF, dM, dV), dp, ds


def joint(row):
    return row[0]+3*row[1]+3*row[2]


def physical_fixtures():
    U = r.original(Q(3, 2), 0, Q(-2, 3))
    U[2] = f.add(U[2], mode((1, 1, 0), Q(2, 5), True),
                 mode((2, -1, 0), Q(-1, 7)))
    cases = [(U, f.fixture(), Q(2, 7)),
             (U, vector_add(f.fixture(), r.original(0, Q(3, 2), 0)), Q(1, 5)),
             (r.original(3, 0, 1), vector_scale(-1, f.fixture()), Q(3, 7))]
    records = []
    for U, w, nu in cases:
        for v in (U, w):
            f.equal(rc.divergence(v), {}, 'Complete incompressible relative/reference fields')
        p = r.pressure(w)
        square, F, D, Gdir = r.quartic(w)
        V, M = mean(f.mul(p, p)), mean(f.mul(square, p))
        b = f.add(p, f.scale(Q(1, 2), square))
        J = F+3*M+3*V
        density = f.add(f.mul(square, square), f.scale(3, f.mul(square, p)),
                        f.scale(3, f.mul(p, p)))
        f.equal(density, f.add(f.scale(Q(1, 4), f.mul(square, square)),
                              f.scale(3, f.mul(b, b))),
                'The joint density is a positive completed square pointwise')
        require(J >= F/4 and V <= F and Gdir >= 0,
                'Universal coercivity retains full radial and direction diffusion')
        heat = [f.scale(nu, f.lap(row)) for row in w]
        nonlinear, coupling = rc.bilinear(w, w), rc.linear(U, w)
        dt = vector_add(heat, vector_add(nonlinear, coupling))
        rc.equal_vectors(dt, vector_add(r.rhs(vector_add(U, w), nu),
                         vector_scale(-1, r.rhs(U, nu))),
                         'The entire tangent reconstructs actual unforced NS')
        H, dpH, dsH = variation(w, heat)
        N, dpN, dsN = variation(w, nonlinear)
        L, dpL, dsL = variation(w, coupling)
        full, dp, ds = variation(w, dt)
        require(full == tuple(H[i]+N[i]+L[i] for i in range(3)),
                'All stock variations compose with no missing source')
        gradient_tensor = [[f.add(*(f.mul(f.diff(w[i], j), f.diff(w[k], j))
                                   for j in range(3))) for k in range(3)] for i in range(3)]
        Tgrad = f.tensor_pressure(gradient_tensor)
        gradient_square = f.add(*(f.mul(entry, entry) for row in f.jac(w) for entry in row))
        gradps = inner(f.grad(p), f.grad(square))
        require(H[1] == -2*nu*(gradps+mean(f.mul(square, Tgrad))
                               +mean(f.mul(p, gradient_square))),
                'The signed correlation keeps every heat cross term')
        bH = f.add(dpH, f.scale(Q(1, 2), dsH))
        f.equal(bH, f.scale(nu, f.add(f.lap(b), f.scale(-1, gradient_square),
                                     f.scale(-2, Tgrad))),
                'Relative Bernoulli heat includes its signed tensor defect')
        bN = f.add(dpN, f.scale(Q(1, 2), dsN))
        f.equal(f.add(bN, f.adv(w, b)), dpN,
                'Intrinsic Bernoulli material evolution retains the full pressure derivative')
        Ps = -inner([f.mul(square, row) for row in w], f.grad(p))
        require(joint(N) == Ps+6*mean(f.mul(b, dpN)),
                'The complete intrinsic stock retains its signed Bernoulli pressure bill')
        heat_defect = mean(f.mul(b, f.add(gradient_square, f.scale(2, Tgrad))))
        require(joint(H) == -nu*(Q(3, 4)*D+Gdir
                      +6*inner(f.grad(b), f.grad(b))+6*heat_defect),
                'Full heat is not replaced by a favorable sign')
        S = [f.adv(w, row) for row in U]
        h = vector_add(S, vector_scale(-2, vector_add(S, vector_scale(-1, rc.project(S)))))
        C = f.add(f.adv(U, p), f.scale(-1,
            f.tensor_pressure([[f.adv(U, row) for row in rows]
                                for rows in f.tensor(w, w)])))
        R = f.add(C, f.scale(-1, old.pressure_cross(w, h)))
        f.equal(f.add(dpL, f.adv(U, p)), R,
                'Both pressure legs and the nonlocal transport commutator remain')
        require(L[1] == mean(f.mul(square, R))-2*mean(f.mul(p, f.dot(w, h))),
                'Transport cancels only in the complete mixed pressure-speed variation')
        full_b = f.add(dp, f.scale(Q(1, 2), ds))
        scalar_source = f.add(dpN, f.scale(-nu, gradient_square),
                            f.scale(-2*nu, Tgrad), R, f.scale(-1, f.dot(w, h)))
        f.equal(f.add(full_b, f.adv(vector_add(U, w), b), f.scale(-nu, f.lap(b))),
                scalar_source,
                'The scalar generator uses the actual fluid drift and viscosity')
        records.append(dict(nu=str(nu), F=str(F), M=str(M), V=str(V), J=str(J),
            heat_variation=list(map(str, H)), intrinsic_variation=list(map(str, N)),
            complete_parent_variation=list(map(str, L)),
            full_joint_variation=str(joint(full)), signed_heat_defect=str(heat_defect),
            commutator_squared=str(mean(f.mul(C, C))),
            full_tangent_modes=len(set().union(*dt))))
    require(any(Q(row['commutator_squared']) > 0 for row in records),
            'The complete parent commutator is nonvacuous')
    _, F0, D0, _ = r.quartic(r.original(0, 1, 0))
    H0, _, _ = variation(r.original(0, 1, 0),
                         [f.lap(row) for row in r.original(0, 1, 0)])
    require(F0 == Q(3, 8) and joint(H0)+D0 == -1,
            'The entire intrinsic diffusion starts with a strict original margin')
    return records


def reached(w, convert=None):
    order = len(w)-1
    if convert is None:
        convert = lambda value: Q(int(value.x.numerator), int(value.x.denominator))
    square = [f.add(*(f.dot(w[i], w[n-i]) for i in range(n+1))) for n in range(order+1)]
    p = [f.tensor_pressure([[f.add(*(f.mul(w[i][j], w[n-i][k]) for i in range(n+1)))
                            for k in range(3)] for j in range(3)]) for n in range(order+1)]
    N = [[f.add(*(rc.bilinear(w[i], w[n-i])[j] for i in range(n+1)))
          for j in range(3)] for n in range(order+1)]
    dpN = [f.add(*(old.pressure_cross(w[i], N[n-i]) for i in range(n+1))) for n in range(order+1)]
    dsN = [f.scale(2, f.add(*(f.dot(w[i], N[n-i]) for i in range(n+1)))) for n in range(order+1)]
    M = [sum(convert(pair(square[i], p[n-i])) for i in range(n+1)) for n in range(order+1)]
    dM = [sum(convert(pair(square[i], dpN[n-i])+pair(p[i], dsN[n-i]))
              for i in range(n+1)) for n in range(order+1)]
    dV = [2*sum(convert(pair(p[i], dpN[n-i])) for i in range(n+1)) for n in range(order+1)]
    dF = [2*sum(convert(pair(square[i], dsN[n-i])) for i in range(n+1)) for n in range(order+1)]
    dJ = [dF[i]+3*dM[i]+3*dV[i] for i in range(order+1)]
    return M, dM, dV, dF, dJ


def original_histories():
    records = []
    cM, cMN, cJ = Q(-5, 3456), Q(-35, 114048), Q(-607, 5645376)
    cases = [((1, 1, 1), Q(0)), ((1, 1, 1), Q(2, 7)),
             ((2, 3, -1), Q(1, 5)), ((Q(-1, 4), Q(3, 5), 2), Q(3, 7)),
             ((0, 2, 3), Q(2, 7)), ((2, 0, 3), Q(2, 7)),
             ((2, 3, 0), Q(2, 7))]
    for amps, nu in cases:
        order = 7 if amps == (1, 1, 1) and nu == 0 else 5
        u, _ = cy.velocity_time_jets(r.original(*amps), nu, order)
        U, pU = cy.velocity_time_jets(r.original(amps[0], 0, amps[2]), nu, order)
        iu = r.coefficient_jets(r.original(*amps), f.QQ_I(nu), order)
        iU = r.coefficient_jets(r.original(amps[0], 0, amps[2]), f.QQ_I(nu), order)
        w = []
        for n in range(order+1):
            factor = Q(1, factorial(n))
            rc.equal_vectors(vector_scale(factor, u[n]), iu[n],
                             'Independent full NS derivative recurrences agree')
            rc.equal_vectors(vector_scale(factor, U[n]), iU[n],
                             'The entire reference evolves rather than being reset')
            w.append(vector_scale(factor, vector_add(u[n], vector_scale(-1, U[n]))))
        M, dM, dV, dF, dJ = reached(w)
        a, b, c = map(Q, amps)
        law4, law6 = a*a*b**4*c*c, a*a*b**6*c*c
        require(M[:6] == [Q(0)]*4+[cM*law4, -8*nu*cM*law4],
                'Signed pressure-speed correlation has its complete parameter law')
        require(dM[:6] == [Q(0)]*5+[cMN*law6] and dJ[:6] == [Q(0)]*5+[cJ*law6],
                'The positive joint stock depletes at its first reached intrinsic return')
        require(dV[:6] == [Q(0)]*5+[Q(5485, 33872256)*law6]
                and dF[:6] == [Q(0)]*5+[Q(11088, 33872256)*law6],
                'The preceding complete intrinsic return laws remain unchanged')
        if order == 7:
            next_unit = dJ
        require(all(not row for row in pU), 'The complete triangular reference has zero pressure')
        records.append(dict(amplitudes=list(map(str, amps)), nu=str(nu),
            signed_correlation=list(map(str, M)), intrinsic_correlation=list(map(str, dM)),
            intrinsic_joint_stock=list(map(str, dJ)),
            full_relative_modes=[len(set().union(*row)) for row in w]))
    ring = f.QQ_I.poly_ring('nu')
    nu = ring.gens[0]
    u = r.coefficient_jets(r.original(1, 1, 1), nu, 7)
    U = r.coefficient_jets(r.original(1, 0, 1), nu, 7)
    w = [vector_add(a, vector_scale(-1, b)) for a, b in zip(u, U)]
    M, dM, dV, dF, dJ = reached(w, lambda value: s.expand(ring.to_sympy(ring.convert(value))))
    snu = ring.to_sympy(nu)
    for n in range(6):
        zero(M[n]-(s.Rational(-5, 3456) if n == 4 else
                   5*snu/432 if n == 5 else 0), 'Formal viscosity remains in the signed correlation')
        zero(dM[n]-(s.Rational(-35, 114048) if n == 5 else 0),
             'The entire first correlation return is viscosity independent')
        zero(dJ[n]-(s.Rational(-607, 5645376) if n == 5 else 0),
             'The intrinsic sign includes all formal-viscosity terms')
    coefficients = (Q(102688876189, 1008292380480000), Q(908873, 89422755840),
                    Q(2765624207, 32265356175360))
    require(all(a > 0 for a in coefficients), 'The next inviscid coefficients compete with depletion')
    require(next_unit[6] == 0 and next_unit[7] == sum(coefficients),
            'Independent full seventh jets retain the complete next unit return')
    zero(dJ[6]-s.Rational(125, 58806)*snu,
         'The sixth return retains its full signed viscosity term')
    zero(dJ[7]-sum(s.Rational(v.numerator, v.denominator) for v in coefficients)
         +s.Rational(49873, 3136320)*snu**2,
         'The complete seventh return retains both inviscid and viscous contributions')
    next_fixtures = []
    for amps in ((2, 1, 1), (1, 2, 1), (1, 1, 2)):
        u = r.coefficient_jets(r.original(*amps), f.QQ_I.zero, 7)
        U = r.coefficient_jets(r.original(amps[0], 0, amps[2]), f.QQ_I.zero, 7)
        w = [vector_add(a, vector_scale(-1, b)) for a, b in zip(u, U)]
        *_, d = reached(w)
        a, b, c = map(Q, amps)
        require(d[:7] == [Q(0)]*5+[cJ*a*a*b**6*c*c, Q(0)]
                and d[7] == a*a*b**6*c*c*sum(v*x*x for v, x in zip(coefficients, (a, b, c))),
                'Weighted degree and complete ratio checks determine the seventh family law')
        next_fixtures.append(dict(amplitudes=list(amps), intrinsic_joint=list(map(str, d)),
                                   full_relative_modes=[len(set().union(*row)) for row in w]))
    return dict(fixtures=records, formal_viscosity_correlation=list(map(str, M)),
        formal_viscosity_intrinsic=list(map(str, dJ)),
        first_law='DJ[N]=-607 A²B^6C² t^5/5645376+O(t^6)',
        next_inviscid_coefficients=list(map(str, coefficients)),
        next_history_fixtures=next_fixtures,
        next_law='A²B^6C²[-607t^5/5645376+125nu t^6/58806+(dA A²+dB B²+dC C²-49873nu²/3136320)t^7]+O(t^8)',
        next_scope='Positive coefficients alone do not prove an actual later sign reversal or unpaid renewal',
        scope='Complete coefficients; the uniform actual first-window argument is analytic, not a finite-jet global theorem')


def scalar_price():
    speed, pressure = s.symbols('speed pressure', real=True)
    zero(speed**2+3*speed*pressure+3*pressure**2
         -speed**2/4-3*(pressure+speed/2)**2,
         'The signed correlation has a universal pointwise positive completion')
    C4, g, gW, F = s.symbols('C4 g gW F', nonnegative=True)
    CM, CP = 8+8*C4, 12+8*C4
    zero((4*gW+4*(1+2*C4)*g)*F
         -(CM*gW*F-4*(1+2*C4)*(gW-g)*F),
         'The entire mixed-correlation source has an original Wiener price')
    delta = s.Rational(1, 4)
    q = s.Rational(2, 5)/delta*(4*g+3*(CM+CP)*gW)
    nu, t, S6, g0, Ebar = s.symbols('nu t S6 g0 Ebar', positive=True)
    K1 = s.Rational(5, 4)*S6**s.Rational(6, 5)*nu**(-s.Rational(8, 5))*g0**s.Rational(8, 5)*Ebar**s.Rational(4, 5)
    K2 = s.Rational(32, 35)*g0*Ebar**s.Rational(5, 4)/nu
    tail = delta**(-s.Rational(3, 5))*K1*s.exp(-16*nu*t/5) \
        +delta**(-s.Rational(3, 8))*K2*s.exp(-7*nu*t/2)
    source = delta**(-s.Rational(3, 5))*4*S6**s.Rational(6, 5)*nu**(-s.Rational(3, 5))*g0**s.Rational(8, 5)*Ebar**s.Rational(4, 5)*s.exp(-16*nu*t/5) \
        +delta**(-s.Rational(3, 8))*s.Rational(16, 5)*g0*Ebar**s.Rational(5, 4)*s.exp(-7*nu*t/2)
    zero(s.diff(tail, t)+source, 'The complete old mixed-pressure price is spent only once')
    return dict(coercivity='J=F/4+3mean(p+|w|²/2)²>=F/4',
        complete_parent_correlation_price='|DM[L_Uw]|<=(8+8C4)gW F',
        discount_rate=str(q), original_tail='4^(3/5)K1e^-16nu t/5+4^(3/8)K2e^-7nu t/2',
        intrinsic_cost='i=(2/5)(1+J)^(-3/5){DJ[nuDelta w+N(w)]+nu D}',
        first_window='0<=t<=tau0/max(|A|,|B|,|C|,nu); uniform analytic local tau0>0',
        complete_first_window_margin='DJ[nuDelta w+N]+nu D<=-nu B^4/2-607 A²B^6C²t^5/11290752',
        paid_comparison='(rho(1+J)^(2/5)+V_parent)prime<=rho i',
        scope='One original reserve pays the complete first window at each independent finite amplitude; later common-prefix allowance remains open')


def main(args):
    report = dict(physical_fixtures=physical_fixtures(), scalar_price=scalar_price(),
                  original_histories=original_histories(),
                  scope='Exact complete Fourier/scalar checks support analytic PDE and stochastic statements; no new Lean PDE certificate or arbitrary-horizon family payment')
    root = Path(__file__).resolve().parent
    report['source_sha256'] = hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
    report['dependencies_sha256'] = dict(sorted((path.name, hashlib.sha256(path.read_bytes()).hexdigest())
        for module in tuple(sys.modules.values()) if (name := getattr(module, '__file__', None))
        and (path := Path(name).resolve()).parent == root and path != Path(__file__).resolve()))
    args.out.write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps(dict(status='All signed relative Bernoulli stock checks passed',
        physical_fixtures=len(report['physical_fixtures']),
        original_history_fixtures=len(report['original_histories']['fixtures']),
        first_intrinsic_coefficient='-607/5645376',
        source_sha256=report['source_sha256']), indent=2), flush=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--out', type=Path, default=Path(__file__).with_name('signed_pressure_speed_results.json'))
    main(parser.parse_args())
