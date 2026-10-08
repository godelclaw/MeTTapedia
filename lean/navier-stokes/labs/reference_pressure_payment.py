#!/usr/bin/env python3
"""Complete triangular-reference pressure payment and a reached self return.

All Fourier outputs, both pressure legs, positive viscosity and the full
nonlinear deviation are retained. Exact identities support the analytic
all-amplitude reference payment and actual local-history argument in
README.md. They are not an invariant finite-mode flow, a payment of the
remaining self history or new Lean PDE certificates.
"""

import argparse
from fractions import Fraction as Q
import hashlib
import json
from math import factorial
from pathlib import Path
import sys

import sympy as s
import pressure_history_source as f
import cyclic_pressure_history as cy
import reference_stretching_control as rc
from reciprocal_pattern_cycles import mode, mean, inner, vector_add, vector_scale


def require(condition, label):
    if not condition:
        raise ArithmeticError(label)


def zero(expression, label):
    require(s.simplify(s.expand(expression)) == 0, label)


def original(a, b, c):
    return [f.add(mode((0, 1, 0), a), mode((0, 0, 1), b)),
            {}, mode((1, 0, 0), c)]


def pressure(u):
    result = f.tensor_pressure(f.tensor(u, u))
    f.equal(result, f.green(f.trace(f.matmul(f.jac(u), f.jac(u)))),
            'Independent tensor and derivative pressure retain every output')
    return result


def rhs(u, nu):
    p = pressure(u)
    return [f.add(f.scale(f.QQ_I(nu), f.lap(row)),
                  f.scale(-1, f.adv(u, row)), f.scale(-1, f.diff(p, j)))
            for j, row in enumerate(u)]


def quartic(u):
    square = f.dot(u, u)
    F = mean(f.mul(square, square))
    D = sum(mean(f.mul(f.diff(square, j), f.diff(square, j))) for j in range(3))
    M = sum(mean(f.mul(square, f.dot([f.diff(row, j) for row in u],
                                    [f.diff(row, j) for row in u]))) for j in range(3))
    return square, F, D, M-D/4


def physical_fixtures():
    records = []
    reference = original(Q(3, 2), Q(0), Q(-2, 3))
    changed = list(reference)
    changed[2] = f.add(changed[2], mode((1, 1, 0), Q(2, 5), True),
                       mode((2, -1, 0), Q(-1, 7)))
    cases = [(original(3, 0, 1), original(0, 1, 0), Q(1, 5000)),
             (reference, f.fixture(), Q(2, 7)),
             (changed, vector_add(f.fixture(), original(0, Q(3, 2), 0)), Q(1, 5)),
             (changed, vector_scale(-1, f.fixture()), Q(3, 7))]
    for U, w, nu in cases:
        u = vector_add(U, w)
        for v in (U, w, u):
            f.equal(rc.divergence(v), {}, 'Full real mean-zero incompressible field')
            require(all(f.ORIGIN not in row for row in v), 'The relative field has zero mean')
        pU, pw, pu = map(pressure, (U, w, u))
        f.equal(pU, {}, 'The complete triangular reference has zero pressure')
        pm = f.add(pu, f.scale(-1, pU), f.scale(-1, pw))
        direct = f.tensor_pressure([[f.add(f.mul(U[i], w[j]), f.mul(w[i], U[j]))
                                    for j in range(3)] for i in range(3)])
        f.equal(pm, direct, 'Both complete mixed pressure legs are retained')
        S = [f.adv(w, row) for row in U]
        f.equal(pm, f.scale(2, f.green(rc.divergence(S))),
                'Incompressibility puts both pressure derivatives on the reference')
        rc.equal_vectors(f.grad(pm), vector_scale(-2,
            vector_add(S, vector_scale(-1, rc.project(S)))),
            'Full mixed pressure is minus twice the gradient projection')
        require(inner(f.grad(pm), f.grad(pm)) <= 4*inner(S, S),
                'Every full pressure frequency satisfies the L2 contraction')
        cross = rc.linear(U, w)
        dt = vector_add(rhs(u, nu), vector_scale(-1, rhs(U, nu)))
        expected = vector_add([f.scale(f.QQ_I(nu), f.lap(row)) for row in w],
                              vector_add(rc.bilinear(w, w), cross))
        rc.equal_vectors(dt, expected, 'Exact unforced reconstruction retains nonlinear feedback')
        E = inner(w, w)
        Z = rc.gradient_norm_squared(w)
        strain2 = inner(w, S)
        require(2*inner(w, dt)+2*nu*Z == -2*strain2,
                'Complete relative energy pays the reference strain')
        square, F, D, G = quartic(w)
        weighted = [f.mul(square, row) for row in w]
        Ps = -inner(weighted, f.grad(pw))
        Pm = -inner(weighted, f.grad(pm))
        strain4 = inner(weighted, S)
        require(4*inner(weighted, dt)+nu*(3*D+4*G) == 4*Ps+4*Pm-4*strain4,
                'Full quartic identity retains transport, direction diffusion and both pressures')
        require(G >= 0, 'Direction diffusion remains regular at velocity zeros')
        # A separately supplied solenoidal force cannot be hidden in pressure.
        extra = original(0, Q(1, 3), 0)
        forced_dt = vector_add(dt, extra)
        rc.equal_vectors(vector_add(forced_dt, vector_scale(-1, expected)), extra,
                         'The exact compatibility defect exposes an independent fluid force')
        require(inner(extra, extra) == Q(1, 18) > 0,
                'This force has a nonzero solenoidal part')
        records.append(dict(nu=str(nu), full_energy=str(inner(u, u)),
            relative_energy=str(E), relative_F=str(F), relative_D=str(D),
            relative_G=str(G), self_pressure_work=str(Ps),
            mixed_pressure_work=str(Pm), reference_strain_work=str(strain4),
            mixed_pressure_modes=len(pm),
            mixed_gradient_squared=str(inner(f.grad(pm), f.grad(pm))),
            complete_velocity_tangent_modes=len(set().union(*rhs(u, nu)))))
    require(any(Q(row['mixed_gradient_squared']) > 0 for row in records),
            'The complete mixed-pressure fixture is nonvacuous')
    return records


def coefficient_jets(initial, nu, order):
    """Independent Taylor recurrence using the projected advection map."""
    jets = [initial]
    for n in range(order):
        source = [f.scale(nu, f.lap(row)) for row in jets[n]]
        for i in range(n+1):
            source = vector_add(source, rc.bilinear(jets[i], jets[n-i]))
        jets.append([f.scale(f.QQ_I(1)/f.QQ_I(n+1), row) for row in source])
    return jets


def pressure_coefficients(w, convert=mean):
    order = len(w)-1
    square = [f.add(*(f.dot(w[i], w[n-i]) for i in range(n+1)))
              for n in range(order+1)]
    cube = [[f.add(*(f.mul(square[i], w[n-i][j]) for i in range(n+1)))
             for j in range(3)] for n in range(order+1)]
    p = [f.tensor_pressure([[f.add(*(f.mul(w[i][j], w[n-i][k])
                                    for i in range(n+1))) for k in range(3)]
                            for j in range(3)]) for n in range(order+1)]
    return [-sum(convert(f.dot(cube[i], f.grad(p[n-i]))) for i in range(n+1))
            for n in range(order+1)]


def reached_self_return():
    c5 = Q(7, 85536)
    records = []
    cases = [((1, 1, 1), Q(0)), ((1, 1, 1), Q(2, 7)),
             ((2, 3, -1), Q(1, 5)), ((Q(-1, 4), Q(3, 5), 2), Q(3, 7)),
             ((0, 2, 3), Q(2, 7)), ((2, 0, 3), Q(2, 7)),
             ((2, 3, 0), Q(2, 7))]
    for amps, nu in cases:
        u, pu = cy.velocity_time_jets(original(*amps), nu, 5)
        U, pU = cy.velocity_time_jets(original(amps[0], 0, amps[2]), nu, 5)
        iu = coefficient_jets(original(*amps), f.QQ_I(nu), 5)
        iU = coefficient_jets(original(amps[0], 0, amps[2]), f.QQ_I(nu), 5)
        w = []
        for n in range(6):
            scale = Q(1, factorial(n))
            rc.equal_vectors(vector_scale(scale, u[n]), iu[n],
                             'Independent complete viscous recurrences agree')
            rc.equal_vectors(vector_scale(scale, U[n]), iU[n],
                             'The actual reference retains its own generated modes')
            w.append(vector_scale(scale, vector_add(u[n], vector_scale(-1, U[n]))))
        P = pressure_coefficients(w)
        a, b, c = map(Q, amps)
        require(P == [Q(0)]*5+[c5*a*a*b**6*c*c],
                'Entire first self-pressure law on actual original coupled histories')
        require(all(not p for p in pU), 'The full reference pressure is zero at every order')
        records.append(dict(amplitudes=list(map(str, amps)), nu=str(nu),
            self_pressure_coefficients=list(map(str, P)),
            full_deviation_modes=[len(set().union(*v)) for v in w],
            full_pressure_modes=list(map(len, pu))))
    # Viscosity is a formal variable; it cancels from the entire first law.
    ring = f.QQ_I.poly_ring('nu')
    nu = ring.gens[0]
    u = coefficient_jets(original(1, 1, 1), nu, 5)
    U = coefficient_jets(original(1, 0, 1), nu, 5)
    w = [vector_add(a, vector_scale(-1, b)) for a, b in zip(u, U)]
    def symbolic_mean(field):
        return s.expand(ring.to_sympy(ring.convert(field.get(f.ORIGIN, f.ZERO))))
    symbolic = pressure_coefficients(w, symbolic_mean)
    for n, value in enumerate(symbolic):
        zero(value-(s.Rational(7, 85536) if n == 5 else 0),
             'The complete formal-viscosity self-pressure coefficient is independent of nu')
    _, F0, D0, G0 = quartic(original(0, 1, 0))
    require((F0, D0, G0) == (Q(3, 8), Q(1, 2), Q(0)),
            'The actual original deviation keeps its full quartic diffusion')
    k = Q(8)
    full_gap = Q(4, 15)*c5*k**6-Q(3, 5)*k
    retained_gap = Q(4, 15)*c5*k**6-Q(2, 5)*k
    require(full_gap == Q(7384, 8019) > 0 and retained_gap == Q(101072, 40095) > 0,
            'The original cumulative self return beats even all available quartic loss')
    return dict(c5=str(c5), full_parameter_law='P_self=(7/85536)A²B^6C² t^5+O(t^6)',
        formal_viscosity_coefficients=list(map(str, symbolic)), fixtures=records,
        original_quartic=str(F0), original_radial_diffusion=str(D0),
        original_direction_diffusion=str(G0), scaled_clock='tau=8mu^(1/5), mu=nu/lambda',
        full_loss_cumulative_gap=str(full_gap), retained_loss_cumulative_gap=str(retained_gap),
        scope='Exact coefficients and gaps support an analytic uniform local PDE transfer at positive viscosity; no indefinitely renewed cascade or zero full-parent-stock claim')


def scalar_payment():
    a, c, nu, t, S6, K = s.symbols('a c nu t S6 K', positive=True)
    e = s.exp(-nu*t)
    g = (a+c)*e+a*c/nu*e*(1-e)
    G = (a+c)*(1-e)/nu+a*c*(1-e)**2/(2*nu**2)
    zero(s.diff(G, t)-g, 'The complete stochastic gradient action is priced from the original parents')
    E = K*s.exp(2*G-2*nu*t)
    zero(s.diff(E, t)-(2*g-2*nu)*E, 'Relative energy includes positive strain and viscous loss')
    rho = s.exp(-s.Rational(8, 5)*G)
    zero(s.diff(rho, t)+s.Rational(8, 5)*g*rho,
         'The same original reference clock pays strain on every segment')
    x = s.symbols('x', nonnegative=True)
    gap = (x-1)**2*(3*x**6+6*x**5+9*x**4+12*x**3+15*x**2+10*x+5)
    zero(3*x**8-8*x**3+5-gap, 'The complete mixed-pressure Young gap is nonnegative')
    require(3**3 < 2**5, 'Sharp Young constant5*3^(3/5) is below10')
    g0, Ebar = s.symbols('g0 Ebar', positive=True)
    b1 = 4*S6**s.Rational(6, 5)*nu**(-s.Rational(3, 5))*g0**s.Rational(8, 5)*Ebar**s.Rational(4, 5)
    b2 = s.Rational(16, 5)*g0*Ebar**s.Rational(5, 4)
    V1 = s.Rational(5, 4)*S6**s.Rational(6, 5)*nu**(-s.Rational(8, 5))*g0**s.Rational(8, 5)*Ebar**s.Rational(4, 5)*s.exp(-16*nu*t/5)
    V2 = s.Rational(32, 35)*g0*Ebar**s.Rational(5, 4)/nu*s.exp(-7*nu*t/2)
    zero(s.diff(V1+V2, t)+b1*s.exp(-16*nu*t/5)+b2*s.exp(-7*nu*t/2),
         'One finite original tail pays all reference pressure and strain work')
    F, Ps, D, Gdir, B1, B2 = s.symbols('F Ps D Gdir B1 B2', nonnegative=True)
    weight = (1+F)**(-s.Rational(3, 5))
    after_young = s.Rational(2, 5)*weight*(4*Ps-2*nu*D-4*nu*Gdir
        +4*g*F+B1*F**s.Rational(3, 5)+B2*F**s.Rational(3, 8))
    own = weight*(s.Rational(8, 5)*Ps-s.Rational(4, 5)*nu*D-s.Rational(8, 5)*nu*Gdir)
    zero(after_young-own-s.Rational(8, 5)*g*weight*F
         -s.Rational(2, 5)*weight*(B1*F**s.Rational(3, 5)+B2*F**s.Rational(3, 8)),
         'The remaining self-pressure consumer retains direction diffusion')
    zero(s.Rational(3, 8)*s.Rational(8, 5)-s.Rational(3, 5),
         'Bellman weight exactly pays the mixed pressure receiver power')
    A, B = s.symbols('A B', nonnegative=True)
    zero(8*(A**4+B**4)-(A+B)**4-(A-B)**2*(7*A*A+10*A*B+7*B*B),
         'Reconstruction controls the actual full-fluid quartic')
    return dict(reference_gradient='g=e^-nu t[|A|+|C|+(|AC|/nu)(1-e^-nu t)]',
        original_action='G0=(|A|+|C|)/nu+|AC|/(2nu²)',
        relative_energy_cap='Ebar=min((B²/2)exp(2G0),2A²+B²+2C²); Ew(t)<=Ebar exp(-2nu t)',
        discount='rho=exp[-(8/5) integral_0^t g], rho>=exp[-8G0/5]>0',
        original_parent_price='V0=(5/4)S6^(6/5)nu^(-8/5)g0^(8/5)Ebar^(4/5)+(32/(35nu))g0 Ebar^(5/4), g0=|A|+|C|+|AC|/nu',
        exact_observer='W=(1+||w||4^4)^(2/5)',
        paid_comparison='(rho W+V_parent)prime<=rho (1+F)^(-3/5)[8P_self/5-4nu D/5-8nu Gdir/5]',
        scope='Analytic original reference payment at all finite A,B,C,nu>0; the full self-pressure history remains open')


def main(args):
    report = dict(physical=physical_fixtures(), scalar_payment=scalar_payment(),
                  reached_self_return=reached_self_return(),
                  scope='Exact complete Fourier and scalar checks; reference stochastic/PDE payment and actual reached return are analytic, not new Lean PDE theorems or complete family closure')
    root = Path(__file__).resolve().parent
    report['source_sha256'] = hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
    report['dependencies_sha256'] = dict(sorted((path.name, hashlib.sha256(path.read_bytes()).hexdigest())
        for module in tuple(sys.modules.values()) if (name := getattr(module, '__file__', None))
        and (path := Path(name).resolve()).parent == root and path != Path(__file__).resolve()))
    args.out.write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps(dict(status='All complete reference pressure checks passed',
        physical_fixtures=len(report['physical']),
        original_history_fixtures=len(report['reached_self_return']['fixtures']),
        first_self_pressure=report['reached_self_return']['full_parameter_law'],
        full_loss_gap=report['reached_self_return']['full_loss_cumulative_gap'],
        source_sha256=report['source_sha256']), indent=2), flush=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--out', type=Path, default=Path(__file__).with_name('reference_pressure_payment_results.json'))
    main(parser.parse_args())
