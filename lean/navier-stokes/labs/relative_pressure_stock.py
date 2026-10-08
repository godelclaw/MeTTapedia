#!/usr/bin/env python3
"""Canonical relative-pressure stock: complete parent price and reached defect.

Complete rational Fourier identities retain viscosity, both reference
coupling legs and every generated output. Actual-history coefficients
support the analytic positive-viscosity argument in README.md. They do
not certify a global PDE payment or a new Lean theorem.
"""

import argparse
from fractions import Fraction as Q
import hashlib
import itertools
import json
from math import factorial
from pathlib import Path
import sys

import sympy as s
import reference_pressure_payment as r
from reciprocal_pattern_cycles import inner, mean, mode, vector_add, vector_scale

f, rc, cy = r.f, r.rc, r.cy
require, zero = r.require, r.zero


def pressure_cross(u, v):
    return f.tensor_pressure([[f.add(f.mul(u[i], v[j]), f.mul(v[i], u[j]))
                               for j in range(3)] for i in range(3)])


def pressure_variation(w, v):
    direct = pressure_cross(w, v)
    independent = f.green(f.trace(f.matmul(f.jac(w), f.jac(v))))
    independent = f.scale(2, independent)
    f.equal(direct, independent, 'Full tensor and divergence pressure variations agree')
    return direct


def stock_variation(w, v):
    p = r.pressure(w)
    square = f.dot(w, w)
    return 4*inner([f.mul(square, row) for row in w], v), \
        2*mean(f.mul(p, pressure_variation(w, v)))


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
            f.equal(rc.divergence(v), {}, 'Complete reference and relative fields are incompressible')
            require(all(f.ORIGIN not in row for row in v), 'The fields have zero mean')
        p = r.pressure(w)
        _, F, D, G = r.quartic(w)
        V = mean(f.mul(p, p))
        require(0 <= V <= F and G >= 0, 'Pressure contraction and regular direction diffusion')
        H = [f.scale(f.QQ_I(nu), f.lap(row)) for row in w]
        N = rc.bilinear(w, w)
        L = rc.linear(U, w)
        direct_N = [f.add(f.scale(-1, f.adv(w, row)),
                          f.scale(-1, f.diff(p, j))) for j, row in enumerate(w)]
        rc.equal_vectors(N, direct_N, 'Full intrinsic source retains canonical pressure')
        dt = vector_add(H, vector_add(N, L))
        rc.equal_vectors(dt, vector_add(r.rhs(vector_add(U, w), nu),
                                       vector_scale(-1, r.rhs(U, nu))),
                         'The relative source is the literal difference of full NS equations')
        for tangent in (H, N, L, dt):
            f.equal(rc.divergence(tangent), {}, 'Each complete tangent is solenoidal')
        dFh, dVh = stock_variation(w, H)
        dFn, dVn = stock_variation(w, N)
        dFl, dVl = stock_variation(w, L)
        dF, dV = stock_variation(w, dt)
        require((dF, dV) == (dFh+dFn+dFl, dVh+dVn+dVl),
                'All intrinsic, viscous and reference variations compose without omission')
        require(dFh == -nu*(3*D+4*G), 'The full quartic heat contribution is retained')
        grad_tensor = [[f.add(*(f.mul(f.diff(w[i], j), f.diff(w[k], j))
                                  for j in range(3))) for k in range(3)] for i in range(3)]
        Tgrad = f.tensor_pressure(grad_tensor)
        heat_pressure = f.scale(f.QQ_I(nu), f.add(f.lap(p), f.scale(-2, Tgrad)))
        f.equal(pressure_variation(w, H), heat_pressure,
                'Pressure diffusion retains its full gradient-tensor defect')
        gradp2 = inner(f.grad(p), f.grad(p))
        require(dVh == -2*nu*gradp2-4*nu*mean(f.mul(p, Tgrad)),
                'No favorable sign is assumed for the pressure heat defect')
        pm = f.add(r.pressure(vector_add(U, w)),
                   f.scale(-1, r.pressure(U)), f.scale(-1, p))
        S = [f.adv(w, row) for row in U]
        h = vector_add(S, f.grad(pm))
        rc.equal_vectors(h, vector_add(S, vector_scale(-2,
            vector_add(S, vector_scale(-1, rc.project(S))))),
            'The full coupling keeps both mixed-pressure legs')
        rc.equal_vectors(L, vector_scale(-1,
            vector_add([f.adv(U, row) for row in w], h)),
            'Reference advection and pressure strain give the literal coupling')
        C = f.add(f.adv(U, p), f.scale(-1,
            f.tensor_pressure([[f.adv(U, row) for row in rows]
                               for rows in f.tensor(w, w)])))
        dpl = pressure_variation(w, L)
        f.equal(f.add(dpl, f.adv(U, p)),
                f.add(C, f.scale(-1, pressure_cross(w, h))),
                'The nonlocal pressure-transport commutator is retained exactly')
        require(dVl == 2*mean(f.mul(p, f.add(C, f.scale(-1, pressure_cross(w, h))))),
                'Divergence-free transport cancels only after the complete variance pairing')
        square = f.dot(w, w)
        weighted = [f.mul(square, row) for row in w]
        Ps, Pm, S4 = -inner(weighted, f.grad(p)), -inner(weighted, f.grad(pm)), inner(weighted, S)
        require(dFn == 4*Ps and dFl == 4*Pm-4*S4,
                'Both quartic pressure sources and reference strain are kept')
        records.append(dict(nu=str(nu), quartic=str(F), canonical_pressure_variance=str(V),
            radial_diffusion=str(D), direction_diffusion=str(G),
            heat_quartic_variation=str(dFh), heat_pressure_variation=str(dVh),
            intrinsic_quartic_variation=str(dFn), intrinsic_pressure_variation=str(dVn),
            reference_quartic_variation=str(dFl), reference_pressure_variation=str(dVl),
            commutator_squared=str(mean(f.mul(C, C))),
            full_tangent_modes=len(set().union(*dt))))
    require(any(Q(row['commutator_squared']) > 0 for row in records),
            'The complete pressure commutator test is nonvacuous')
    return records


def multiplier_checks():
    """Exact fixtures accompany the universal Fourier estimate in README.md."""
    def norm2(v):
        return sum(Q(x)**2 for x in v)

    def multiplier(v):
        d = norm2(v)
        return [[-Q(a)*Q(b)/d if d else Q(0) for b in v] for a in v]

    cases = [((1, 2, 0), (2, -1, 3), (-2, 1, 1)),
             ((0, 3, 1), (2, -2, 1), (1, 1, -3)),
             ((2, -1, 1), (-2, 1, -1), (1, 1, -1)),
             ((1, 0, 0), (0, 0, 0), (0, 2, 3)),
             ((0, 0, 0), (2, -1, 1), (1, 2, 3))]
    records = []
    for k, q, a in cases:
        require(sum(x*y for x, y in zip(k, a)) == 0, 'The advector mode is transverse')
        n = tuple(x+y for x, y in zip(k, q))
        Mn, Mq = multiplier(n), multiplier(q)
        difference = sum((Mn[i][j]-Mq[i][j])**2 for i, j in itertools.product(range(3), repeat=2))
        aq = sum(x*y for x, y in zip(a, q))
        an = sum(x*y for x, y in zip(a, n))
        require(aq == an, 'Incompressibility removes the large advected frequency')
        require(aq*aq*difference <= 16*norm2(k)*norm2(a),
                'The commutator costs only the reference gradient frequency')
        if n == f.ORIGIN or q == f.ORIGIN:
            require(aq == 0, 'Zero pressure frequencies do not create an endpoint defect')
        for v, M in ((n, Mn), (q, Mq)):
            require(sum(x*x for row in M for x in row) == (1 if v != f.ORIGIN else 0),
                    'The canonical tensor-pressure multiplier has norm one')
        records.append(dict(reference_mode=list(k), input_mode=list(q),
                            commutator_square=str(aq*aq*difference)))
    z = s.symbols('z', real=True)
    zero(4*(1-z)-2*(1-z*z)-2*(1-z)**2,
         'Rank-one projector differences are bounded by unit-vector differences')
    return records


def reached_coefficients(w, convert=mean):
    order = len(w)-1
    p = [f.tensor_pressure([[f.add(*(f.mul(w[i][j], w[n-i][k])
                                    for i in range(n+1))) for k in range(3)]
                            for j in range(3)]) for n in range(order+1)]
    N = [[f.add(*(rc.bilinear(w[i], w[n-i])[j] for i in range(n+1)))
          for j in range(3)] for n in range(order+1)]
    dpN = [f.add(*(pressure_cross(w[i], N[n-i]) for i in range(n+1)))
           for n in range(order+1)]
    variance = [sum(convert(f.mul(p[i], p[n-i])) for i in range(n+1))
                for n in range(order+1)]
    intrinsic = [2*sum(convert(f.mul(p[i], dpN[n-i])) for i in range(n+1))
                 for n in range(order+1)]
    return variance, intrinsic, [4*x for x in r.pressure_coefficients(w, convert)]


def original_histories():
    cV, cN, cF = Q(1, 10368), Q(5485, 33872256), Q(11088, 33872256)
    records = []
    cases = [((1, 1, 1), Q(0)), ((1, 1, 1), Q(2, 7)),
             ((2, 3, -1), Q(1, 5)), ((Q(-1, 4), Q(3, 5), 2), Q(3, 7)),
             ((0, 2, 3), Q(2, 7)), ((2, 0, 3), Q(2, 7)),
             ((2, 3, 0), Q(2, 7))]
    for amps, nu in cases:
        u, _ = cy.velocity_time_jets(r.original(*amps), nu, 5)
        U, pU = cy.velocity_time_jets(r.original(amps[0], 0, amps[2]), nu, 5)
        iu = r.coefficient_jets(r.original(*amps), f.QQ_I(nu), 5)
        iU = r.coefficient_jets(r.original(amps[0], 0, amps[2]), f.QQ_I(nu), 5)
        w = []
        for n in range(6):
            factor = Q(1, factorial(n))
            rc.equal_vectors(vector_scale(factor, u[n]), iu[n],
                             'Independent full NS Taylor recurrences agree')
            rc.equal_vectors(vector_scale(factor, U[n]), iU[n],
                             'Independent complete reference Taylor recurrences agree')
            w.append(vector_scale(factor, vector_add(u[n], vector_scale(-1, U[n]))))
        V, dVn, dFn = reached_coefficients(w)
        a, b, c = map(Q, amps)
        lawV, lawN = a*a*b**4*c*c, a*a*b**6*c*c
        require(V == [Q(0)]*4+[cV*lawV, -8*nu*cV*lawV],
                'The actual complete pressure variance obeys its full parameter law')
        require(dVn == [Q(0)]*5+[cN*lawN] and dFn == [Q(0)]*5+[cF*lawN],
                'Intrinsic pressure and quartic variations retain the reached self return')
        require(all(not p for p in pU), 'The reference keeps zero canonical pressure')
        records.append(dict(amplitudes=list(map(str, amps)), nu=str(nu),
            pressure_variance_coefficients=list(map(str, V)),
            intrinsic_pressure_variation_coefficients=list(map(str, dVn)),
            intrinsic_quartic_variation_coefficients=list(map(str, dFn)),
            full_deviation_modes=[len(set().union(*v)) for v in w]))
    ring = f.QQ_I.poly_ring('nu')
    nu = ring.gens[0]
    u = r.coefficient_jets(r.original(1, 1, 1), nu, 5)
    U = r.coefficient_jets(r.original(1, 0, 1), nu, 5)
    w = [vector_add(a, vector_scale(-1, b)) for a, b in zip(u, U)]

    def symbolic_mean(field):
        return s.expand(ring.to_sympy(ring.convert(field.get(f.ORIGIN, f.ZERO))))

    V, dVn, dFn = reached_coefficients(w, symbolic_mean)
    symbolic_nu = ring.to_sympy(nu)
    for n in range(6):
        zero(V[n]-(s.Rational(1, 10368) if n == 4 else
                    -symbolic_nu/1296 if n == 5 else 0),
             'Formal viscosity is retained in the actual variance law')
        zero(dVn[n]-(s.Rational(5485, 33872256) if n == 5 else 0),
             'The complete intrinsic variance return is independent of viscosity')
        zero(dFn[n]-(s.Rational(11088, 33872256) if n == 5 else 0),
             'The complete intrinsic quartic return is independent of viscosity')
    cancelling = cF/cN
    require(cancelling == Q(11088, 5485) > 2, 'Cancellation exceeds the uniform coercivity range')
    cmin = cF-cN
    gap = cmin*10**6/15-Q(6)
    require(gap == Q(7982803, 1587762) > 0,
            'Every fixed coercive correction retains a positive full-viscosity history margin')
    return dict(fixtures=records, variance_law='V=A²B^4C²[t^4/10368-nu t^5/1296]+O(t^6)',
        intrinsic_pressure_law='DV[N(w)]=(5485/33872256)A²B^6C² t^5+O(t^6)',
        intrinsic_stock_law='DJ_k[N(w)]=((11088-5485k)/33872256)A²B^6C² t^5+O(t^6)',
        formal_viscosity_variance=list(map(str, V)),
        formal_viscosity_intrinsic_pressure=list(map(str, dVn)),
        cancelling_k=str(cancelling), minimum_first_coefficient=str(cmin),
        scaled_clock='tau=10mu^(1/5), mu=nu/lambda',
        minimum_full_intrinsic_gap=str(gap),
        scope='Analytic actual local positive-viscosity transfer for each fixed 0<=k<1; not uniform in datum-dependent k approaching1, not a finite-allowance refutation')


def planar_coercivity_fixture():
    one = {f.ORIGIN: f.QQ_I(1)}
    base = f.scale(Q(1, 2), f.add(one, mode((1, 0, 0), 1)))
    a = one
    for _ in range(8):
        a = f.mul(a, base)
    K = 64
    w = [f.mul(a, mode((0, K, 0), 1)),
         f.scale(Q(-1, K), f.mul(f.diff(a, 0), mode((0, K, 0), 1, True))), {}]
    f.equal(rc.divergence(w), {}, 'The full planar ripple is exactly incompressible')
    require(all(f.ORIGIN not in row for row in w), 'The ripple has zero mean')
    p = r.pressure(w)
    V, F = mean(f.mul(p, p)), r.quartic(w)[1]
    a2 = f.mul(a, a)
    expected_y_mean = f.scale(Q(-1, 2), f.add(a2, {f.ORIGIN: -a2.get(f.ORIGIN, f.ZERO)}))
    f.equal({k: value for k, value in p.items() if k[1] == 0}, expected_y_mean,
            'The exact slow pressure retains the variance of the localized horizontal stress')
    cancelling = Q(11088, 5485)
    require(Q(1, 2) < V/F < 1 and 1-cancelling*V/F < 0,
            'The cancelling pressure weight makes a smooth incompressible stock negative')
    require(rc.gradient_norm_squared(w) > 0,
            'The admissible planar datum has strictly positive viscous energy dissipation')
    return dict(localization_power=8, transverse_frequency=K,
        pressure_over_quartic=str(V/F), cancelling_stock_over_quartic=str(1-cancelling*V/F),
        scope='A separately specified smooth mean-zero planar NS datum; not claimed reached from the original three-parent family')


def scalar_price():
    a, c, nu, t, C4, S6, Ebar = s.symbols('a c nu t C4 S6 Ebar', positive=True)
    e = s.exp(-nu*t)
    h = a*(1-e)/nu
    g = e*(a+c*(1+h))
    gW = e*(a+c*s.exp(h)*(1+h))
    f0, f1 = c*e*s.exp(h), c*e*h*s.exp(h)
    zero(s.diff(f0, t)-(-nu+a*e)*f0, 'The complete Fourier mass has an original envelope')
    zero(s.diff(f1, t)-(-nu+a*e)*f1-a*e*f0,
         'All created reference frequencies are included in the gradient envelope')
    k, delta = s.symbols('k delta', positive=True)
    CP = 12+8*C4
    zero(8*gW+4*(1+2*C4)*g-(CP*gW-4*(1+2*C4)*(gW-g)),
         'The full pressure commutator and both coupling legs fit the original price')
    rate = s.Rational(2, 5)/delta*(4*g+k*CP*gW)
    require(rate.subs(k, 0) == s.Rational(8, 5)*g/delta,
            'The corrected price retains the entire old reference strain clock')
    g0 = a+c+a*c/nu
    K1 = s.Rational(5, 4)*S6**s.Rational(6, 5)*nu**(-s.Rational(8, 5))*g0**s.Rational(8, 5)*Ebar**s.Rational(4, 5)
    K2 = s.Rational(32, 35)/nu*g0*Ebar**s.Rational(5, 4)
    tail = delta**(-s.Rational(3, 5))*K1*s.exp(-16*nu*t/5) \
        +delta**(-s.Rational(3, 8))*K2*s.exp(-7*nu*t/2)
    source = delta**(-s.Rational(3, 5))*4*S6**s.Rational(6, 5)*nu**(-s.Rational(3, 5))*g0**s.Rational(8, 5)*Ebar**s.Rational(4, 5)*s.exp(-16*nu*t/5) \
        +delta**(-s.Rational(3, 8))*s.Rational(16, 5)*g0*Ebar**s.Rational(5, 4)*s.exp(-7*nu*t/2)
    zero(s.diff(tail, t)+source, 'One original tail pays both complete mixed-pressure receiver powers')
    tau, mu = s.symbols('tau mu', positive=True)
    unit_h = (1-s.exp(-mu*tau))/mu
    zero(s.diff(unit_h, tau)-s.exp(-mu*tau), 'The complete short-clock action remains bounded as viscosity tends to zero')
    return dict(coercivity='J_k=F-kV>=(1-k)F, 0<=k<1',
        full_heat_variation='DV[nu Delta w]=-2nu||grad p||2²-4nu<p,T[sum_j partial_j w tensor partial_j w]>',
        complete_wiener_gradient='gW=e^-nu t[|A|+|C| exp(h)(1+h)], h=|A|(1-e^-nu t)/nu',
        original_wiener_action_cap='GW0=[|A|+|C| exp(|A|/nu)(1+|A|/nu)]/nu',
        complete_coupling_variance='|DV[L_Uw]|<=(12+8C4)gW F',
        discount_rate='q_k=2[4g+k(12+8C4)gW]/[5(1-k)]',
        finite_discount_floor='rho_k>=exp{-2[4G0+k(12+8C4)GW0]/[5(1-k)]}>0',
        original_tail='V_parent,k=(1-k)^(-3/5)K1 exp(-16nu t/5)+(1-k)^(-3/8)K2 exp(-7nu t/2)',
        intrinsic_consumer='i_k=(2/5)(1+J_k)^(-3/5){DJ_k[nu Delta w+N(w)]+nu D}',
        paid_comparison='(rho_k(1+J_k)^(2/5)+V_parent,k)prime<=rho_k i_k',
        scope='Complete analytic reference payment at every finite independent A,B,C and nu>0; signed intrinsic allowance before every original smooth prefix remains open')


def main(args):
    report = dict(physical_fixtures=physical_fixtures(), multiplier_fixtures=multiplier_checks(),
        scalar_price=scalar_price(), original_histories=original_histories(),
        planar_coercivity=planar_coercivity_fixture(),
        scope='Exact complete field, coefficient and scalar checks support analytic PDE statements; no new Lean PDE theorem or complete independent-amplitude history payment')
    root = Path(__file__).resolve().parent
    report['source_sha256'] = hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
    report['dependencies_sha256'] = dict(sorted((path.name, hashlib.sha256(path.read_bytes()).hexdigest())
        for module in tuple(sys.modules.values()) if (name := getattr(module, '__file__', None))
        and (path := Path(name).resolve()).parent == root and path != Path(__file__).resolve()))
    args.out.write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps(dict(status='All complete relative-pressure stock checks passed',
        physical_fixtures=len(report['physical_fixtures']),
        original_history_fixtures=len(report['original_histories']['fixtures']),
        cancelling_k=report['original_histories']['cancelling_k'],
        full_intrinsic_gap=report['original_histories']['minimum_full_intrinsic_gap'],
        source_sha256=report['source_sha256']), indent=2), flush=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--out', type=Path, default=Path(__file__).with_name('relative_pressure_stock_results.json'))
    main(parser.parse_args())
