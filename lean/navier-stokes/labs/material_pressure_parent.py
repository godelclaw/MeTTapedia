#!/usr/bin/env python3
"""Complete parent pressure-direction commutators and their viscous price.

All Fourier outputs and both parent legs are retained. Exact field, rational
frequency and scalar checks support the analytic bounds in README.md; they
are not a Lean PDE certificate or arbitrary-amplitude family closure.
"""
import argparse
from fractions import Fraction as Q
import hashlib
import json
from pathlib import Path
import sys

import sympy as sym
import pressure_rate_control as pc

f, r, rc, sp, br = pc.f, pc.r, pc.rc, pc.sp, pc.br
add, scale, require = pc.add, pc.scale, pc.require
P = sp.old.pressure_cross


def wave(k, v, sine=False):
    return [sp.mode(k, a, sine) if a else {} for a in v]


def oscillatory_receiver(n):
    # The three sum frequencies equal (1,0,1), and every polarization is
    # constant and perpendicular to its own frequency, for every integer n.
    return add(wave((n, 0, 0), (0, 1, 1)),
               add(wave((0, n, 0), (1, 0, 1)),
                   wave((1-n, -n, 1), (1, -1, -1))))


def parent_direction(U, w):
    N = rc.bilinear(w, w)
    q = P(w, N)
    parent = rc.linear(U, w)
    return f.add(pc.rate_variation(w, parent, N), f.adv(U, q)), N, q, parent


def reconstructed_parent(U, w, N):
    Aw = [f.adv(U, v) for v in w]
    AN = [f.adv(U, v) for v in N]
    S = [f.adv(w, v) for v in U]
    h = add(scale(2, rc.project(S)), scale(-1, S))
    CP = f.add(f.adv(U, P(w, N)), f.scale(-1, P(Aw, N)),
               f.scale(-1, P(w, AN)))
    advww = [f.adv(w, v) for v in w]
    comm_pi = add([f.adv(U, v) for v in rc.project(advww)],
                  scale(-1, rc.project([f.adv(U, v) for v in advww])))
    CN = add(scale(-1, comm_pi), rc.project([f.adv(S, v) for v in w]))
    rc.equal_vectors(CN, add(rc.linear(w, scale(-1, Aw)), AN),
                     'The projected nonlinear transport commutator is complete')
    rc.equal_vectors(rc.linear(U, w), add(scale(-1, Aw), scale(-1, h)),
                     'Both actual relative parent legs remain')
    source = f.add(CP, P(w, CN), f.scale(-1, P(h, N)),
                   f.scale(-1, P(w, rc.linear(w, h))))
    return source, h


def physical_checks():
    U = r.original(Q(3, 2), 0, Q(-2, 3))
    U[2] = f.add(U[2], sp.mode((1, 1, 0), Q(2, 5), True))
    cases = [(U, f.fixture(), Q(2, 7), Q(7, 5)),
             (r.original(1, 0, 1), oscillatory_receiver(8), Q(4), Q(1)),
             (add(U, r.original(0, 0, 1)),
              add(f.fixture(), r.original(0, 2, 0)), Q(3, 7), Q(2))]
    reports = []
    for U, w, nu, eta in cases:
        for field in (U, w):
            f.equal(rc.divergence(field), {}, 'The complete physical fields are solenoidal')
        QU, N, q, parent = parent_direction(U, w)
        reconstructed, h = reconstructed_parent(U, w, N)
        f.equal(QU, reconstructed, 'Every material parent pressure-direction output is reconstructed')
        u = add(U, w)
        full = add(scale(nu, [f.lap(v) for v in w]), add(N, parent))
        rc.equal_vectors(full, add(r.rhs(u, nu), scale(-1, r.rhs(U, nu))),
                         'Positive viscosity and the literal full unforced relative tangent remain')
        _, b, _, _, F, J = pc.rate_state(w)
        L, Qrate = pc.scalar_pair(b, q), pc.scalar_pair(q, q)
        alpha = L/(Qrate+eta)
        c = f.add(b, f.scale(-alpha, q))
        p = r.pressure(w)
        CU = f.add(f.adv(U, p), f.scale(-1,
            f.tensor_pressure([[f.adv(U, v) for v in row] for row in f.tensor(w, w)])))
        RU = f.add(CU, f.scale(-1, P(w, h)))
        wh = f.dot(w, h)
        source = -pc.scalar_pair(f.dot(w, w), wh)
        source += 6*pc.scalar_pair(c, f.add(RU, f.scale(-1, wh), f.scale(-alpha, QU)))
        direct = pc.stock_variation(w, parent, b, c, alpha, N)[0]
        require(source == direct,
                'The entire selected-stock parent work includes its material pressure direction')
        require(br.rational(pc.scalar_pair(c, c)+eta*alpha**2) <= br.rational(pc.scalar_pair(b, b)),
                'The selected observer cannot spend more norm than its original Bernoulli stock')
        # Upper rational norm envelopes are fixtures, not the universal
        # analytic proof of the multiplier and Wiener inequalities.
        U1, U2, W0, W1 = (br.wiener(U, 1), br.wiener(U, 2),
                          br.wiener(w), br.wiener(w, 1))
        price = 24*U1*W0**2*W1+2*U2*W0**3
        require(br.wiener([QU]) <= price,
                'Complete independent Fourier fixtures obey the retained-derivative parent price')
        stock_price = 64*U1*W0**4+Q(27, 4)*br.root(1/eta)*W0**4*br.wiener([QU])
        require(abs(br.rational(direct)) <= stock_price,
                'The complete selected-stock parent variation has the stated original-cap price')
        reports.append(dict(nu=str(nu), eta=str(eta), F=str(br.rational(F)),
                            J=str(br.rational(J)), parent_stock_rate=str(br.rational(direct)),
                            signed_selector=str(br.rational(alpha)),
                            selected_material_parent_work=str(br.rational(-6*alpha*pc.scalar_pair(c, QU))),
                            parent_direction_wiener_upper=str(br.wiener([QU])),
                            retained_derivative_price_upper=str(price),
                            selected_stock_parent_price_upper=str(stock_price)))
    require(any(Q(row['selected_material_parent_work']) != 0 for row in reports),
            'The priced material parent term is nonzero in a complete physical fixture')
    constant = [{f.ORIGIN: f.QQ_I(2)}, {f.ORIGIN: f.QQ_I(-3)}, {f.ORIGIN: f.QQ_I(1)}]
    constant_source, _, _, _ = parent_direction(constant, f.fixture())
    f.equal(constant_source, {}, 'A constant translating parent has no material pressure-direction work')
    return reports


def oscillatory_checks():
    U = r.original(1, 0, 1)
    fixtures = []
    target = (1, -1, 1)
    for n in (4, 8, 16, 32, 64):
        w = oscillatory_receiver(n)
        f.equal(rc.divergence(w), {}, 'Every actual high-frequency datum is incompressible')
        require(br.rational(pc.inner(w, w)) == Q(7, 2),
                'Changing the hidden derivative scale preserves the exact initial energy')
        source, N, q, parent = parent_direction(U, w)
        b = pc.rate_state(w)[1]
        require(br.rational(pc.scalar_pair(b, q)) == 0,
                'The fixed-probe obstruction is not misidentified with selected work at the even initial state')
        reconstructed, _ = reconstructed_parent(U, w, N)
        f.equal(source, reconstructed, 'No parent pressure leg is discarded in the frequency test')
        nu = Q(4)
        u = add(U, w)
        rc.equal_vectors(add(scale(nu, [f.lap(v) for v in w]), add(N, parent)),
                         add(r.rhs(u, nu), scale(-1, r.rhs(U, nu))),
                         'The large instantaneous source is the initial rate of actual unforced NS')
        coefficient = source[target]
        require(not coefficient.y and source[tuple(-v for v in target)] == coefficient,
                'A fixed real cosine probe observes the complete slow output')
        fixtures.append(dict(n=n, energy='7/2', probe_coefficient=str(br.rational(coefficient)),
                             initial_signed_selector='0'))

    K = f.QQ_I.frac_field('n')
    n = K.gens[0]

    def formal_wave(k, v):
        k = tuple(map(K, k))
        return [{k: K(a)/2, tuple(-j for j in k): K(a)/2} if a else {} for a in v]

    w = add(formal_wave((n, 0, 0), (0, 1, 1)),
            add(formal_wave((0, n, 0), (1, 0, 1)),
                formal_wave((1-n, -n, 1), (1, -1, -1))))
    reference = add(formal_wave((0, 1, 0), (1, 0, 0)),
                    formal_wave((1, 0, 0), (0, 0, 1)))
    source, _, _, _ = parent_direction(reference, w)
    ns = K.to_sympy(n)
    coefficient = sym.factor(K.to_sympy(source[tuple(map(K, target))]))
    limit = sym.limit(coefficient/ns, ns, sym.oo)
    require(limit == Q(1, 4),
            'The exact full parent pressure direction grows at fixed observed wavelength')
    for record in fixtures:
        require(coefficient.subs(ns, record['n']) == Q(record['probe_coefficient']),
                'The formal all-frequency formula agrees with independent complete rational fields')
    return dict(fixtures=fixtures, target=list(target), coefficient=str(coefficient),
                coefficient_over_n_limit=str(limit),
                receiver_Linf_upper='2*sqrt(2)+sqrt(3)<5',
                probe_H1='sqrt(2), for psi=cos(x-y+z)',
                scope='Refutes a derivative-free universal weak parent price, not an accumulated original-data price or original-seed reachability')


def scalar_checks():
    x, y, z, d, nu, v, g = sym.symbols('x y z d nu v g', positive=True)
    # These are the squared Young margins used after Wiener interpolation.
    require(sym.expand((nu*y/4+4*v**2*x/nu)**2-4*v**2*x*y)
            == sym.expand((nu*y/4-4*v**2*x/nu)**2),
            'Critical parent work has its full viscosity and growth price')
    require(sym.expand((nu*d/4+v**2*z/nu)**2-v**2*z*d)
            == sym.expand((nu*d/4-v**2*z/nu)**2),
            'The full positive Wiener stock retains parent transport and deformation')
    a, b = sym.symbols('a b', positive=True)
    require(sym.factor(a**2/b+b**2/a-a-b) == (a-b)**2*(a+b)/(a*b),
            'The nonlinear W0 price uses the symmetric critical interpolation')
    t, G0, G1, Z = sym.symbols('t G0 G1 Z', positive=True)
    kap = 2*G0**2/nu**2*(1-sym.exp(-2*nu*t))
    kapinf = 2*G0**2/nu**2
    h = G1/nu*(1-sym.exp(-nu*t))+G0**2/(2*nu**2)*(1-sym.exp(-2*nu*t))
    require(sym.simplify(sym.diff(kap, t)-4*G0**2/nu*sym.exp(-2*nu*t)) == 0,
            'Critical integrating factor uses only the complete original reference envelope')
    require(sym.simplify(sym.diff(h, t)-G1*sym.exp(-nu*t)-G0**2/nu*sym.exp(-2*nu*t)) == 0,
            'The positive Fourier cap retains the complete reference evolution')
    delta = nu/4
    weight = 24*G1*Z**2/delta*sym.exp(kapinf-kap-nu*t)
    deterministic = 2*G1*Z**3/nu*sym.exp(-nu*t)
    slack = sym.symbols('slack', nonnegative=True)
    xrate = sym.diff(kap, t)*x-delta*y-slack
    rate = sym.diff(weight, t)*x+weight*xrate+sym.diff(deterministic, t)
    paid = 24*G1*Z**2*sym.exp(kapinf-kap-nu*t)*y+2*G1*Z**3*sym.exp(-nu*t)
    require(sym.simplify(rate+paid+nu*weight*x+weight*slack) == 0,
            'The physically identified critical stock pays every complete parent-direction segment')
    eta, Qr, B2, L = sym.symbols('eta Qr B2 L', positive=True)
    alpha = L/(Qr+eta)
    require(sym.simplify(4*eta*Qr/(Qr+eta)**2-1+(eta-Qr)**2/(Qr+eta)**2) == 0,
            'The signed selector has its original regularizer cap')
    gamma = sym.symbols('gamma', nonnegative=True)
    mass = sym.exp(-nu*t+gamma*(1-sym.exp(-nu*t)))
    beta = gamma*(1-sym.exp(-nu*t))
    require(sym.simplify(sym.diff(mass, t)+nu*mass-nu*gamma*sym.exp(-nu*t)*mass) == 0,
            'Complete reference Fourier mass follows its positive birth majorant')
    require(sym.simplify(sym.diff(beta*mass, t)+nu*beta*mass
            -nu*gamma*sym.exp(-nu*t)*(beta*mass+mass)) == 0,
            'The full reference second-frequency moment is paid without freezing its geometry')
    return dict(parent_direction_price='24 W1(U) W0(w)^2 W1(w)+2 W2(U) W0(w)^3',
                original_margin='W-1(w0)*exp(2 G0^2/nu^2)<=nu/4',
                G0='|A|+|C| exp(|A|/nu)',
                G1='|A|+|C| exp(|A|/nu)(1+|A|/nu)',
                Z='W0(w0)*exp(G1/nu+G0^2/(2nu^2))',
                direction_reserve='96 G1 Z^2/nu exp(kappa_inf-kappa(t)-nu*t) W-1(w(t))+2 G1 Z^3/nu exp(-nu*t)',
                complete_selected_parent_reserve='64 G1 Z^4/nu exp(-nu*t)+(27 Z^4/(4 sqrt(eta))) direction_reserve',
                scope='Analytic actual-NS all-prefix parent payment under an explicit original critical margin; arbitrary B/nu remains open')


def main(args):
    physical = physical_checks()
    print('Complete material parent identities and selected-stock rates passed.', flush=True)
    oscillatory = oscillatory_checks()
    print('Exact hidden-frequency obstruction passed.', flush=True)
    report = dict(physical_fixtures=physical, hidden_frequency=oscillatory,
                  original_reserve=scalar_checks(),
                  scope='Exact algebra and analytic complete parent payment on the stated critical domain; full independent-amplitude renewal remains open')
    root = Path(__file__).resolve().parent
    report['source_sha256'] = hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
    report['dependencies_sha256'] = dict(sorted((p.name, hashlib.sha256(p.read_bytes()).hexdigest())
        for mod in tuple(sys.modules.values()) if (name := getattr(mod, '__file__', None))
        and (p := Path(name).resolve()).parent == root and p != Path(__file__).resolve()))
    args.out.write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps(dict(status='Complete material parent and viscous reserve checks passed',
                         physical_fixtures=len(physical),
                         fixed_mode_growth_limit=oscillatory['coefficient_over_n_limit'],
                         source_sha256=report['source_sha256']), indent=2), flush=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--out', type=Path,
                        default=Path(__file__).with_name('material_pressure_parent_results.json'))
    main(parser.parse_args())
