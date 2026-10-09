#!/usr/bin/env python3
"""A joint pressure/gradient control on complete actual NS histories.

The earned gradient gain and one shared discount give a cumulative
comparison, not an arbitrary-family payment. Complete physical variations,
independent NS recurrences and scalar prices support the analytic account
in README.md. No new Lean PDE certificate or fluid forcing is asserted.
"""
import argparse
from fractions import Fraction as Q
import hashlib
import json
from pathlib import Path
import sys

import sympy as sym
import selected_control_release as sr

pc, f, r, rc, br, se = sr.pc, sr.f, sr.r, sr.rc, sr.br, sr.pc.se
add, scale, pair, require = pc.add, pc.scale, sr.pair, pc.require


def moments(w):
    s, b, N, q, F, J = pc.rate_state(w)
    L, Qrate = pair(b, q), pair(q, q)
    G = br.rational(pc.inner(f.grad(b), f.grad(q)))
    H = br.rational(pc.inner(f.grad(q), f.grad(q)))
    return s, b, N, q, F, J, L, Qrate, G, H


def control(L, Qrate, G, H, eta, zeta, factor):
    a, x = L/(Qrate+eta), L*G
    y = L*L*H/(Qrate+eta)
    xp = max(x, Q(0))
    denominator = xp*xp+y*y+zeta*zeta
    chi = xp*xp/denominator
    return factor*a*chi, (a, x, y, xp, denominator, chi)


def direction(w, b, N, q, state, h, fprime=Q(0), zprime=Q(0)):
    L, Qrate, G, H, eta, zeta, factor, alpha, cache = state
    a, x, y, xp, denominator, chi = cache
    old, db, dq = pc.stock_variation(w, h, b, b, 0, N)
    Ldot, Qdot = pair(db, q)+pair(b, dq), 2*pair(q, dq)
    Gdot = br.rational(pc.inner(f.grad(db), f.grad(q))
                       +pc.inner(f.grad(b), f.grad(dq)))
    Hdot = 2*br.rational(pc.inner(f.grad(q), f.grad(dq)))
    adot = (Ldot*(Qrate+eta)-L*Qdot)/(Qrate+eta)**2
    xdot = Ldot*G+L*Gdot
    ydot = ((2*L*Ldot*H+L*L*Hdot)/(Qrate+eta)
            -L*L*H*Qdot/(Qrate+eta)**2)
    numerator_dot = 2*xp*xdot
    denominator_dot = numerator_dot+2*y*ydot+2*zeta*zprime
    chidot = (numerator_dot*denominator-xp*xp*denominator_dot)/denominator**2
    alphadot = fprime*a*chi+factor*(adot*chi+a*chidot)
    c = f.add(b, f.scale(-alpha, q))
    direct = pc.stock_variation(w, h, b, c, alpha, N)[0]
    direct += 6*alphadot*(alpha*(Qrate+eta)-L)
    bankdot = (6*alphadot*L+6*alpha*Ldot
               -6*alpha*alphadot*(Qrate+eta)-3*alpha*alpha*Qdot)
    require(br.rational(direct)+bankdot == br.rational(old),
            'The full evolving observer includes every control derivative')
    return dict(old=str(br.rational(old)), controlled=str(br.rational(direct)),
                bank=str(bankdot), alpha=str(alphadot))


def opposed_datum():
    n = 4
    h = add(sr.mp.wave((n, 0, 0), (0, 1, 0)),
        add(sr.mp.wave((0, 2*n, 0), (1, 0, 0)),
            sr.mp.wave((1-n, -2*n, 0), (2, Q(1-n, n), 0), True)))
    theta = f.add(sr.sp.mode((3, 0, 0), 1), sr.sp.mode((4, 0, 0), 1))
    return add(scale(Q(1, 8), h), [{}, {}, theta])


def physical_checks():
    U = r.original(Q(3, 2), 0, Q(-2, 3))
    U[2] = f.add(U[2], sr.sp.mode((1, 1, 0), Q(2, 5), True))
    cases = [('zero_correlation', U, f.fixture(), Q(2, 7)),
        ('active_joint', U, add(f.fixture(), r.original(0, 2, 0)), Q(3, 7)),
        ('opposed_gradient', r.original(1, 0, 1), opposed_datum(), Q(1)),
        ('thermal32', r.original(1, 0, 1), sr.release_datum(32)[0], Q(1))]
    records = []
    for label, U, w, nu in cases:
        u = add(U, w)
        for v in (U, w, u):
            f.equal(rc.divergence(v), {}, 'Complete actual data are solenoidal')
        s, b, N, q, F, J, L, Qrate, G, H = moments(w)
        eta, zeta, factor = Q(1), Q(1), Q(2, 3)
        alpha, cache = control(L, Qrate, G, H, eta, zeta, factor)
        c = f.add(b, f.scale(-alpha, q))
        bank = 6*alpha*L-3*alpha*alpha*(Qrate+eta)
        earned = 12*nu*alpha*G-6*nu*alpha*alpha*H
        value = br.rational(F)/4+3*pair(c, c)+3*eta*alpha*alpha
        require(value+bank == br.rational(J) and value >= br.rational(F)/4,
                'The actual stock and nonnegative discount reconstruct the full old stock')
        require(bank >= 0 and alpha*alpha*H <= alpha*G/2
                and earned >= 9*nu*alpha*G >= 0,
                'Pressure and gradient observations earn a complete nonnegative gain')
        heat, parent = [f.scale(nu, f.lap(v)) for v in w], rc.linear(U, w)
        full = add(heat, add(N, parent))
        rc.equal_vectors(full, add(r.rhs(u, nu), scale(-1, r.rhs(U, nu))),
                         'Both parents and every pressure mode reconstruct actual unforced NS')
        state = (L, Qrate, G, H, eta, zeta, factor, alpha, cache)
        rates = {name: direction(w, b, N, q, state, h) for name, h in
                 [('heat', heat), ('intrinsic', N), ('parent', parent), ('full_state', full)]}
        # These are original observer schedules, not forces on the fluid:
        # f(t)=2/3+(1/3)t/(7/3+t), zeta(t)=1+t/5 at this initial datum.
        rates['clock'] = direction(w, b, N, q, state, [{}, {}, {}], Q(1, 7), Q(1, 5))
        rates['full'] = direction(w, b, N, q, state, full, Q(1, 7), Q(1, 5))
        require(Q(rates['full']['controlled']) == sum(Q(rates[k]['controlled'])
                    for k in ('heat', 'intrinsic', 'parent', 'clock')),
                'The complete actual evolution retains its observer clock without fresh credit')
        _, _, D, Gdir = r.quartic(w)
        old_diffusion = nu*br.rational((3*D+4*Gdir)/4+6*pc.inner(f.grad(b), f.grad(b)))
        new_diffusion = nu*br.rational((3*D+4*Gdir)/4+6*pc.inner(f.grad(c), f.grad(c)))
        require(old_diffusion-new_diffusion == earned and new_diffusion >= 0,
                'Every tensor-gradient diffusion term pays its stated gain')
        require(Q(rates['full']['controlled'])+new_diffusion+Q(rates['full']['bank'])+earned
                == Q(rates['full']['old'])+old_diffusion,
                'The full actual differential bill telescopes through compatible seams')
        static = L/(Qrate+eta)
        static_earned = 12*nu*static*G-6*nu*static*static*H
        if label == 'active_joint':
            require(bank > 0 and earned > 0 and Q(rates['clock']['alpha']) != 0,
                    'The physical clock and earned gain are nonvacuous')
            # Both signs must be retained in the same complete observer.
            _, _, _, _, _, mirrorJ, mirrorL, mirrorQ, mirrorG, mirrorH = moments(scale(-1, w))
            mirror_alpha = control(mirrorL, mirrorQ, mirrorG, mirrorH, eta, zeta, factor)[0]
            require(mirrorL == -L and mirrorG == -G and mirrorQ == Qrate
                    and mirrorH == H and mirror_alpha == -alpha and mirrorJ == J,
                    'Shared opposite phases preserve the gain without losing the signed control')
        if label == 'opposed_gradient':
            require(L == -Q(333, 470080) and G == Q(8091, 470080)
                    and static_earned < 0 and alpha == bank == earned == 0,
                    'Actual fluid refutes universal pressure-gradient agreement; the gate switches off')
        if label == 'thermal32':
            n = 32**3
            require(bank*n**4 < 1 and bank < 3*L*L/(Qrate+eta),
                    'Complete high-gradient information suppresses the unpaid thermal discount')
        records.append(dict(label=label, nu=str(nu), L=str(L), Q=str(Qrate), G=str(G), H=str(H),
            alpha=str(alpha), discount=str(bank), earned_gradient=str(earned),
            old_stock=str(br.rational(J)), controlled_stock=str(value),
            old_diffusion=str(old_diffusion), controlled_diffusion=str(new_diffusion),
            static_earned_gradient=str(static_earned), rates=rates))
    return records


def family_rows(w, convert):
    series = se.Series(5)
    p, s = series.pressure(w, w), series.dot(w, w)
    b = [f.add(a, f.scale(Q(1, 2), d)) for a, d in zip(p, s)]
    N = series.bilinear(w, w)
    q = series.scale(2, series.pressure(w, N))
    G, H = [f.ZERO for _ in range(6)], [f.ZERO for _ in range(6)]
    for j in range(3):
        db, dq = [f.diff(a, j) for a in b], [f.diff(a, j) for a in q]
        G = [a+d for a, d in zip(G, series.pair(db, dq))]
        H = [a+d for a, d in zip(H, series.pair(dq, dq))]
    return {name: list(map(convert, row)) for name, row in
            [('L', series.pair(b, q)), ('Q', series.pair(q, q)), ('G', G), ('H', H)]}


def family_checks():
    ring = f.QQ_I.poly_ring('A', 'B', 'C', 'nu')
    A, B, C, nu = ring.gens
    initial = add(scale(A, r.original(1, 0, 0)),
                  add(scale(B, r.original(0, 1, 0)), scale(C, r.original(0, 0, 1))))
    reference = add(scale(A, r.original(1, 0, 0)), scale(C, r.original(0, 0, 1)))
    u, U = r.coefficient_jets(initial, nu, 5), r.coefficient_jets(reference, nu, 5)
    w = [add(a, scale(-1, b)) for a, b in zip(u, U)]
    convert = lambda z: sym.factor(ring.to_sympy(ring.convert(z)))
    rows = family_rows(w, convert)
    a, b, c, snu = map(ring.to_sympy, ring.gens)
    amplitude = a*a*b**6*c*c
    expected = dict(L=[0, 0, 0, 0, 0, -sym.Rational(1069, 33872256)*amplitude],
        G=[0, 0, 0, 0, 0, -amplitude/10368],
        Q=[0, 0, 0, 0, sym.Rational(1517, 5645376)*amplitude,
                                -sym.Rational(7585, 2822688)*amplitude*snu],
        H=[0, 0, 0, 0, sym.Rational(139, 171072)*amplitude,
                                -sym.Rational(695, 85536)*amplitude*snu])
    for name in rows:
        require(all(sym.expand(x-y) == 0 for x, y in zip(rows[name], expected[name])),
                'The full independent-amplitude NS recurrence identifies '+name)
    s0, b0, N0, _, _, _ = pc.rate_state(w[0])
    heat0 = [f.scale(nu, f.lap(v)) for v in w[0]]
    D0 = sum(pc.scalar_pair(f.diff(s0, j), f.diff(s0, j)) for j in range(3))
    gradient_square = f.add(*(f.mul(f.diff(v, j), f.diff(v, j))
                              for v in w[0] for j in range(3)))
    Gdir0 = pc.scalar_pair(s0, gradient_square)-D0/4
    grad_b0 = sum(pc.scalar_pair(f.diff(b0, j), f.diff(b0, j)) for j in range(3))
    heat_bill0 = pc.stock_variation(w[0], heat0, b0, b0, 0, N0)[0]
    heat_bill0 += nu*((3*D0+4*Gdir0)/4+6*grad_b0)
    require(sym.expand(convert(heat_bill0)+sym.Rational(3, 8)*snu*b**4) == 0,
            'The full positive-diffusion original heat bill has its factored initial margin')
    fixtures = []
    for amplitudes, viscosity in [((1, 1, 1), Q(1, 500)), ((2, -1, 3), Q(2, 7)),
            ((Q(-1, 4), Q(3, 5), 2), Q(3, 7)), ((0, 2, 3), Q(1, 5)),
            ((2, 0, 3), Q(2, 7)), ((2, 3, 0), Q(3, 7))]:
        u, _ = sr.sp.cy.velocity_time_jets(r.original(*amplitudes), viscosity, 5)
        U, _ = sr.sp.cy.velocity_time_jets(r.original(amplitudes[0], 0, amplitudes[2]), viscosity, 5)
        w = [scale(Q(1, int(sym.factorial(k))), add(v, scale(-1, V)))
             for k, (v, V) in enumerate(zip(u, U))]
        fixture = family_rows(w, br.rational)
        substitution = dict(zip((a, b, c, snu), (*map(Q, amplitudes), viscosity)))
        for name in rows:
            require(all(sym.expand(x.subs(substitution)-y) == 0
                        for x, y in zip(rows[name], fixture[name])),
                    'Independent complete derivative recurrence reconstructs '+name)
        fixtures.append(dict(amplitudes=list(map(str, amplitudes)), nu=str(viscosity),
                             coefficients={k: list(map(str, v)) for k, v in fixture.items()}))
    ell, g = -sym.Rational(1069, 33872256), -sym.Rational(1, 10368)
    tau = sym.symbols('tau', positive=True)
    eta = sym.symbols('eta', positive=True)
    amp = sym.symbols('P', positive=True)
    Lambda = sym.symbols('Lambda', positive=True)
    L, G = ell*amp*tau**5, g*amp*tau**5
    H, Qr = sym.Rational(139, 171072)*amp*tau**4, sym.Rational(1517, 5645376)*amp*tau**4
    x, y = L*G, L*L*H/(Qr+eta)
    zeta = ell*g*amp**2*(tau/(1+Lambda*tau))**10
    chi = x*x/(x*x+y*y+zeta*zeta)
    require(sym.limit(chi, tau, 0) == sym.Rational(1, 2),
            'The original birth regularizer retains half the useful signed control')
    alpha = L*chi/(Qr+eta)
    bank = 6*alpha*L-3*alpha*alpha*(Qr+eta)
    earned = 12*snu*alpha*G-6*snu*alpha*alpha*H
    require(sym.simplify(sym.limit(bank/tau**10, tau, 0)-9*ell*ell*amp**2/(4*eta)) == 0
            and sym.simplify(sym.limit(earned/tau**10, tau, 0)-6*snu*ell*g*amp**2/eta) == 0,
            'Actual-family discount and earned diffusion have independent positive leading margins')
    return dict(formal={k: list(map(str, v)) for k, v in rows.items()}, independent_fixtures=fixtures,
        original_family='u0=(A cos y+B cos z,0,C cos x); full triangular U',
        original_regularizers='eta=Lambda^6; zeta(t)=ell5*g5*(t/(1+Lambda*t))^10; nondegenerate family',
        control_birth='alpha=ell5*t^5/(2eta)+O(t^6)',
        discount_t10_coefficient_per_P2_over_eta=str(9*ell*ell/4),
        earned_t10_coefficient_per_nu_P2_over_eta=str(6*ell*g),
        full_original_heat_margin='H_J(0)=-3nu B^4/8; uniform factored first-window transfer is analytic',
        scope='Uniform factored actual-local transfer is analytic; complete family history payment remains open')


def scalar_checks():
    x, y, zeta, factor, v = sym.symbols('x y zeta f v', real=True)
    den = x*x+y*y+zeta*zeta
    require(sym.expand(den-2*factor*x*y-(x-y)**2-2*(1-factor)*x*y-zeta*zeta) == 0,
            'The complete gradient gain has a sum-of-squares margin')
    Qrate, eta, L, alpha = sym.symbols('Q eta L alpha', real=True)
    require(sym.expand(6*alpha*L-3*alpha*alpha*(Qrate+eta)
            -3*L*L/(Qrate+eta)*v*(2-v)).subs(alpha, L*v/(Qrate+eta)).simplify() == 0,
            'The original discount stays nonnegative throughout the gated interval')
    C4 = sym.symbols('C4', real=True)
    require(sym.expand((1+2*C4)+9*(4+3*(1+2*C4))-(64+56*C4)) == 0,
            'The complete old-stock parent price retains all pressure and speed legs')
    return dict(cumulative_identity='Integral(bill_alpha)+K_alpha(T)+Integral(E_alpha)=Integral(bill_old)+K_alpha(0)',
        seam_identity='Integral_s^t(bill_alpha-bill_old)=K_alpha(s)-K_alpha(t)-Integral_s^t(E_alpha)',
        earned_margin='E_alpha>=9nu alpha G>=0; alpha^2 H<=alpha G/2',
        parent_constant='|DJ[L_Uw]|<=(64+56C4)g_W F<=4(64+56C4)g_W J_alpha',
        conditional_consumer='Original all-prefix bound on integral(I_old+H_old-E_alpha) by R_H+theta integral(D_alpha), theta<1, gives J_alpha<=(J_alpha0+K_alpha0+max(R_H,0))exp(4(64+56C4)G_W0)',
        remaining='The residual original-data history bound, not the cost-control identity, remains open')


def main(args):
    physical = physical_checks()
    print('Complete actual pressure/gradient control identities passed.', flush=True)
    report = dict(physical_fixtures=physical, original_family=family_checks(), scalar=scalar_checks(),
                  scope='Exact complete fields, causal observer control and analytic actual-history comparison; no complete family budget or new Lean PDE certificate')
    root = Path(__file__).resolve().parent
    report['source_sha256'] = hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
    report['dependencies_sha256'] = dict(sorted((p.name, hashlib.sha256(p.read_bytes()).hexdigest())
        for mod in tuple(sys.modules.values()) if (name := getattr(mod, '__file__', None))
        and (p := Path(name).resolve()).parent == root and p != Path(__file__).resolve()))
    args.out.write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps(dict(status='Complete joint gradient-control checks passed',
        physical_fixtures=len(physical), independent_recurrences=len(report['original_family']['independent_fixtures']),
        source_sha256=report['source_sha256']), indent=2), flush=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--out', type=Path, default=Path(__file__).with_name('gradient_compatible_control_results.json'))
    main(parser.parse_args())
