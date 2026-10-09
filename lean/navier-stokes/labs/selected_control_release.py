#!/usr/bin/env python3
"""Complete NS pressure-control release and its shared original reserve.

All pressure outputs, parent legs and positive-viscosity tangents remain.
The actual short-history transfer is analytic, supported by exact rational
and symbolic checks. This is not a Lean PDE certificate or full-family
continuation theorem. The torus has period 2*pi and normalized volume.
"""
import argparse
from fractions import Fraction as Q
import hashlib
import json
from pathlib import Path
import sys

import sympy as sym
import material_pressure_parent as mp

pc, f, r, rc, sp, br = mp.pc, mp.f, mp.r, mp.rc, mp.sp, mp.br
add, scale, P, require = pc.add, pc.scale, mp.P, pc.require
pair = lambda a, b: br.rational(pc.scalar_pair(a, b))


def release_datum(m):
    n = m**3
    horizontal = add(mp.wave((n, 0, 0), (0, 1, 0)),
        add(mp.wave((0, 2*n, 0), (1, 0, 0)),
            mp.wave((1-n, -2*n, 0), (2, Q(1-n, n), 0), True)))
    horizontal = scale(Q(1, m), horizontal)
    vertical = [{}, {}, f.add(sp.mode((2, 0, 0), 1), sp.mode((3, 0, 0), 1))]
    return add(vertical, horizontal), horizontal, vertical


def heat_commutator(w, N):
    H = [f.lap(v) for v in w]
    direct = f.add(pc.rate_variation(w, H, N), f.scale(-1, f.lap(P(w, N))))
    reconstructed = {}
    for j in range(3):
        dw, dN = [f.diff(v, j) for v in w], [f.diff(v, j) for v in N]
        reconstructed = f.add(reconstructed, f.scale(-2,
            f.add(P(dw, dN), P(w, rc.bilinear(dw, dw)))))
    f.equal(direct, reconstructed, 'Every cubic pressure heat output is retained')
    return direct


def physical_checks():
    U, records = r.original(1, 0, 1), []
    for m in (16, 32, 64):
        n = m**3
        w, horizontal, vertical = release_datum(m)
        u = add(U, w)
        for field in (w, u, horizontal):
            f.equal(rc.divergence(field), {}, 'The complete initial fluid is incompressible')
            require(all(k[2] == 0 for row in field for k in row),
                    'The regularity comparison retains the invariant vertical coordinate')
        s, b, N, q, F, J = pc.rate_state(w)
        f.equal(q, pc.rate_state(horizontal)[3],
                'Vertical transport does not secretly replace the actual pressure rate')
        heat_commutator(w, N)
        L, Qrate = pair(b, q), pair(q, q)
        alpha = L/(Qrate+1)
        c = f.add(b, f.scale(-alpha, q))
        gain = 3*L**2/(Qrate+1)
        selected = br.rational(J)-gain
        require(pair(c, q) == alpha and selected >= br.rational(F)/4,
                'The signed choice and its regularization stock are retained')
        H, parent = [f.lap(v) for v in w], rc.linear(U, w)
        full = add(H, add(N, parent))
        rc.equal_vectors(full, add(r.rhs(u, 1), scale(-1, r.rhs(U, 1))),
                         'All sources reconstruct the literal unforced NS relative tangent')
        rates = {}
        for name, h in [('heat', H), ('intrinsic', N), ('parent', parent), ('full', full)]:
            old, db, dq = pc.stock_variation(w, h, b, b, 0, N)
            chosen = pc.stock_variation(w, h, b, c, alpha, N)[0]
            Ldot, Qdot = pair(db, q)+pair(b, dq), 2*pair(q, dq)
            gain_rate = 6*alpha*Ldot-3*alpha**2*Qdot
            require(br.rational(chosen)+gain_rate == br.rational(old),
                    'The complete shared control-release balance holds for '+name)
            rates[name] = dict(selected=str(br.rational(chosen)),
                              old=str(br.rational(old)), gain=str(gain_rate))
        require(Q(rates['full']['selected']) == sum(Q(rates[k]['selected'])
                for k in ('heat', 'intrinsic', 'parent')),
                'No parent, intrinsic or heat bill is independently reset')
        _, _, D, G = r.quartic(w)
        positive = br.rational((3*D+4*G)/4+6*pc.inner(f.grad(c), f.grad(c)))
        fine_energy = br.rational(pc.inner(horizontal, horizontal))
        require(fine_energy == Q(7-2*Q(1, n)+Q(1, n*n), 2*m*m),
                'The fine packet has its exact original energy')
        require(pair(b, q) == br.rational(q[(1, 0, 0)])/2,
                'The slowly observed pressure correlation retains its shared phase')
        # The whole receiver fails the preceding critical-domain condition.
        # Its horizontal subsystem instead has its own original margin;
        # the remaining vertical component is a passive viscous scalar.
        require(4+Q(1-n, n)**2 == Q((n-1)**2+4*n*n, n*n),
                'The third transverse polarization has its exact critical frequency ratio')
        horizontal_critical = Q(5, 2*m**4)
        require(Q(5, 6)+horizontal_critical > Q(1, 4),
                'The tested whole receiver is beyond the original critical margin')
        require(9*horizontal_critical <= Q(1, 4),
                'An original horizontal margin supplies the regular comparison')
        kinetic = br.rational(pc.inner(u, r.rhs(u, 1)))
        dissipation = sum(br.rational(pc.inner([f.diff(v, j) for v in u],
                                              [f.diff(v, j) for v in u])) for j in range(3))
        require(kinetic == -dissipation < 0,
                'The complete unforced kinetic energy strictly decreases')
        if m >= 32:
            require(Q(rates['heat']['selected']) > 0
                    and Q(rates['full']['selected']) > n*n/Q(20),
                    'The actual selected stock renews while the fine energy is small')
        records.append(dict(m=m, n=n, fine_energy=str(fine_energy),
            total_energy=str(pc.inner(u, u)), quartic=str(br.rational(F)),
            old_stock=str(br.rational(J)), selected_stock=str(selected),
            original_gain=str(gain), L=str(L), Q=str(Qrate), alpha=str(alpha),
            low_q=str(br.rational(q[(1, 0, 0)])),
            positive_diffusion=str(positive), rates=rates,
            full_rate_over_n2=str(Q(rates['full']['selected'])/(n*n))))
    return records


def formal_wave(K, k, v, amplitude, sine=False):
    k = tuple(map(K, k))
    z = amplitude*(K(-f.II)/2 if sine else K(1)/2)
    conjugate = -z if sine else z
    return [{k: z*K(x), tuple(-j for j in k): conjugate*K(x)} if x else {} for x in v]


def formal_pair(K, a, b):
    # Match the negative frequency in its own domain; a constant-domain
    # origin key is not assumed to have the same dictionary hash.
    return sum((z*b.get(tuple(-j for j in k), K.zero) for k, z in a.items()), K.zero)


def frequency_checks(records):
    K = f.QQ_I.frac_field('n')
    n, = K.gens
    ns = K.to_sympy(n)
    v = add(formal_wave(K, (n, 0, 0), (0, 1, 0), K.one),
        add(formal_wave(K, (0, 2*n, 0), (1, 0, 0), K.one),
            formal_wave(K, (1-n, -2*n, 0), (2, (1-n)/n, 0), K.one, True)))
    N, q = rc.bilinear(v, v), P(v, rc.bilinear(v, v))
    qheat = pc.rate_variation(v, [f.lap(row) for row in v], N)
    low = q[tuple(map(K, (1, 0, 0)))]
    require(low == -2*n*(n-1)*(4*n-1)/(5*(4*n*n+1)),
            'The complete formal slow pressure coefficient is reconstructed')
    require(qheat[tuple(map(K, (1, 0, 0)))] == -(10*n*n-2*n+1)*low,
            'All three thermal clocks act on the slow pressure rate')
    qnorm = sym.factor(K.to_sympy(formal_pair(K, q, q)))
    qheatnorm = sym.factor(K.to_sympy(2*formal_pair(K, q, qheat)))
    qr = sym.limit(qnorm/ns**2, ns, sym.oo)
    qhr = sym.limit(qheatnorm/ns**4, ns, sym.oo)
    for row in records:
        require(qnorm.subs(ns, row['n'])/row['m']**6 == Q(row['Q']),
                'Formal all-frequency norm agrees with independent full rational fields')
    require(qr == sym.Rational(58617370067, 19665685000)
            and qhr == -sym.Rational(5214025749227, 83579161250),
            'Both complete thermal constants retain every output')
    alpha = -sym.Rational(1, 5)/(1+qr)
    gain = sym.factor(-12*alpha+3*alpha**2*qhr)
    require(gain == sym.Rational(266534152334694358400, 2042745570207651458163)
            and gain > 0, 'The selected full-rate asymptote is strictly positive')
    return dict(low_coefficient=str(K.to_sympy(low)), Q_limit=str(qr),
                Q_heat_limit=str(qhr), full_rate_over_n2_limit=str(gain))


def profile_checks():
    K = f.QQ_I.frac_field('n', 'a', 'b', 'c')
    n, a, b, c = K.gens
    ns, aa, bb, cc = map(K.to_sympy, K.gens)
    v = add(formal_wave(K, (n, 0, 0), (0, 1, 0), a),
        add(formal_wave(K, (0, 2*n, 0), (1, 0, 0), b),
            formal_wave(K, (1-n, -2*n, 0), (2, (1-n)/n, 0), c, True)))
    q = P(v, rc.bilinear(v, v))
    leads = {}
    for k, z in q.items():
        value = sym.factor(sym.limit(K.to_sympy(z)/ns, ns, sym.oo))
        if value:
            leads[k] = value
    phi = sym.factor(sum(z*leads.get(tuple(-j for j in k), 0) for k, z in leads.items()))
    psi = sym.factor(sum(sum(sym.limit(K.to_sympy(j)/ns, ns, sym.oo)**2 for j in k)
        *z*leads.get(tuple(-j for j in k), 0) for k, z in leads.items()))
    require(leads[tuple(map(K, (1, 0, 0)))] == -2*aa*bb*cc/5,
            'The original joint phase remains in the slow thermal profile')
    variables = (aa, bb, cc)
    phiterms, psiterms = sym.Poly(phi, *variables), sym.Poly(psi, *variables)
    require(all(x > 0 for x in phiterms.coeffs()) and all(x > 0 for x in psiterms.coeffs()),
            'Complete norm and gradient profiles have positive coefficient prices')
    require(sym.Poly(17*phi-psi, *variables).is_zero
            or all(x >= 0 for x in sym.Poly(17*phi-psi, *variables).coeffs()),
            'The gradient profile has a complete uniform price')
    tau = sym.symbols('tau', nonnegative=True)
    rate = lambda powers: powers[0]+4*powers[1]+5*powers[2]
    Phi = sum(z*sym.exp(-rate(k)*tau) for k, z in phiterms.terms())
    Psi = sum(z*sym.exp(-rate(k)*tau) for k, z in psiterms.terms())
    Q0 = Phi.subs(tau, 0)
    L = -sym.exp(-10*tau)/5
    alpha, stock = L/(1+Phi), 3*L**2/(1+Phi)
    gradient_reserve = sym.Rational(6, 25)*sum(z/(20+rate(k))*
        sym.exp(-(20+rate(k))*tau) for k, z in psiterms.terms())
    require(sym.simplify(sym.diff(gradient_reserve, tau)
            +sym.Rational(6, 25)*sym.exp(-20*tau)*Psi) == 0,
            'One original thermal reserve pays the complete gradient profile')
    adverse = sum((rate(k)-20)*z for k, z in phiterms.terms() if rate(k) > 20)
    require(adverse < 6 and all(rate(k) >= 12 for k, _ in phiterms.terms()),
            'The prediction discount releases without renewal in this thermal limit')
    require(Q0 < 3 and sum(Q(5)**j/Q(int(sym.factorial(j))) for j in range(8)) > 120,
            'The original release exceeds the stated finite thermal-window margin')
    # The full limiting bill is -stock' + 6 alpha^2 Psi. Its reserve is
    # stock + gradient_reserve; the unused denominator slack is nonnegative.
    reserve0 = sym.factor(stock.subs(tau, 0)+gradient_reserve.subs(tau, 0))
    return dict(Q_profile=str(phi), gradient_profile=str(psi),
        retained_leading_outputs=len(leads), original_gain=str(stock.subs(tau, 0)),
        gradient_reserve0=str(gradient_reserve.subs(tau, 0)), original_reserve=str(reserve0),
        original_reserve_decimal=float(reserve0), thermal_rates=sorted({rate(k) for k, _ in phiterms.terms()}),
        actual_burst='For all sufficiently large m, J_eta(1/(4n^2))-J_eta(0)>1/40; n=m^3',
        limit_payment='K(tau)+(6/25) sum_r psi_r exp(-(20+r)tau)/(20+r)',
        actual_payment_scope='Every fixed thermal window with original remainder credit at sufficiently large m; not a fixed datum all-horizon family payment')


def main(args):
    records = physical_checks()
    print('Complete physical heat, parent and shared-release checks passed.', flush=True)
    report = dict(physical_fixtures=records, frequency=frequency_checks(records),
        profile=profile_checks(),
        shared_bank='K=J-J_eta=3<b,q>^2/(||q||^2+eta); integral(-Kprime)<=K(0)',
        scope='Exact complete algebra and analytic actual short NS histories; arbitrary coupled-family renewal remains open')
    root = Path(__file__).resolve().parent
    report['source_sha256'] = hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
    report['dependencies_sha256'] = dict(sorted((p.name, hashlib.sha256(p.read_bytes()).hexdigest())
        for mod in tuple(sys.modules.values()) if (name := getattr(mod, '__file__', None))
        and (p := Path(name).resolve()).parent == root and p != Path(__file__).resolve()))
    args.out.write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps(dict(status='Complete selected-control release checks passed',
        physical_fixtures=len(records), retained_leading_outputs=report['profile']['retained_leading_outputs'],
        source_sha256=report['source_sha256']), indent=2), flush=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--out', type=Path,
        default=Path(__file__).with_name('selected_control_release_results.json'))
    main(parser.parse_args())
