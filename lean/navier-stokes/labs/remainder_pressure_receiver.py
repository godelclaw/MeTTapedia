#!/usr/bin/env python3
"""Pressure-aware channel payment and the actual remainder's first return.

Complete Fourier operators retain both evolving parents, the canonical
pressure, its adjoint receiver and viscosity. Original kinetic history
pays the new channel price. The stochastic identification, energy bounds
and smooth local transfer are analytic, not new Lean PDE theorems. The
ordinary pressure, extra pressure-parent and full-history payment stay open.
"""
import argparse
from collections import Counter
from fractions import Fraction as Q
from math import factorial
import hashlib
import json
from pathlib import Path
import sys

import sympy as sym
import axis_return_payment as a

f, rc, old, cc, se = a.f, a.rc, a.old, a.cc, a.pr.se
bh = cc.ctr.bh
require, add, scaled, pair = a.require, a.add, a.scaled, a.pair
ROOT = Path(__file__).resolve().parent
AXIS_PIN = '2506a5ac96b270e03907711782403d6eda99425e80fa9b4a3dd3d24215c51c9f'
PRESSURE_FIRST = Q(1403078986747, 1126086072356044800)
JOINT_FIRST = Q(706128819495773917, 79844194555345059840000)
RECHARGE_FIRST = Q(1691675646868927, 467837077472724960000)
BERNOULLI_FIRST = (JOINT_FIRST-PRESSURE_FIRST)/3


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def inputs():
    path = ROOT/'axis_return_payment_results.json'
    require(digest(path) == AXIS_PIN,
            'RPR1: the accepted full channel-return receipt retains its bytes')
    record = json.loads(path.read_text())
    require(digest(ROOT/'axis_return_payment.py') == record['source_sha256'],
            'RPR1: the accepted complete physical source is unchanged')
    for name, pin in record['dependencies_sha256'].items():
        require(Path(name).name == name and digest(ROOT/name) == pin,
                'RPR1: every complete mathematical dependency retains its bytes')
    a.inputs()
    return record


def dp(r, tangent):
    return f.tensor_pressure(a.pr.tensor_add(f.tensor(r, tangent),
                                           f.tensor(tangent, r)))


def scalar_pair(x, y):
    return cc.ctr.pc.scalar_pair(x, y)


def receiver(r):
    square, p = f.dot(r, r), old.pressure(r)
    head = f.add(f.scale(Q(1, 2), square), p)
    return add(a.pr.receiver(r), [f.mul(f.scale(6, head), row) for row in r],
               scaled(12, f.matvec(bh.adjoint(head), r)))


def physical_fixture(name, U, w, nu):
    v, r = cc.axis(w), cc.mixed(w)
    u, K = add(U, w), add(U, v)
    for field in (u, U, w, v, r, K):
        require(not rc.divergence(field) and all(f.ORIGIN not in row for row in field),
                'RPR2: full actual initial fields are incompressible and mean-zero')
        require(all(row.get(tuple(-d for d in k), 0)
                    == f.QQ_I(f.QQ_I.convert(z).x, -f.QQ_I.convert(z).y)
                    for row in field for k, z in row.items()),
                'RPR2: every complete initial field has Hermitian reality')
    N = rc.bilinear(r, r)
    W = cc.mixed(add(rc.bilinear(K, r), rc.bilinear(r, K),
        rc.bilinear(v, v), rc.bilinear(U, v), rc.bilinear(v, U)))
    internal = add(W, scaled(-1, cc.axis(N)))
    L = add(N, internal)
    heat = scaled(nu, [f.lap(row) for row in r])
    rt = add(heat, L)
    rc.equal_vectors(rt, cc.mixed(add(old.rhs(u, nu), scaled(-1, old.rhs(U, nu)))),
            'RPR2: the full tangent is the actual unforced two-fluid NS difference')
    square, p = f.dot(r, r), old.pressure(r)
    H = f.add(f.scale(Q(1, 2), square), p)
    grad = f.jac(r)
    tensor_grad = [[f.add(*(f.mul(grad[i][j], grad[k][j]) for j in range(3)))
                    for k in range(3)] for i in range(3)]
    rho = f.trace(tensor_grad)
    pressure_source = f.tensor_pressure(a.pr.tensor_add(f.tensor(r, L),
        f.tensor(L, r), [[f.scale(-2*nu, z) for z in row] for row in tensor_grad]))
    pt = dp(r, rt)
    f.equal(pt, se.sp.old.pressure_cross(r, rt),
            'RPR2: both full tensor legs agree with the independent pressure variation')
    f.equal(f.add(pt, f.scale(-nu, f.lap(p))), pressure_source,
            'RPR2: complete quadratic pressure evolution retains its viscous covariance')
    ht = f.add(f.dot(r, rt), pt)
    S = f.add(pressure_source, f.scale(-nu, rho), f.dot(r, internal))
    f.equal(f.add(ht, f.adv(r, H), f.scale(-nu, f.lap(H))), S,
            'RPR2: the actual material head has the stated stochastic scalar source')
    full_fluid_source = f.add(S, f.adv(K, H))
    f.equal(f.add(ht, f.adv(u, H), f.scale(-nu, f.lap(H))), full_fluid_source,
            'RPR2: the actual full-fluid stochastic drift retains all parent transport')
    require(not scalar_pair(H, f.adv(K, H)),
            'RPR2: parent transport cancels spatial head-energy work without leaving the pathwise source')
    psi, chi = a.pr.receiver(r), receiver(r)
    rc.equal_vectors(chi, bh.gradient(r),
            'RPR2: the complete pressure adjoint agrees with the independent stock receiver')

    def Bvariation(tangent):
        return 2*scalar_pair(H, f.add(f.dot(r, tangent), dp(r, tangent)))

    def Jvariation(tangent):
        value = pair(psi, tangent)+3*Bvariation(tangent)
        require(value == pair(chi, tangent),
                'RPR2: full pressure-parent and velocity variations reconstruct the receiver')
        return value

    Pr, I = pair(psi, N), Jvariation(N)
    Qchi = pair(chi, cc.axis(N))
    Wc, Bparent = pair(psi, W), Bvariation(W)
    _, F, Ds, direction = old.quartic(r)
    Z = direction+Ds/4
    Dr = nu*(Ds/2+Z)
    gradH2 = pair(f.grad(H), f.grad(H))
    DJ = Dr+6*nu*gradH2
    thermal = -6*nu*scalar_pair(H, f.add(rho, f.scale(2, f.tensor_pressure(tensor_grad))))
    require(Jvariation(heat)+DJ == thermal
            and Jvariation(rt)+DJ == I+Wc+3*Bparent-Qchi+thermal,
            'RPR2: the full balance retains pressure parents, projection return and all diffusion')
    require(Bvariation(rt)+2*nu*gradH2 == 2*scalar_pair(H, S),
            'RPR2: spatial stochastic-source work reconstructs the exact head energy balance')
    records, conditional = [], 0
    for j in range(3):
        q = a.conditional_profile(chi, j)
        stress = a.conditional_profile([f.mul(r[i], r[j]) for i in range(3)], j)
        work = pair([f.diff(row, j) for row in q], stress)
        require(work == pair(chi, cc.axis(N, j)),
                'RPR2: transverse full conditional means reconstruct every new channel work')
        conditional += work
        records.append(dict(axis=j, full_receiver_modes=cc.mode_count(q),
            full_stress_modes=cc.mode_count(stress),
            retained_stress_mean=any(f.ORIGIN in row for row in stress), work=str(work)))
    require(conditional == Qchi and Qchi,
            'RPR2: nonzero complete pressure-aware channel work is exercised')
    B = bh.rational(scalar_pair(H, H))
    adj = bh.adjoint(H)
    adj2 = bh.rational(sum(scalar_pair(z, z) for row in adj for z in row))
    require(adj2 <= B and B <= 3*F/4,
            'RPR2: complete adjoint and Bernoulli norms meet their analytic contractions')
    for j in range(3):
        dadj2 = bh.rational(sum(scalar_pair(f.diff(z, j), f.diff(z, j))
                               for row in adj for z in row))
        require(dadj2 <= bh.rational(scalar_pair(f.diff(H, j), f.diff(H, j))),
                'RPR2: each complete pressure-adjoint derivative has its full L2 contraction')
    force = cc.mixed(scaled(Q(2, 7), f.fixture()))
    forced_pt = dp(r, add(rt, force))
    f.equal(f.add(forced_pt, f.scale(-1, pt)), dp(r, force),
            'RPR2: an added fluid force contributes its full pressure variation')
    forced_source = f.add(S, dp(r, force), f.dot(r, force))
    forced_ht = f.add(f.dot(r, add(rt, force)), forced_pt)
    f.equal(f.add(forced_ht, f.adv(r, H), f.scale(-nu, f.lap(H))), forced_source,
            'RPR2: stochastic scalar identification does not silently discard external forcing')
    return dict(name=name, nu=str(nu), mixed_modes=cc.mode_count(r),
        full_tangent_modes=cc.mode_count(rt), quartic=str(F), bernoulli_square=str(B),
        joint_stock=str(F/4+3*B), complete_diffusion=str(DJ), intrinsic_joint=str(I),
        priced_cubic_parent=str(Wc), unpaid_pressure_parent=str(3*Bparent),
        complete_channel_work=str(Qchi), thermal_release=str(thermal),
        complete_stock_rate=str(Jvariation(rt)), channels=records)


def physical_checks():
    seed = f.fixture()
    r = add(cc.mixed(seed), scaled(Q(1, 29), cc.mixed(rc.bilinear(seed, seed))))
    v = old.original(Q(2, 3), 0, Q(-1, 4))
    U = old.original(Q(3, 2), 0, Q(-2, 3))
    return [physical_fixture('joint_phase_'+str(phase), U, add(v, scaled(phase, r)), Q(2, 7))
            for phase in (1, -1)]+[physical_fixture('zero_reference', [{}, {}, {}],
                                                  add(v, r), Q(3, 11))]


def exact_prices():
    M, G, z, h, nu, eps = sym.symbols('M G z h nu epsilon', positive=True)
    A1, A2 = 3*sym.sqrt(3)*M**3, 12*sym.pi*M*M*G
    psi_squares = (sym.sqrt(eps*nu/2)*z-A1/sym.sqrt(2*eps*nu))**2
    psi_squares += (sym.sqrt(eps*nu/2)*z-A2/sym.sqrt(2*eps*nu))**2
    ell = 27*M**6/(2*eps*nu)+72*sym.pi**2*M**4*G**2/(eps*nu)
    require(sym.expand(psi_squares-(eps*nu*z*z+ell-(A1+A2)*z)) == 0,
            'RPR3: the cubic receiver keeps the accepted diffusion price')
    B1, B2 = 18*sym.sqrt(3)*M**3, 72*sym.pi*M*M*G
    head_squares = (sym.sqrt(3*eps*nu)*h-B1/(2*sym.sqrt(3*eps*nu)))**2
    head_squares += (sym.sqrt(3*eps*nu)*h-B2/(2*sym.sqrt(3*eps*nu)))**2
    require(sym.expand(head_squares-(6*eps*nu*h*h+6*ell-(B1+B2)*h)) == 0,
            'RPR3: both full pressure-head derivative legs use their stated diffusion fraction')
    j, b = sym.symbols('sqrtJ sqrtB', nonnegative=True)
    k = M*M/2
    bracket = sym.sqrt(3)*M*M*G+4*sym.pi*M*G*G
    gamma = 18*G+24*sym.sqrt(3)*sym.pi*G*G/M
    slack = gamma*((j-k)**2+2*k*(j-sym.sqrt(3)*b))
    require(sym.expand(gamma*(j*j+k*k)-18*b*bracket-slack) == 0,
            'RPR3: J>=3B and the original kinetic scale pay the remaining pressure receiver growth')
    H, Q0 = sym.symbols('H Q0', positive=True)
    Lambda = 27*H*M**6/(2*eps*nu)+72*sym.pi**2*M**4*Q0/(eps*nu**2)
    require(sym.simplify(7*Lambda.subs(eps, sym.Rational(1, 4))
                       -(378*H*M**6/nu+2016*sym.pi**2*M**4*Q0/nu**2)) == 0,
            'RPR3: the entire pressure-aware quarter-diffusion allowance is original and finite')
    L, s0, s1, s2 = sym.symbols('Lambda spent0 spent1 spent2')
    require(sym.expand((L-s0)-(L-s2)-((s1-s0)+(s2-s1))) == 0,
            'RPR3: compatible seams retain one original pressure-aware bank and its spent history')
    require(BERNOULLI_FIRST > 0 and RECHARGE_FIRST > 0
            and 10*PRESSURE_FIRST-JOINT_FIRST == RECHARGE_FIRST
            and PRESSURE_FIRST-BERNOULLI_FIRST/3 == RECHARGE_FIRST/9,
            'RPR3: every weight in the known coercive head-stock range has positive original first work')
    return dict(receiver='chi=|r|^2r+6Hr+12(T*H)r; J=F_r/4+3||H||2^2',
        full_profile_derivative='||partial_j q_j||1<=3M sqrt(Z_j)+18M||partial_jH||2+18||H||2 G_j',
        full_return='abs Q_chi<=epsilon(D_r+6nu||gradH||2^2)+7ell_epsilon+gamma(J+kappa)',
        growth_price='gamma=18G+24sqrt(3)pi G^2/M; kappa=M^4/4',
        original_growth_cap='Gamma_H=18sqrt(HQ/nu)+24sqrt(3)pi Q/(Mnu)',
        carried_discount='beta*=exp(-integral(c+gamma)); exp(-(B_H+Gamma_H))<=beta*<=1; c is the accepted complete cubic-parent price',
        nonnegative_bank='R_chi=7Lambda_epsilon,H-integral beta*7ell_epsilon>=0',
        complete_balance='[beta*(J+kappa)+R_chi] prime+beta*[(1/2-epsilon)D_r+6(1-epsilon)nu||gradH||2^2]<=beta*[I+3DB[W]+H_heat]',
        quarter_allowance='378HM^6/nu+2016pi^2M^4Q/nu^2',
        remaining_quarter_diffusion='D_r/4+(9/2)nu||gradH||2^2',
        not_upgraded='Only <|r|^2r,W> is paid by the preceding coherent-coupling estimate. The complete additional pressure-parent work 3DB[W] is retained and OPEN.',
        conditional_continuation='ONE full-original R_H and theta<1 must pay the remaining signed RHS against theta times the remaining diffusion on ALL same-datum prefixes. Then J(T)+kappa<=exp(B_H+Gamma_H)[J0+kappa+7Lambda+max(R_H,0)].',
        stochastic_identification='For b=|r|^2/2+p, (partial_t+r.grad-nuDelta)b=S_b=(partial_t-nuDelta)p-nu|grad r|^2+r.Jsrc. The full-fluid source is S_b^u=S_b+K.grad b. Then b(t,x)=E[b(0,X_t)+integral_0^t S_b^u(t-s,X_s)ds], dX_s=-u(t-s,X_s)ds+sqrt(2nu)dW_s. All actual pressure and parent sources remain.',
        trust='Actual energy, circle variation, L2 multiplier contractions, Cauchy/Young, Ito representation and local-to-continuation transfer analytic. No new Lean PDE certification.')


def birth_rows(R):
    ser = se.Series(3)
    square, pressure, N = ser.dot(R, R), ser.pressure(R, R), ser.bilinear(R, R)
    head = [f.add(f.scale(Q(1, 2), x), y) for x, y in zip(square, pressure)]
    Pr = ser.pair(square, ser.dot(R, N))
    Bdir = ser.combine((4, ser.pair(head, ser.pressure(R, N))))
    I = ser.combine((1, Pr), (3, Bdir))
    independent = ser.variation(R, N)
    require(all(not (x-y) for x, y in zip(I, independent)),
            'RPR4: complete original adjoint variation agrees with the independently expanded stock')
    recharge = ser.combine((9, Pr), (-3, Bdir))
    return dict(ordinary_pressure=Pr, bernoulli_square_work=Bdir,
                intrinsic_joint=I, thermal_recharge=recharge), pressure


def original_birth(accepted):
    ring = f.QQ_I.poly_ring('A', 'B', 'C', 'nu')
    A, B, C, nu = ring.gens
    U0 = add(scaled(A, old.original(1, 0, 0)), scaled(C, old.original(0, 0, 1)))
    u0 = add(U0, scaled(B, old.original(0, 1, 0)))
    u, U = old.coefficient_jets(u0, nu, 5), old.coefficient_jets(U0, nu, 5)
    complete = [cc.mixed(add(row, scaled(-1, ref))) for row, ref in zip(u, U)]
    require(not any(complete[0]) and not any(complete[1]),
            'RPR4: the reached remainder starts at actual time order two, without a hidden initial seed')
    rows, pressure = birth_rows(complete[2:6])
    amplitude = A**6*B**6*C**6
    expected = dict(ordinary_pressure=PRESSURE_FIRST, bernoulli_square_work=BERNOULLI_FIRST,
                    intrinsic_joint=JOINT_FIRST, thermal_recharge=RECHARGE_FIRST)
    for name, coeff in expected.items():
        require(all(not z for z in rows[name][:3])
                and not (rows[name][3]-amplitude*f.QQ_I(coeff)),
                'RPR4: every independent finite amplitude and viscosity obeys the full '+name+' law')
    show = lambda z: str(sym.factor(ring.to_sympy(ring.convert(z))))
    formal = {name:list(map(show, row)) for name, row in rows.items()}
    require(all(sym.expand(sym.sympify(x)-sym.sympify(y)) == 0 for x, y in
        zip(formal['ordinary_pressure'], accepted['original_channel_birth']['ordinary_pressure'])),
            'RPR4: the unpaid ordinary pressure birth is unchanged from the accepted actual history')
    fixtures = []
    parameters = tuple(map(ring.to_sympy, ring.gens))
    for amps, viscosity in [((1, 1, 1), Q(1, 500)), ((3, 1, 1), Q(1, 5000)),
            ((2, -1, 3), Q(2, 7)), ((Q(-1, 4), Q(3, 5), 2), Q(3, 7)),
            ((0, 2, 3), Q(1, 5)), ((2, 0, 3), Q(2, 7)), ((2, 3, 0), Q(3, 7))]:
        uu, _ = se.sp.cy.velocity_time_jets(old.original(*amps), viscosity, 5)
        UU, _ = se.sp.cy.velocity_time_jets(old.original(amps[0], 0, amps[2]), viscosity, 5)
        rr = [scaled(Q(1, factorial(n)), cc.mixed(add(row, scaled(-1, ref))))
              for n, (row, ref) in enumerate(zip(uu, UU))]
        fixed, _ = birth_rows(rr[2:6])
        substitution = dict(zip(parameters, (*map(Q, amps), viscosity)))
        for name, values in fixed.items():
            require(all(sym.expand(sym.sympify(x).subs(substitution)-bh.rational(y)) == 0
                        for x, y in zip(formal[name], values)),
                    'RPR4: independent full NS derivative recurrence reconstructs '+name)
        fixtures.append(dict(amplitudes=list(map(str, amps)), nu=str(viscosity),
            complete_remainder_modes=list(map(cc.mode_count, rr)),
            coefficients={name:list(map(str, values)) for name, values in fixed.items()}))
    mixed_key = min(k for k in pressure[1] if all(d > 0 for d in k))
    return dict(degrees=list(range(10, 14)), formal=formal, independent_fixtures=fixtures,
        complete_remainder_modes=list(map(cc.mode_count, complete)),
        pressure_degrees=list(range(4, 8)),
        pressure_support_by_coordinate_count=[dict(Counter(str(sum(d != 0 for d in k))
                                                          for k in row)) for row in pressure],
        first_fully_mixed_pressure=dict(degree=5, wavevector=list(mixed_key),
                                      coefficient=show(pressure[1][mixed_key])),
        failed_claim='The reached remainder retains favorable intrinsic work for E_r+lambda||H||2^2 throughout the known coercive weight range lambda>=-1/3.',
        actual_local_scope='For every fixed nonzero independent A,B,C and nu>0, all displayed intrinsic leading coefficients are positive on a sufficiently short actual smooth unforced interval. At fixed nu diffusion dominates as t approaches zero; a uniform short NS/Euler interval followed by sufficiently small positive nu refutes instantaneous zero-allowance diffusion payment of this intrinsic joint cost. Transfer analytic.',
        not_refuted='A finite full-original history allowance, a stronger cap on a narrower evolving geometry, other joint corrections, or unforced regularity. No late return or singularity is certified.')


def dependency_pins():
    return dict(sorted((p.name, digest(p)) for mod in tuple(sys.modules.values())
        if (name := getattr(mod, '__file__', None)) and (p := Path(name).resolve()).parent == ROOT
        and p != Path(__file__).resolve()))


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--write', action='store_true')
    parser.add_argument('--out', type=Path,
                        default=Path(__file__).with_name('remainder_pressure_receiver_results.json'))
    args = parser.parse_args()
    accepted = inputs()
    report = dict(status='Complete pressure-aware channel payment; positive actual mixed joint return',
        input_receipt_sha256=AXIS_PIN, physical_fixtures=physical_checks(),
        exact_prices=exact_prices(), original_birth=original_birth(accepted),
        pressure_aware_channel_paid=True, ordinary_pressure_history_paid=False,
        extra_pressure_parent_history_paid=False, full_independent_family_closed=False,
        general_data_closed=False, new_Lean_declarations=False, new_axioms=False,
        source_sha256=digest(Path(__file__)),
        trust='Exact full operator/adjoint/viscous/source identities, original NS jets and original price algebra. Actual stochastic identification, energy history, nonnegative bank and local physical transfer analytic, not new Lean PDE theorems.')
    report['dependencies_sha256'] = dependency_pins()
    if args.write:
        args.out.write_text(json.dumps(report, indent=2)+'\n')
    else:
        require(json.loads(args.out.read_text()) == report,
                'RPR1--RPR4: all actual fields, original prices, histories and source pins replay')
    print(json.dumps(dict(status=report['status'], pressure_aware_channel_paid=True,
        ordinary_pressure_history_paid=False, extra_pressure_parent_history_paid=False,
        full_independent_family_closed=False), indent=2), flush=True)


if __name__ == '__main__':
    main()
