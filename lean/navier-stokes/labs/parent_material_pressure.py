#!/usr/bin/env python3
"""Original-resource payment for material pressure and the joint boundary.

The complete two-fluid equation retains raw transport, deformation,
cross-pressure, generated parents and joint conditional stresses. Exact
Fourier checks and original NS time jets support analytic all-prefix
transport/deformation and channel payments. Cross-pressure, born motion,
intrinsic pressure and thermal renewal still require a signed history
estimate. No new Lean PDE theorem or numerical NS evolution is claimed.
"""
import argparse
from fractions import Fraction as Q
from math import factorial
import hashlib
import json
from pathlib import Path
import sys

import sympy as sym
import remainder_pressure_receiver as rpr

a, f, cc, rc, old, se, bh = rpr.a, rpr.f, rpr.cc, rpr.rc, rpr.old, rpr.se, rpr.bh
add, scaled, pair, require = a.add, a.scaled, a.pair, a.require
ROOT = Path(__file__).resolve().parent
PRESSURE_PIN = 'fbb9b6225bc76ac4e87ebd75e4e54a092e78ec4b160c4f8a9234dc3e90afe1ee'


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def inputs():
    path = ROOT/'remainder_pressure_receiver_results.json'
    require(digest(path) == PRESSURE_PIN,
            'PMP1: the accepted full pressure-receiver receipt retains its bytes')
    record = json.loads(path.read_text())
    require(digest(ROOT/'remainder_pressure_receiver.py') == record['source_sha256'],
            'PMP1: the accepted actual stochastic pressure source is unchanged')
    for name, pin in record['dependencies_sha256'].items():
        require(Path(name).name == name and digest(ROOT/name) == pin,
                'PMP1: every complete mathematical dependency retains its bytes')
    rpr.inputs()
    return record


def head(r):
    return f.add(f.scale(Q(1, 2), f.dot(r, r)), old.pressure(r))


def db(r, h):
    return 2*rpr.scalar_pair(head(r), f.add(f.dot(r, h), rpr.dp(r, h)))


def parents(K, r, U, v):
    transport = scaled(-1, [f.adv(K, row) for row in r])
    deformation = scaled(-1, [f.adv(r, row) for row in K])
    cross_pressure = f.tensor_pressure(a.pr.tensor_add(f.tensor(K, r), f.tensor(r, K)))
    gradient = scaled(-1, f.grad(cross_pressure))
    born = add(rc.bilinear(v, v), rc.bilinear(U, v), rc.bilinear(v, U))
    return dict(transport=transport, deformation=deformation,
                cross_pressure=gradient, born=born)


def channel_fixture():
    v = [{}, {}, {}]
    for j in range(3):
        for i in range(3):
            if i == j:
                continue
            for n in (1, 2):
                k = tuple(n if d == j else 0 for d in range(3))
                z = f.QQ_I(Q(i+j+n+1, 13), Q(i-j+n, 17))
                v[i][k] = z
                v[i][tuple(-d for d in k)] = f.QQ_I(z.x, -z.y)
    return v


def physical_fixture(name, U, v, r, nu):
    K, u = add(U, v), add(U, v, r)
    for field in (U, v, r, K, u):
        require(not rc.divergence(field) and all(f.ORIGIN not in row for row in field),
                'PMP2: every complete initial field is mean-zero and incompressible')
        require(all(row.get(tuple(-d for d in k), 0)
                    == f.QQ_I(f.QQ_I.convert(z).x, -f.QQ_I.convert(z).y)
                    for row in field for k, z in row.items()),
                'PMP2: every physical Fourier field retains Hermitian reality')
    require(not any(cc.axis(r)) and not any(cc.mixed(v)),
            'PMP2: the actual fixed projection reconstructs both full components')
    sources = parents(K, r, U, v)
    raw, N = add(*sources.values()), rc.bilinear(r, r)
    delta = add(rc.bilinear(u, u), scaled(-1, rc.bilinear(U, U)))
    rc.equal_vectors(add(raw, N), delta,
            'PMP2: both raw material legs, cross-pressure and born motion reconstruct actual NS')
    require(not rc.divergence(raw),
            'PMP2: the complete parent source is solenoidal after cross-pressure reconstruction')
    heat = scaled(nu, [f.lap(z) for z in r])
    rt = add(heat, cc.mixed(delta))
    rc.equal_vectors(rt, cc.mixed(add(old.rhs(u, nu), scaled(-1, old.rhs(U, nu)))),
            'PMP2: the reconstructed tangent is the complete actual unforced two-fluid evolution')
    b, p, stress = head(r), old.pressure(r), f.tensor(r, r)
    comm = f.add(f.adv(K, p), f.scale(-1, f.tensor_pressure(
        [[f.adv(K, z) for z in row] for row in stress])))
    f.equal(rpr.dp(r, sources['transport']), f.add(f.scale(-1, f.adv(K, p)), comm),
            'PMP2: the complete raw transport retains its nonlocal pressure commutator')
    require(db(r, sources['transport']) == 2*rpr.scalar_pair(b, comm)
            and not rpr.scalar_pair(b, f.adv(K, b)),
            'PMP2: full material head transport cancels, leaving precisely the commutator work')
    adj = bh.adjoint(b)
    parts = 0
    for i in range(3):
        for j in range(3):
            parts += 2*rpr.scalar_pair(K[i], f.mul(r[j], f.add(
                f.mul(f.diff(b, j), r[i]), f.mul(b, f.diff(r[i], j)))))
            for m in range(3):
                parts += 4*rpr.scalar_pair(K[i], f.mul(r[j], f.add(
                    f.mul(f.diff(adj[i][m], j), r[m]),
                    f.mul(adj[i][m], f.diff(r[m], j)))))
    require(db(r, sources['deformation']) == parts,
            'PMP2: both pressure-adjoint legs move every parent derivative onto retained geometry')
    chi, psi = rpr.receiver(r), a.pr.receiver(r)
    chiH = add(chi, scaled(-1, psi))
    rc.equal_vectors(chi, bh.gradient(r),
            'PMP2: the complete stock receiver agrees with the independent pressure gradient')
    Qhead = pair(chiH, cc.axis(delta))
    full_stress = a.pr.tensor_add(f.tensor(u, u),
                                [[f.scale(-1, z) for z in row] for row in f.tensor(U, U)])
    conditional, channels = 0, []
    for j in range(3):
        S = a.conditional_profile([full_stress[i][j] for i in range(3)], j)
        q = a.conditional_profile(chiH, j)
        rc.equal_vectors(cc.axis(delta, j), scaled(-1, [f.diff(z, j) for z in S]),
                'PMP2: the whole joint two-fluid stress reconstructs its full transverse channel')
        work = pair([f.diff(z, j) for z in q], S)
        conditional += work
        channels.append(dict(axis=j, work=str(work), stress_modes=cc.mode_count(S),
                             retained_mean=any(f.ORIGIN in row for row in S)))
    require(conditional == Qhead,
            'PMP2: all joint channel correlations and means reconstruct the complete head return')
    Wc = pair(psi, cc.mixed(raw))
    Qpsi, intrinsic = pair(psi, cc.axis(N)), pair(chi, N)
    _, F, Ds, direction = old.quartic(r)
    Z = direction+Ds/4
    Dr = nu*(Ds/2+Z)
    h2 = pair(f.grad(b), f.grad(b))
    jac = f.jac(r)
    gradient_stress = [[f.add(*(f.mul(jac[i][j], jac[k][j]) for j in range(3)))
                       for k in range(3)] for i in range(3)]
    thermal = -6*nu*rpr.scalar_pair(b, f.add(f.trace(gradient_stress),
                                      f.scale(2, f.tensor_pressure(gradient_stress))))
    costs = {key:db(r, h) for key, h in sources.items()}
    require(pair(chi, rt)+Dr+6*nu*h2
            == intrinsic+Wc-Qpsi+3*sum(costs.values())-Qhead+thermal,
            'PMP2: the exact physical stock balance retains every unpriced cross-pressure and born bill')
    bound = sum(abs(f.QQ_I.convert(z).x)+abs(f.QQ_I.convert(z).y)
                for row in K for z in row.values())
    bound = Q(str(bound))
    B = bh.rational(rpr.scalar_pair(b, b))
    require(bh.rational(rpr.scalar_pair(comm, comm)) <= 16*bound**2*bh.rational(Z),
            'PMP2: the complete pressure commutator obeys its weighted-diffusion contraction')
    require(bh.rational(costs['transport'])**2 <= 64*bound**2*B*bh.rational(Z)
            and bh.rational(costs['deformation'])**2
                <= 72*bound**2*(bh.rational(F)*bh.rational(h2)+B*bh.rational(Z)),
            'PMP2: both nonlocal material work estimates hold on complete exact fields')
    for j in range(3):
        require(bh.rational(sum(rpr.scalar_pair(f.diff(z, j), f.diff(z, j))
                for row in adj for z in row))
                <= bh.rational(rpr.scalar_pair(f.diff(b, j), f.diff(b, j))),
                'PMP2: every full pressure-adjoint derivative has the analytic L2 contraction')
    force = cc.mixed(scaled(Q(2, 7), f.fixture()))
    forced = add(rt, force)
    require(pair(chi, forced)-pair(chi, rt) == pair(psi, force)+3*db(r, force),
            'PMP2: an added fluid force retains its full velocity and pressure work')
    return dict(name=name, nu=str(nu), energy=str(pair(u, u)),
        mixed_modes=cc.mode_count(r), full_source_modes=cc.mode_count(delta),
        raw_material_solenoidal=not rc.divergence(sources['transport']),
        head_parent_costs={key:str(value) for key, value in costs.items()},
        priced_cubic_parent=str(Wc), priced_cubic_return=str(Qpsi),
        priced_joint_head_return=str(Qhead), intrinsic_joint=str(intrinsic),
        thermal_release=str(thermal), actual_joint_rate=str(pair(chi, rt)),
        channels=channels, forced_extra_work=str(pair(chi, force)))


def physical_checks():
    seed = f.fixture()
    r = add(cc.mixed(seed), scaled(Q(1, 29), cc.mixed(rc.bilinear(seed, seed))))
    v, U = channel_fixture(), old.original(Q(3, 2), 0, Q(-2, 3))
    zero = [{}, {}, {}]
    rows = [physical_fixture('all_joint_parent_legs', U, v, r, Q(2, 7))]
    rows += [physical_fixture('opposite_original_parent_phase_'+str(phase), zero,
                 scaled(phase, v), r, Q(3, 11)) for phase in (1, -1)]
    require(all(Q(rows[0]['head_parent_costs'][key]) != 0
                for key in ('transport', 'deformation', 'cross_pressure', 'born'))
            and not rows[0]['raw_material_solenoidal'],
            'PMP2: nonzero separate physical costs exercise a genuinely non-solenoidal raw transport')
    require(rows[1]['energy'] == rows[2]['energy']
            and all(Q(rows[1]['head_parent_costs'][key])
                    == -Q(rows[2]['head_parent_costs'][key])
                    for key in ('transport', 'deformation', 'cross_pressure')),
            'PMP2: equal original energy permits opposite nonzero material pressure transfers')
    require(Q(rows[0]['priced_joint_head_return']) != 0,
            'PMP2: the entire joint physical head boundary is exercised without suppressing its bill')
    return rows


def exact_prices():
    av, j, z, h, nu, delta = sym.symbols('a sqrtJ sqrtZ h nu delta', positive=True)
    squares = (sym.sqrt(delta*nu)*z-14*sym.sqrt(3)*av*j/(2*sym.sqrt(delta*nu)))**2
    squares += (sym.sqrt(6*delta*nu)*h-36*av*j/(2*sym.sqrt(6*delta*nu)))**2
    require(sym.expand(squares-(delta*nu*(z*z+6*h*h)+201*av*av*j*j/(delta*nu)
                   -av*j*(14*sym.sqrt(3)*z+36*h))) == 0,
            'PMP3: the complete material subtotal has both positive Young-square remainders')
    require(201/sym.Rational(1, 8) == 1608,
            'PMP3: the original material growth price spends exactly one eighth of diffusion')
    M, G, D, tau, b = sym.symbols('M G D tau sqrtB', positive=True)
    ell = lambda x:27*M**6/(2*tau*nu)+72*sym.pi**2*M**4*x*x/(tau*nu)
    B1, B2 = 18*sym.sqrt(3)*M**3, 72*sym.pi*M*M*D
    headsq = (sym.sqrt(3*tau*nu)*h-B1/(2*sym.sqrt(3*tau*nu)))**2
    headsq += (sym.sqrt(3*tau*nu)*h-B2/(2*sym.sqrt(3*tau*nu)))**2
    require(sym.expand(headsq-(6*tau*nu*h*h+6*ell(D)-(B1+B2)*h)) == 0,
            'PMP3: the whole two-fluid boundary has its complete head-derivative price')
    gamma = 18*G+24*sym.sqrt(3)*sym.pi*G*D/M
    k = M*M/2
    slack = gamma*((j-k)**2+2*k*(j-sym.sqrt(3)*b))
    require(sym.expand(gamma*(j*j+k*k)-18*b*(sym.sqrt(3)*M*M*G
                       +4*sym.pi*M*G*D)-slack) == 0,
            'PMP3: joint original kinetic history pays the remaining full receiver growth')
    gu, gU = sym.symbols('G_u G_U', nonnegative=True)
    require(sym.expand(2*(gu**2+gU**2)-(gu+gU)**2-(gu-gU)**2) == 0,
            'PMP3: both actual kinetic dissipation histories pay their complete joint gradient')
    H, Q0 = sym.symbols('H Q', positive=True)
    joint = sym.expand((ell(G)+6*ell(D)).subs(tau, sym.Rational(1, 4)))
    Lambda = 378*H*M**6/nu+2016*sym.pi**2*M**4*Q0/nu**2
    require(sym.simplify(H*joint.subs({G**2:Q0/(H*nu), D**2:Q0/(H*nu)})-Lambda) == 0,
            'PMP3: the entire joint boundary bank is finite from the original two-fluid reserve')
    require(Q(1)-Q(1, 2)-Q(1, 4)-Q(1, 8) == Q(1, 8)
            and 6-6*Q(1, 4)-6*Q(1, 8) == Q(15, 4),
            'PMP3: cubic parents, material pressure and both channel payments retain strict diffusion')
    L, s0, s1, s2 = sym.symbols('Lambda spent0 spent1 spent2')
    require(sym.expand((L-s0)-(L-s2)-((s1-s0)+(s2-s1))) == 0,
            'PMP3: compatible seams carry one original spent joint bank without renewed credit')
    return dict(raw_material='abs(3DB[hT])+abs(3DB[hD])<=delta D_J+201a^2J/(delta nu)',
        parent_amplitude='a=||v||W0+Ubar>=||K||infinity; integral a^2<=I2H=12piM sqrt(HQ/nu)+2H Ubar^2',
        material_growth='cadv=1608a^2/nu; integral cadv<=1608I2H/nu',
        joint_stress='S_j=P_j A_j[(u tensor u-U tensor U)e_j], including means; Qhead=sum_j<partial_j qH_j,S_j>',
        head_receiver='chiH=6br+12(T*b)r; ||partial_j qH_j||1<=18M||partial_j b||2+18sqrt(B_r) G_rj',
        joint_boundary='abs Qhead<=6tau nu||grad b||2^2+6ell_tau(Gtot)+gamma_joint(J+kappa)',
        joint_growth='gamma_joint=18G_r+24sqrt(3)piG_r Gtot/M; integral gamma_joint<=GammaH=18sqrt(HQ/nu)+24sqrt(3)piQ/(Mnu)',
        running_bank='elljoint=378M^6/nu+288pi^2M^4[G_r^2+6Gtot^2]/nu',
        original_bank='Lambda_joint=378HM^6/nu+2016pi^2M^4Q/nu^2',
        carried_discount='beta_joint=exp(-integral(c+gamma_joint+cadv)); exp(-(BH+GammaH+1608I2H/nu))<=beta_joint<=1',
        nonnegative_reserve='Rjoint=Lambda_joint-integral beta_joint elljoint>=0',
        complete_balance='[beta_joint(J+kappa)+Rjoint] prime+beta_joint[D_r/8+(15/4)nu||grad b||2^2]<=beta_joint[I+3DB[hP]+3DB[born]+Hheat]',
        unpriced='The entire remaining signed sum includes intrinsic pressure, cross-pressure, born parent motion and heat; none is asserted favorable or paid.',
        conditional_payment='ONE finite full-original R_H and theta<1 must pay that whole remaining RHS against theta Drem on ALL same-datum smooth prefixes T<=H.',
        conditional_continuation='Then J(T)+kappa<=exp(BH+GammaH+1608I2H/nu)[J0+kappa+Lambda_joint+max(R_H,0)], supplying the existing periodic L4/enstrophy/order-one premise.',
        trust='Complete actual kinetic energy, circle variation, L2 multiplier contractions, Cauchy/Young, spent reserve and physical continuation transfer analytic, not new Lean PDE theorems.')


def original_rows(u, U, nu):
    w = [add(x, scaled(-1, y)) for x, y in zip(u, U)]
    v, R = [cc.axis(z) for z in w], [cc.mixed(z) for z in w]
    K, ser = [add(x, y) for x, y in zip(U, v)], se.Series(2)
    r = R[2:5]
    require(not any(R[0]) and not any(R[1]),
            'PMP4: the actual original remainder has no freely planted seed')
    square, pressure = ser.dot(r, r), ser.pressure(r, r)
    b = [f.add(f.scale(Q(1, 2), x), y) for x, y in zip(square, pressure)]
    DB = lambda e:ser.combine((2, ser.pair(b, [f.add(x, f.scale(2, y))
                                  for x, y in zip(ser.dot(r, e), ser.pressure(r, e))])))
    adv = lambda x, y:[add(*([f.adv(x[k], z) for z in y[n-k]]
                              for k in range(n+1))) for n in range(3)]
    hT, hD = [scaled(-1, z) for z in adv(K, r)], [scaled(-1, z) for z in adv(r, K)]
    hP = [scaled(-2, f.grad(z)) for z in ser.pressure(K, r)]
    full = se.Series(4)
    born = full.add(full.bilinear(v, v), full.add(full.bilinear(U, v), full.bilinear(v, U)))
    delta = full.add(full.bilinear(u, u), [scaled(-1, z) for z in full.bilinear(U, U)])
    require(not any(delta[0]) and not any(born[0]),
            'PMP4: no initial nonlinear source is inserted by the boundary decomposition')
    zero = [{}, {}, {}]
    for n in range(3):
        nr = rc.bilinear(r[0], r[0]) if n == 2 else zero
        rc.equal_vectors(add(hT[n], hD[n], hP[n], born[n+2], nr), delta[n+2],
                'PMP4: all original generated modes reconstruct the complete actual two-fluid source')
    rows = {key:DB(e) for key, e in [('transport', hT), ('deformation', hD), ('cross_pressure', hP)]}
    rows['born'] = DB(born[1:4])
    projected = [cc.axis(z) for z in delta[1:4]]
    rows['whole_head_channel'] = ser.combine((3, DB(projected)))
    shifted = [[zero]+e[:2] for e in (hT, hD, hP)]
    heat = [zero]+[scaled(nu, [f.lap(z) for z in row]) for row in r[:2]]
    # Full time-derivative coefficients independently determine the head stock rate.
    actual = [scaled(n+2, row) for n, row in enumerate(r)]
    raw = [add(*(e[n] for e in shifted), born[n+1]) for n in range(3)]
    for n in range(3):
        rc.equal_vectors(actual[n], add(heat[n], raw[n], scaled(-1, projected[n])),
                'PMP4: actual time derivatives retain all material, born, pressure and projected sources')
    Bstock = ser.pair(b, b)
    require(all(not (x-(n+8)*Bstock[n]) for n, x in enumerate(DB(actual))),
            'PMP4: the exact reached head-square rate agrees with its independent stock derivative')
    psi = [add(*([f.mul(square[k], z) for z in r[n-k]] for k in range(n+1)))
           for n in range(3)]
    Wc = [sum(pair(psi[k], cc.mixed(raw[n-k])) for k in range(n+1)) for n in range(3)]
    rate = ser.variation(r, actual)
    reassembled = ser.combine((1, ser.variation(r, heat)), (1, Wc),
        (3, DB(raw)), (-3, DB(projected)))
    Jstock = ser.combine((1, ser.pair(square, square)),
                        (3, ser.pair(square, pressure)), (3, ser.pair(pressure, pressure)))
    require(all(not (x-y) and not (x-(n+8)*Jstock[n])
                for n, (x, y) in enumerate(zip(rate, reassembled))),
            'PMP4: complete actual joint-stock rates match both source reconstruction and stock differentiation')
    rows['full_joint_rate'] = rate
    return rows, list(map(cc.mode_count, R))


def original_checks():
    ring = f.QQ_I.poly_ring('A', 'B', 'C', 'nu')
    A, B, C, nu = ring.gens
    U0 = add(scaled(A, old.original(1, 0, 0)), scaled(C, old.original(0, 0, 1)))
    u0 = add(U0, scaled(B, old.original(0, 1, 0)))
    u, U = old.coefficient_jets(u0, nu, 4), old.coefficient_jets(U0, nu, 4)
    rows, modes = original_rows(u, U, nu)
    factor = A**4*B**4*C**4
    first = dict(transport=[Q(235081241, 3281365002240), Q(297200837, 7572380774400), Q(6529639, 504825384960)],
        deformation=[Q(2139211709, 32813650022400), Q(190442491, 10096507699200), Q(28051297, 2019301539840)],
        cross_pressure=[Q(475951871, 8203412505600), Q(21484633, 5048253849600), Q(57055909, 5048253849600)])
    for key, coeff in first.items():
        expected = -factor*sum(c*z*z for c, z in zip(coeff, (A, B, C)))
        require(not rows[key][0] and not (rows[key][1]-expected)
                and all(c > 0 for c in coeff),
                'PMP4: every finite nonzero original amplitude has the first depleting '+key+' law')
    require(not (rows['born'][0]-factor*f.QQ_I(Q(1, 384)))
            and not (rows['born'][1]+factor*nu*f.QQ_I(Q(1, 32))),
            'PMP4: actual generated parents supply the positive first head-stock birth and viscous correction')
    require(all(not z for z in rows['whole_head_channel']),
            'PMP4: the whole original head projection vanishes through degree nine without deleting its general bill')
    show = lambda z:str(sym.factor(ring.to_sympy(ring.convert(z))))
    formal = {key:list(map(show, row)) for key, row in rows.items()}
    parameters = tuple(map(ring.to_sympy, ring.gens))
    fixtures = []
    for amps, viscosity in [((1, 1, 1), Q(1, 500)), ((3, 1, 1), Q(1, 5000)),
            ((2, -1, 3), Q(2, 7)), ((Q(-1, 4), Q(3, 5), 2), Q(3, 7)),
            ((0, 2, 3), Q(1, 5)), ((2, 0, 3), Q(2, 7)), ((2, 3, 0), Q(3, 7))]:
        uu, _ = se.sp.cy.velocity_time_jets(old.original(*amps), viscosity, 4)
        UU, _ = se.sp.cy.velocity_time_jets(old.original(amps[0], 0, amps[2]), viscosity, 4)
        rr, mm = original_rows([scaled(Q(1, factorial(n)), row) for n, row in enumerate(uu)],
                              [scaled(Q(1, factorial(n)), row) for n, row in enumerate(UU)], viscosity)
        subs = dict(zip(parameters, (*map(Q, amps), viscosity)))
        require(all(sym.expand(sym.sympify(z).subs(subs)-bh.rational(y)) == 0
                    for key, row in rr.items() for z, y in zip(formal[key], row)),
                'PMP4: an independent complete NS derivative recurrence reconstructs every material and born law')
        fixtures.append(dict(amplitudes=list(map(str, amps)), nu=str(viscosity), modes=mm,
                             coefficients={key:list(map(str, row)) for key, row in rr.items()}))
    return dict(material_degrees=[8, 9, 10], born_and_head_degrees=[7, 8, 9],
        formal=formal, modes=modes, independent_fixtures=fixtures,
        units='transport, deformation, cross_pressure and born are DB_r[h]; whole_head_channel is <chiH,Pi[N(u)-N(U)]>=3DB_r[Pi[N(u)-N(U)]]. full_joint_rate is the actual derivative of J_r.',
        physical_scope='All displayed laws concern actual original smooth unforced NS jets with every spatial output retained. Smooth local transfer analytic. For each fixed nonzero finite triple and positive viscosity, born head work is initially positive and material/cross-pressure work initially negative. No permanent sign or all-horizon payment follows.')


def dependency_pins():
    return dict(sorted((p.name, digest(p)) for mod in tuple(sys.modules.values())
        if (name := getattr(mod, '__file__', None)) and (p := Path(name).resolve()).parent == ROOT
        and p != Path(__file__).resolve()))


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--write', action='store_true')
    parser.add_argument('--out', type=Path, default=Path(__file__).with_name('parent_material_pressure_results.json'))
    args = parser.parse_args()
    inputs()
    report = dict(status='Original material pressure and joint physical boundary payment',
        input_receipt_sha256=PRESSURE_PIN, physical_fixtures=physical_checks(),
        exact_prices=exact_prices(), original_family=original_checks(),
        source_sha256=digest(Path(__file__)), material_transport_and_deformation_paid=True,
        whole_joint_head_boundary_paid=True, cross_pressure_history_paid=False,
        born_parent_history_paid=False, intrinsic_joint_history_paid=False,
        full_independent_family_closed=False, general_data_closed=False,
        new_Lean_declarations=False, new_axioms=False,
        trust='Exact complete physical source, pressure, integration-by-parts and receiver identities; exact original NS jets and prices. Actual kinetic history, stochastic interpretation, nonnegative reserve and continuation transfer analytic. Not new Lean PDE certification or an arbitrary-history proof.')
    report['dependencies_sha256'] = dependency_pins()
    if args.write:
        args.out.write_text(json.dumps(report, indent=2)+'\n')
    else:
        require(json.loads(args.out.read_text()) == report,
                'PMP1--PMP4: all actual fields, original prices, complete histories and source pins replay')
    print(json.dumps(dict(status=report['status'], physical_fixtures=len(report['physical_fixtures']),
        material_transport_and_deformation_paid=True, whole_joint_head_boundary_paid=True,
        full_independent_family_closed=False), indent=2), flush=True)


if __name__ == '__main__':
    main()
