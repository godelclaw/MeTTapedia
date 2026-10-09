#!/usr/bin/env python3
"""Pay complete generated-parent work and retain joint pressure renewal.

Original kinetic history pays complete generated-parent work. Original
channel smoothing also supplies an analytic all-prefix pressure-square cap.
The joint observer retains both actual fluids, pressure, projected feedback,
thermal covariance and shared phases. Exact complete Fourier and original
NS time-jet checks support the identification and original stock comparison.
Mixed pressure renewal remains unpaid. No new Lean PDE theorem is claimed.
"""
import argparse
from fractions import Fraction as Q
from math import factorial
import hashlib
import json
from pathlib import Path
import sys

import sympy as sym
import parent_material_pressure as m

a, f, cc, rc, old, se, rpr, bh = m.a, m.f, m.cc, m.rc, m.old, m.se, m.rpr, m.bh
add, scaled, pair, require = a.add, a.scaled, a.pair, a.require
scalar_pair = rpr.scalar_pair
ROOT = Path(__file__).resolve().parent
MATERIAL_PIN = '8ce92e5341302294fcc4fe3181429f8d333370044365cd4ad7aa60332137cbe7'


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def inputs():
    path = ROOT/'parent_material_pressure_results.json'
    require(digest(path) == MATERIAL_PIN,
            'JPP1: the accepted complete material-pressure receipt retains its bytes')
    record = json.loads(path.read_text())
    require(digest(ROOT/'parent_material_pressure.py') == record['source_sha256'],
            'JPP1: the accepted full physical source is unchanged')
    for name, pin in record['dependencies_sha256'].items():
        require(Path(name).name == name and digest(ROOT/name) == pin,
                'JPP1: every mathematical dependency retains its accepted bytes')
    m.inputs()


def negative_tensor(x):
    return [[f.scale(-1, z) for z in row] for row in x]


def gradient_stress(x):
    j = f.jac(x)
    return [[f.add(*(f.mul(j[i][k], j[l][k]) for k in range(3)))
             for l in range(3)] for i in range(3)]


def wiener_cap(x):
    return Q(str(sum(abs(f.QQ_I.convert(z).x)+abs(f.QQ_I.convert(z).y)
                    for row in x for z in row.values())))


def physical_fixture(name, U, v, r, nu):
    K, u = add(U, v), add(U, v, r)
    for field in (U, v, r, K, u):
        require(not rc.divergence(field) and all(f.ORIGIN not in row for row in field),
                'JPP2: complete physical initial fields are incompressible and mean-zero')
        require(all(row.get(tuple(-d for d in k), 0)
                    == f.QQ_I(f.QQ_I.convert(z).x, -f.QQ_I.convert(z).y)
                    for row in field for k, z in row.items()),
                'JPP2: all full initial fields retain Hermitian reality')
    require(not any(cc.axis(r)) and not any(cc.mixed(v)),
            'JPP2: the complete components reconstruct the actual fixed projection')
    Lu, LU = rc.bilinear(u, u), rc.bilinear(U, U)
    deltaN = add(Lu, scaled(-1, LU))
    Lr, LK = cc.mixed(deltaN), add(LU, cc.axis(deltaN))
    ut, Ut = old.rhs(u, nu), old.rhs(U, nu)
    rt = cc.mixed(add(ut, scaled(-1, Ut)))
    Kt = add(Ut, cc.axis(add(ut, scaled(-1, Ut))))
    rc.equal_vectors(Kt, add(scaled(nu, [f.lap(z) for z in K]), LK),
            'JPP2: the parent tangent retains all actual projected feedback and viscosity')
    pd = f.add(old.pressure(u), f.scale(-1, old.pressure(U)))
    qb = f.add(old.pressure(K), f.scale(-1, old.pressure(U)))
    pc = f.tensor_pressure(a.pr.tensor_add(f.tensor(K, r), f.tensor(r, K)))
    f.equal(pd, f.add(old.pressure(r), qb, pc),
            'JPP2: the complete joint pressure retains every mixed and born direction')
    bt = f.add(f.scale(Q(1, 2), f.dot(r, r)), pd)
    bt_t = f.add(f.dot(r, rt), rpr.dp(u, ut), f.scale(-1, rpr.dp(U, Ut)))
    gd = a.pr.tensor_add(gradient_stress(u), negative_tensor(gradient_stress(U)))
    rho = f.trace(gradient_stress(r))
    ps = f.tensor_pressure(a.pr.tensor_add(f.tensor(u, Lu), f.tensor(Lu, u),
        negative_tensor(f.tensor(U, LU)), negative_tensor(f.tensor(LU, U)),
        [[f.scale(-2*nu, z) for z in row] for row in gd]))
    f.equal(ps, f.add(rpr.dp(u, ut), f.scale(-1, rpr.dp(U, Ut)), f.scale(-nu, f.lap(pd))),
            'JPP2: both actual fluids reconstruct the whole pressure source and viscous covariance')
    extra_scalar = f.add(f.scale(-nu, rho), f.adv(K, pd),
        f.scale(-1, f.dot(r, [f.adv(u, z) for z in K])),
        f.dot(r, [f.adv(U, z) for z in U]), f.scale(-1, f.dot(r, cc.axis(deltaN))))
    source = f.add(ps, extra_scalar)
    f.equal(f.add(bt_t, f.adv(u, bt), f.scale(-nu, f.lap(bt))), source,
            'JPP2: the scalar observer has the complete actual full-fluid stochastic source')
    qbt = f.add(rpr.dp(K, Kt), f.scale(-1, rpr.dp(U, Ut)))
    parent_gradient = a.pr.tensor_add(gradient_stress(K), negative_tensor(gradient_stress(U)))
    parent_source = f.tensor_pressure(a.pr.tensor_add(f.tensor(K, LK), f.tensor(LK, K),
        negative_tensor(f.tensor(U, LU)), negative_tensor(f.tensor(LU, U)),
        [[f.scale(-2*nu, z) for z in row] for row in parent_gradient]))
    f.equal(qbt, f.add(parent_source, f.scale(nu, f.lap(qb))),
            'JPP2: the entire internally generated parent pressure keeps both evolving parents')
    psi = a.pr.receiver(r)
    _, F, Ds, direction = old.quartic(r)
    Dr = nu*(Ds/2+direction+Ds/4)
    h2 = pair(f.grad(bt), f.grad(bt))
    H = -6*nu*scalar_pair(bt, f.add(rho, f.scale(2, f.tensor_pressure(gd))))
    G = pair(psi, Lr)+6*scalar_pair(bt,
        f.add(f.dot(r, Lr), rpr.dp(u, Lu), f.scale(-1, rpr.dp(U, LU))))
    rate = pair(psi, rt)+6*scalar_pair(bt, bt_t)
    require(rate+Dr+6*nu*h2 == G+H,
            'JPP2: the whole joint stock balance retains every geometric and thermal term')
    require(2*scalar_pair(bt, bt_t)+2*nu*h2 == 2*scalar_pair(bt, source),
            'JPP2: actual scalar-source work reconstructs the complete head energy equation')
    adj = bh.adjoint(bt)
    require(rate == pair(add(psi, [f.mul(f.scale(6, bt), z) for z in r]), rt)
            +12*pair(f.matvec(adj, u), ut)-12*pair(f.matvec(adj, U), Ut),
            'JPP2: the joint observer derivative retains both full pressure-adjoint receivers')
    br = m.head(r)
    own_adj = bh.adjoint(br)
    chiH = add([f.mul(f.scale(6, br), z) for z in r],
               scaled(12, f.matvec(own_adj, r)))
    stress_born = a.pr.tensor_add(f.tensor(v, v), f.tensor(U, v), f.tensor(v, U))
    born = add(rc.bilinear(v, v), rc.bilinear(U, v), rc.bilinear(v, U))
    rc.equal_vectors(born, add(scaled(-1, [f.add(*(f.diff(stress_born[i][j], j)
                       for j in range(3))) for i in range(3)]), scaled(-1, f.grad(qb))),
            'JPP2: the complete generated parent is its joint stress and full canonical pressure')
    for j in range(3):
        f.equal(f.add(*(f.diff(own_adj[i][j], i) for i in range(3))), f.scale(-1, f.diff(br, j)),
                'JPP2: the whole pressure-adjoint divergence is the negative head gradient')
    divergence_chi = f.add(*(f.diff(chiH[i], i) for i in range(3)))
    contraction = f.add(*(f.mul(own_adj[i][j], f.diff(r[j], i))
                          for i in range(3) for j in range(3)))
    f.equal(divergence_chi, f.add(f.scale(-6, f.dot(r, f.grad(br))), f.scale(12, contraction)),
            'JPP2: the full generated-parent receiver retains its exact pressure-adjoint cancellation')
    born_work = pair(chiH, born)
    stress_work = sum(scalar_pair(f.diff(chiH[i], j), stress_born[i][j])
                     for i in range(3) for j in range(3))
    require(born_work == stress_work+scalar_pair(divergence_chi, qb) == 3*m.db(r, born),
            'JPP2: integration by parts retains every generated-parent and pressure direction')
    parent_rate = 2*scalar_pair(qb, qbt)
    c, ct = f.add(bt, f.scale(-1, qb)), f.add(bt_t, f.scale(-1, qbt))
    self_c_rate = 6*scalar_pair(c, ct)
    moving_parent_work = 6*scalar_pair(c, qbt)
    correlated_receiver_work = 6*scalar_pair(qb, ct)
    require(rate-3*parent_rate == pair(psi, rt)+self_c_rate
            +moving_parent_work+correlated_receiver_work,
            'JPP2: paying the pure parent square retains both complete shared covariance legs')
    square = lambda z:bh.rational(scalar_pair(z, z))
    ownJ, jointJ = bh.rational(F/4)+3*square(m.head(r)), bh.rational(F/4)+3*square(bt)
    # Rational initial-field upper caps exercise the analytic stock comparison.
    # The all-prefix theorem instead uses the original channel L6_H estimate.
    M, L, Ubar = wiener_cap(u)+wiener_cap(U), wiener_cap(v), wiener_cap(U)
    V, P = L+Ubar, L*L+2*Ubar*M
    C = 12*P*P+256*V**3*M
    require(square(qb) <= P*P and jointJ <= 3*ownJ+C and ownJ <= 3*jointJ+C,
            'JPP2: complete initial fields satisfy the original pressure cap and coercive comparison')
    amplitude = wiener_cap(U)+wiener_cap(v)
    hb = pair(f.grad(br), f.grad(br))
    Gb = sum(scalar_pair(f.diff(z, j), f.diff(z, j)) for z in r for j in range(3))
    require(bh.rational(born_work)**2 <= 2*amplitude**4
            *(24**2*M*M*bh.rational(hb)+30**2*square(br)*bh.rational(Gb)),
            'JPP2: the entire born work obeys its original-amplitude and complete-diffusion price')
    force = scaled(Q(2, 7), f.fixture())
    source_extra = f.add(f.dot(r, cc.mixed(force)), rpr.dp(u, force))
    forced_bt = f.add(bt_t, source_extra)
    forced_rate = pair(psi, add(rt, cc.mixed(force)))+6*scalar_pair(bt, forced_bt)
    force_work = pair(psi, cc.mixed(force))+6*scalar_pair(bt, source_extra)
    require(forced_rate-rate == force_work,
            'JPP2: an added fluid force retains full projected velocity and pressure work')
    f.equal(f.add(forced_bt, f.adv(u, bt), f.scale(-nu, f.lap(bt))), f.add(source, source_extra),
            'JPP2: the forced stochastic source is not silently identified with unforced evolution')
    return dict(name=name, nu=str(nu), original_energy=str(pair(u, u)),
        original_full_modes=cc.mode_count(u), complete_source_modes=len(source),
        nonlinear_joint_work=str(G), thermal_joint_work=str(H), full_diffusion=str(Dr+6*nu*h2),
        actual_joint_rate=str(rate), parent_pressure_square=str(square(qb)),
        complete_parent_pressure_rate=str(parent_rate), corrected_rate=str(rate-3*parent_rate),
        remainder_E=str(F/4), own_J=str(ownJ), joint_J=str(jointJ),
        shared_moving_parent_work=str(moving_parent_work),
        shared_receiver_work=str(correlated_receiver_work), self_c_rate=str(self_c_rate),
        complete_born_head_work=str(born_work),
        complete_born_stress_work=str(stress_work),
        complete_born_pressure_work=str(scalar_pair(divergence_chi, qb)),
        remainder_E_rate=str(pair(psi, rt)), pressure_source_work=str(6*scalar_pair(bt, ps)),
        remaining_scalar_source_work=str(6*scalar_pair(bt, extra_scalar)),
        rational_initial_coercivity_cap=str(C), forced_extra_work=str(force_work))


def physical_checks():
    zero = [{}, {}, {}]
    r, v = cc.mixed(f.fixture()), m.channel_fixture()
    rows = [physical_fixture('all_joint_legs', old.original(Q(3, 2), 0, Q(-2, 3)), v, r, Q(2, 7))]
    rows += [physical_fixture('opposite_original_phase_'+str(sign), zero,
              scaled(sign, v), scaled(sign, r), Q(1, 500)) for sign in (1, -1)]
    rows += [physical_fixture('original_empty_remainder', old.original(1, 0, 1),
                  old.original(0, 1, 0), zero, Q(1, 500)),
             physical_fixture('pure_mixed_observer', zero, zero, r, Q(1, 500))]
    positive, negative = rows[1:3]
    require(all(positive[key] == negative[key]
                for key in ('original_energy', 'parent_pressure_square', 'own_J', 'joint_J',
                            'full_diffusion', 'thermal_joint_work'))
            and Q(positive['nonlinear_joint_work']) == -Q(negative['nonlinear_joint_work']),
            'JPP2: equal original pressure and energy retain opposite nonlinear joint work')
    require(Q(negative['actual_joint_rate']) > 0 and Q(negative['corrected_rate']) > 0
            and Q(negative['shared_receiver_work']) > 0
            and Q(negative['shared_moving_parent_work']) < 0,
            'JPP2: an actual positive-viscosity burst survives pure-parent-square payment')
    require(Q(positive['complete_parent_pressure_rate']) > 0
            and Q(negative['complete_parent_pressure_rate']) < 0,
            'JPP2: the whole signed parent-pressure allowance permits both renewal and depletion')
    require(rows[3]['own_J'] == '0' and Q(rows[3]['joint_J']) == Q(3, 4)
            and Q(rows[3]['parent_pressure_square']) == Q(1, 4)
            and not Q(rows[3]['corrected_rate']),
            'JPP2: original pressure survives an empty remainder and is paid without free activation')
    return rows


def exact_original_prices():
    alpha, z = sym.symbols('alpha z', nonnegative=True)
    require(sym.expand(z**3+16*alpha**3-12*alpha*alpha*z-(z-2*alpha)**2*(z+4*alpha)) == 0,
            'JPP3: the entire coercive transfer has a nonnegative cubic price')
    M, V = sym.symbols('M V', positive=True)
    value = 2*4**sym.Rational(1, 6)*V*M**sym.Rational(1, 3)
    require(sym.simplify(16*value**3-256*V**3*M) == 0
            and sym.Rational(1, 3) == sym.Rational(1, 3)/2+sym.Rational(2, 3)/4,
            'JPP3: the full mixed-pressure interpolation uses the original kinetic resource')
    beta, k, B, Bd, C, spent = sym.symbols('beta k B Bdot C spent')
    R = C-beta*B-spent
    derivative = sym.diff(R, beta)*(-k*beta)+sym.diff(R, B)*Bd+sym.diff(R, spent)*(k*beta*B)
    require(sym.expand(derivative+beta*Bd) == 0,
            'JPP3: the weighted pressure reserve pays the complete signed actual derivative')
    meanB, endpointB = sym.symbols('meanB endpointB')
    require(sym.expand(R.subs({B:endpointB, spent:(1-beta)*meanB})
                       -(beta*(C-endpointB)+(1-beta)*(C-meanB))) == 0,
            'JPP3: the original cap bounds the endpoint and the entire spent pressure history')
    q, c, qt, ct = sym.symbols('q c qt ct')
    require(sym.expand(2*(c+q)*(ct+qt)-2*q*qt-(2*c*ct+2*q*ct+2*c*qt)) == 0,
            'JPP3: the pure-parent correction retains both shared geometric-history directions')
    J, D, G, H = sym.symbols('J D G H')
    stock_rate = (-k*beta)*J+beta*(G+H-D)+3*derivative
    require(sym.expand(stock_rate+beta*D-beta*(G+H-3*Bd-k*J)) == 0,
            'JPP3: the complete physical Bellman stock retains its literal unpaid history')
    av, h, nu, delta = sym.symbols('a h nu delta', positive=True)
    slack = (sym.sqrt(6*delta*nu)*h-24*av*av*M/(2*sym.sqrt(6*delta*nu)))**2
    require(sym.expand(slack-(6*delta*nu*h*h+24*av**4*M*M/(delta*nu)-24*av*av*M*h)) == 0,
            'JPP3: the full generated-parent derivative spends only allocated head diffusion')
    sqrtJ, sqrtB = sym.symbols('sqrtJ sqrtB', nonnegative=True)
    Gr = sym.symbols('G_r', nonnegative=True)
    kappa = M*M/2
    gamma_born = 10*sym.sqrt(3)*av*av*Gr/(M*M)
    slack = gamma_born*((sqrtJ-kappa)**2+2*kappa*(sqrtJ-sym.sqrt(3)*sqrtB))
    require(sym.expand(gamma_born*(sqrtJ**2+kappa**2)-30*av*av*Gr*sqrtB-slack) == 0,
            'JPP3: original kinetic history pays the full remaining born receiver growth')
    require(24/sym.Rational(1, 8) == 192
            and sym.Rational(15, 4)-6*sym.Rational(1, 8) == 3,
            'JPP3: the complete birth price retains three full units of head diffusion')
    t, amp = sym.symbols('t absA', positive=True)
    clock = amp*(1-sym.exp(-nu*t))/nu
    require(sym.simplify(sym.diff(clock, t)-amp*sym.exp(-nu*t)) == 0,
            'JPP3: the reference Wiener bound uses the entire original decaying-shear clock')
    return dict(original_channel_cap='L=sum_j||A_jw0||6+108Q nu^(-11/12)H^(1/12)',
        original_reference_Wiener_cap='U_W,H=|A|+|C|exp(|A|(1-exp(-nu H))/nu); for zero reference it is zero. The full triangular vertical field keeps every generated y mode.',
        generated_parent_price='a=||v||W0+U_W,H; |3DB_r[hB]|<=a^2(24M||gradb||2+30sqrt(B_r)||gradr||2)',
        complete_generated_parent_payment='|3DB_r[hB]|<=3nu||gradb||2^2/4+ellB+gammaB(J+kappa); ellB=192M^2a^4/nu, gammaB=10sqrt(3)a^2||gradr||2/M^2',
        original_generated_bank='LambdaB=192M^2 I4/nu; integral gammaB<=10sqrt(3)sqrt(I4 Q/nu)/M^2. I2,I4 are the accepted original kinetic prices with Ubar replaced by U_W,H.',
        refined_baseline='betaB=exp(-integral(c+gammaSum+c_m+gammaB)); RB=LambdaJ+LambdaB-integral betaB(ellJ+ellB)>=0; [betaB(J+kappa)+RB]prime+betaB[Dr/8+3nu||gradb||2^2]<=betaB[I+3DB_r[hP]+Hheat]',
        generated_payment_scope='The entire born head work, with its absolute sign, is absorbed by allocated diffusion, one original additive bank and growth with an original finite time integral. A standalone original bound for integral abs(3DB_r[hB]) is not inferred without the remaining self-payment.',
        original_parent_cap='V=L+Ubar, P=L^2+2Ubar M; ||qB(t)||2<=P before every same-datum smooth prefix T<=H',
        full_parent_pressure='qB=p(K)-p(U)=T(vv+Uv+vU); Kt=nuDeltaK+N(U)+Pi[N(u)-N(U)]',
        signed_reserve='Rq=P^2-beta||qB||2^2-integral_0^t k beta||qB||2^2>=0; Rq prime=-beta(||qB||2^2)prime',
        entire_signed_payment='integral_0^T beta(||qB||2^2)prime<=P^2-||qB0||2^2; no positive-variation claim',
        carried_discount='beta=exp(-integral_0^t k), k>=0 is the same actual carried discount from time zero; betaB has the refined original lower cap',
        observer='btilde=|r|^2/2+p(u)-p(U); Jtilde=E_r+3||btilde||2^2>=E_r',
        original_comparison='Jtilde<=3J+C_H and J<=3Jtilde+C_H; C_H=12P^2+256V^3 M',
        actual_stochastic_source='S=PsrcDelta-nu|gradr|^2+K.grad(p(u)-p(U))-r.(u.gradK)+r.(U.gradU)-r.Pi[N(u)-N(U)]',
        physical_stock='Sigma=betaB Jtilde+3Rq>=betaB E_r; Sigma prime+betaB Dtilde=betaB Ytilde',
        remaining_open='Ytilde=Gtilde+Htilde-3(||qB||2^2)prime-kB Jtilde; ONE original R_Hfinite and theta<1 must pay integral betaB Ytilde against R_H+theta integral betaB Dtilde before ALL same-datum smooth prefixes',
        forcing='An added force f in u contributes r.(I-Pi)f+DP[u][f] to the full scalar source; unforced original energy caps require a force ledger in forced flow.',
        scope='Actual common smooth unforced mean-zero periodic u,U, entire triangular or zero reference. Every finite independent amplitude, no future bound or new seam credit. Mixed renewal, moving observations and whole-space transfer remain open.')


def original_rows(u, U):
    n = len(u)-1
    s = se.Series(n)
    w = [add(x, scaled(-1, y)) for x, y in zip(u, U)]
    v, r = [cc.axis(x) for x in w], [cc.mixed(x) for x in w]
    K = [add(x, y) for x, y in zip(U, v)]
    pu, pU, pr, pv = s.pressure(u, u), s.pressure(U, U), s.pressure(r, r), s.pressure(v, v)
    pC = [f.scale(2, z) for z in s.pressure(K, r)]
    qB = [f.add(x, f.scale(2, y)) for x, y in zip(pv, s.pressure(U, v))]
    pd = [f.add(x, f.scale(-1, y)) for x, y in zip(pu, pU)]
    for degree in range(n+1):
        f.equal(pd[degree], f.add(pr[degree], pC[degree], qB[degree]),
                'JPP4: every original time order retains the whole jointly generated pressure')
    square = s.dot(r, r)
    br = [f.add(f.scale(Q(1, 2), x), y) for x, y in zip(square, pr)]
    bt = [f.add(f.scale(Q(1, 2), x), y) for x, y in zip(square, pd)]
    rows = dict(parent_pressure_square=s.pair(qB, qB), joint_head_square=s.pair(bt, bt),
                own_head_square=s.pair(br, br), cross_pressure_square=s.pair(pC, pC))
    return rows, list(map(cc.mode_count, r)), qB[0]


def original_checks():
    ring = f.QQ_I.poly_ring('A', 'B', 'C', 'nu')
    A, B, C, nu = ring.gens
    U0 = add(scaled(A, old.original(1, 0, 0)), scaled(C, old.original(0, 0, 1)))
    u0 = add(U0, scaled(B, old.original(0, 1, 0)))
    rows, modes, q0 = original_rows(old.coefficient_jets(u0, nu, 4), old.coefficient_jets(U0, nu, 4))
    factor = A*A*B*B*C*C
    require(not (rows['parent_pressure_square'][0]-B*B*C*C*f.QQ_I(Q(1, 4)))
            and not (rows['parent_pressure_square'][1]+B*B*C*C*nu)
            and not (rows['parent_pressure_square'][2]-2*B*B*C*C*nu*nu+factor*f.QQ_I(Q(5, 72)))
            and not (rows['joint_head_square'][2]-2*B*B*C*C*nu*nu+factor*f.QQ_I(Q(11, 72))),
            'JPP4: whole original parents and joint head both initially deplete below their heat forecast')
    require(not any(rows['own_head_square']) and not (q0[(1, 0, 1)]+B*C*f.QQ_I(Q(1, 4))),
            'JPP4: canonical parent pressure is present before the remainder head is born')
    show = lambda z:str(sym.factor(ring.to_sympy(ring.convert(z))))
    formal = {key:list(map(show, row)) for key, row in rows.items()}
    parameters = tuple(map(ring.to_sympy, ring.gens))
    fixtures = []
    for amps, viscosity in [((1, 1, 1), Q(1, 500)), ((3, 1, 1), Q(1, 5000)),
            ((2, -1, 3), Q(2, 7)), ((Q(-1, 4), Q(3, 5), 2), Q(3, 7)),
            ((0, 2, 3), Q(1, 5)), ((2, 0, 3), Q(2, 7)), ((2, 3, 0), Q(3, 7))]:
        uu, _ = se.sp.cy.velocity_time_jets(old.original(*amps), viscosity, 4)
        UU, _ = se.sp.cy.velocity_time_jets(old.original(amps[0], 0, amps[2]), viscosity, 4)
        rr, mm, _ = original_rows([scaled(Q(1, factorial(n)), row) for n, row in enumerate(uu)],
                                 [scaled(Q(1, factorial(n)), row) for n, row in enumerate(UU)])
        subs = dict(zip(parameters, (*map(Q, amps), viscosity)))
        require(all(sym.expand(sym.sympify(z).subs(subs)-bh.rational(y)) == 0
                    for key, row in rr.items() for z, y in zip(formal[key], row)),
                'JPP4: an independent complete NS derivative recurrence reproduces every joint pressure law')
        fixtures.append(dict(amplitudes=list(map(str, amps)), nu=str(viscosity), modes=mm,
                             coefficients={key:list(map(str, row)) for key, row in rr.items()}))
    return dict(degrees=list(range(5)), formal=formal, remainder_modes=modes,
        initial_parent_pressure_modes={str(k):show(z) for k, z in q0.items()},
        independent_fixtures=fixtures,
        physical_scope='Original independent ABCnu smooth NS histories, all spatial outputs retained. For each fixed nonzero finite triple and positive viscosity, qB square and the joint head square initially fall below B^2C^2 exp(-4nu t)/4 by respectively 5A^2B^2C^2 t^2/72 and 11A^2B^2C^2 t^2/72. Local transfer analytic, not a permanent sign or a complete mixed-history payment.')


def dependency_pins():
    return dict(sorted((p.name, digest(p)) for mod in tuple(sys.modules.values())
        if (name := getattr(mod, '__file__', None)) and (p := Path(name).resolve()).parent == ROOT
        and p != Path(__file__).resolve()))


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--write', action='store_true')
    parser.add_argument('--out', type=Path, default=Path(__file__).with_name('joint_parent_pressure_results.json'))
    args = parser.parse_args()
    inputs()
    report = dict(status='Generated-parent work absorbed by original resources; signed parent pressure paid; mixed renewal retained',
        input_receipt_sha256=MATERIAL_PIN, physical_fixtures=physical_checks(),
        original_prices=exact_original_prices(), original_family=original_checks(),
        source_sha256=digest(Path(__file__)), entire_signed_parent_pressure_square_paid=True,
        complete_born_parent_head_work_absorbed=True,
        original_joint_observer_comparison=True, pure_parent_payment_implies_joint_monotonicity=False,
        remaining_mixed_history_paid=False, full_independent_family_closed=False, general_data_closed=False,
        new_Lean_declarations=False, new_axioms=False,
        trust='Exact complete physical operators, both-fluid source and receiver identities, positive-viscosity initial bursts and independent original NS jets. All-prefix energy/channel estimates, original signed pressure payment, stochastic identification, local transfer and continuation analytic. Not a new Lean PDE certificate or a complete history proof.')
    report['dependencies_sha256'] = dependency_pins()
    if args.write:
        args.out.write_text(json.dumps(report, indent=2)+'\n')
    else:
        require(json.loads(args.out.read_text()) == report,
                'JPP1--JPP4: complete physical histories, joint pressure laws and original prices replay')
    print(json.dumps(dict(status=report['status'], physical_fixtures=len(report['physical_fixtures']),
        entire_signed_parent_pressure_square_paid=True, remaining_mixed_history_paid=False,
        complete_born_parent_head_work_absorbed=True,
        full_independent_family_closed=False), indent=2), flush=True)


if __name__ == '__main__':
    main()
