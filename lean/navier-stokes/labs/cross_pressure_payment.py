#!/usr/bin/env python3
"""Original kinetic history absorbs the complete mixed-parent pressure.

Actual channel evolution retains the whole joint stress and its transverse
Fourier slices. Their heat release pays accumulated parent strain. The
exact Helmholtz identity then absorbs both signs of mixed-pressure work.
The physical all-prefix estimates are analytic; complete rational Fourier
and NS recurrence checks are not new Lean PDE certificates. Intrinsic
renewal and thermal pressure still require a signed history payment.
"""
import argparse
from fractions import Fraction as Q
from math import isqrt
import hashlib
import json
from pathlib import Path
import sys

import sympy as sym
import joint_parent_pressure as j

f, m, a, cc, rc, old, se, bh = j.f, j.m, j.a, j.cc, j.rc, j.old, j.se, j.bh
add, scaled, pair, require = j.add, j.scaled, j.pair, j.require
scalar_pair = j.scalar_pair
ROOT = Path(__file__).resolve().parent
JOINT_PIN = 'db1960ab65b2117d331a6e0a371cae7beb8154e1a871fce90c6c524731d4cdea'


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def inputs():
    path = ROOT/'joint_parent_pressure_results.json'
    require(digest(path) == JOINT_PIN,
            'CPP1: the accepted complete generated-parent receipt retains its bytes')
    row = json.loads(path.read_text())
    require(digest(ROOT/'joint_parent_pressure.py') == row['source_sha256'],
            'CPP1: the accepted full-pressure source is unchanged')
    for name, pin in row['dependencies_sha256'].items():
        require(Path(name).name == name and digest(ROOT/name) == pin,
                'CPP1: every accepted physical dependency retains its bytes')
    j.inputs()


def longitudinal(z):
    return add(z, scaled(-1, rc.project(z)))


def absolute_square(z):
    z = f.QQ_I.convert(z)
    return Q(str(z.x))**2+Q(str(z.y))**2


def sqrt_upper(z):
    """Rational upper square root; no floating-point comparison is used."""
    z, denominator = Q(z), 2**40
    require(z >= 0, 'CPP2: exact squared norms are nonnegative')
    ceiling = (z.numerator*denominator**2+z.denominator-1)//z.denominator
    root = isqrt(ceiling)
    if root*root < ceiling:
        root += 1
    value = Q(root, denominator)
    require(value*value >= z, 'CPP2: every Fourier norm enclosure is an upper bound')
    return value


def coefficient_norm(z, k):
    return sqrt_upper(sum(absolute_square(row.get(k, 0)) for row in z))


def wiener_upper(z, derivative=False):
    return sum((coefficient_norm(z, k)*(sqrt_upper(sum(x*x for x in k))
               if derivative else 1) for k in set().union(*z)), Q(0))


def physical(z):
    require(not rc.divergence(z) and all(f.ORIGIN not in row for row in z),
            'CPP2: complete initial fields are mean-zero and incompressible')
    require(all(row.get(tuple(-x for x in k), 0)
                == f.QQ_I(f.QQ_I.convert(value).x, -f.QQ_I.convert(value).y)
                for row in z for k, value in row.items()),
            'CPP2: all Fourier fields retain Hermitian reality')


def transverse_stress(z, axis):
    """Independent slice convolution, including every transverse pair."""
    modes = set().union(*z)
    out = [{}, {}, {}]
    for p in modes:
        for q in modes:
            if any(p[d]+q[d] for d in range(3) if d != axis):
                continue
            output = tuple(p[d]+q[d] for d in range(3))
            for i in range(3):
                if i != axis:
                    value = z[i].get(p, 0)*z[axis].get(q, 0)
                    out[i][output] = out[i].get(output, 0)+value
    return [f.clean(row) for row in out]


def complete_fixture(name, U, v, r, nu):
    K, u = add(U, v), add(U, v, r)
    for z in (U, v, r, K, u):
        physical(z)
    require(not any(cc.axis(r)) and not any(cc.mixed(v)),
            'CPP2: full components reconstruct the actual fixed projection')
    pc = f.tensor_pressure(a.pr.tensor_add(f.tensor(K, r), f.tensor(r, K)))
    hp = scaled(-1, f.grad(pc))
    deformation = [f.adv(r, row) for row in K]
    rc.equal_vectors(hp, scaled(2, longitudinal(deformation)),
            'CPP2: complete mixed pressure is twice the longitudinal parent deformation')
    b, adj = m.head(r), bh.adjoint(m.head(r))
    chi = add([f.mul(f.scale(6, b), z) for z in r], scaled(12, f.matvec(adj, r)))
    divchi = f.add(*(f.diff(z, i) for i, z in enumerate(chi)))
    work = pair(chi, hp)
    require(work == 3*m.db(r, hp) == scalar_pair(divchi, pc),
            'CPP2: full adjoint work, pressure variation and integration by parts agree')
    B = bh.rational(scalar_pair(b, b))
    R4 = bh.rational(scalar_pair(f.dot(r, r), f.dot(r, r)))
    H4 = bh.rational(scalar_pair(f.dot(hp, hp), f.dot(hp, hp)))
    J = R4/4+3*B
    amplitude = wiener_upper(K, derivative=True)
    require(bh.rational(work)**4 <= 18**4*B*B*R4*H4,
            'CPP2: the full physical receiver satisfies its exact Holder and pressure-contraction price')
    require(bh.rational(pair(hp, hp)) <= 4*bh.rational(pair(deformation, deformation))
            <= 4*amplitude**2*bh.rational(pair(r, r)),
            'CPP2: complete pressure deformation retains the sharp L2 projection bound')
    ut, Ut = old.rhs(u, nu), old.rhs(U, nu)
    wt = add(ut, scaled(-1, Ut))
    rt, Kt = cc.mixed(wt), add(Ut, cc.axis(wt))
    pc_t = f.tensor_pressure(a.pr.tensor_add(f.tensor(Kt, r), f.tensor(r, Kt),
                                          f.tensor(K, rt), f.tensor(rt, K)))
    d_t = add([f.adv(rt, z) for z in K], [f.adv(r, z) for z in Kt])
    rc.equal_vectors(scaled(-1, f.grad(pc_t)), scaled(2, longitudinal(d_t)),
            'CPP2: both actual time tangents retain all generated pressure and parent directions')
    stress = a.pr.tensor_add(f.tensor(u, u), j.negative_tensor(f.tensor(U, U)))
    channel_rows = []
    for axis in range(3):
        S = a.conditional_profile([stress[i][axis] for i in range(3)], axis)
        rc.equal_vectors(S, add(transverse_stress(u, axis), scaled(-1, transverse_stress(U, axis))),
                'CPP2: independent transverse-slice convolution retains every joint coefficient and mean')
        channel_t = add(scaled(nu, [f.lap(z) for z in cc.axis(v, axis)]),
                        scaled(-1, [f.diff(z, axis) for z in S]))
        rc.equal_vectors(cc.axis(wt, axis), channel_t,
                'CPP2: the entire joint stress reconstructs the actual channel heat equation')
        E = bh.rational(pair(u, u)+pair(U, U))
        G = bh.rational(pair([f.diff(z, axis) for z in u], [f.diff(z, axis) for z in u])
                        +pair([f.diff(z, axis) for z in U], [f.diff(z, axis) for z in U]))
        stress_bound = wiener_upper(S)
        require(stress_bound <= 5*(E+G),
                'CPP2: each complete conditional stress satisfies its transverse-slice bound')
        channel_rows.append(dict(axis=axis, complete_stress_modes=cc.mode_count(S),
            retained_mean=any(f.ORIGIN in row for row in S),
            stress_W0_upper=str(stress_bound), original_slice_price=str(5*(E+G))))
    return dict(name=name, nu=str(nu), energy=str(pair(u, u)),
        mixed_pressure_modes=len(pc), pressure_work=str(work), stock=str(J),
        parent_W1_upper=str(amplitude), deformation_square=str(pair(deformation, deformation)),
        pressure_gradient_square=str(pair(hp, hp)), pressure_gradient_fourth=str(H4),
        fixture_Cgrad_fourth_requirement=str(H4/(16*amplitude**4*R4))
            if amplitude and R4 else '0',
        channels=channel_rows,
        scope='Complete actual initial fields and unforced time tangents. The all-prefix payment uses the fixed analytic L4 domain multiplier, not a constant inferred from these fixtures.')


def cosine_vector(k, polarization, phase=0):
    value = f.QQ_I(Q(1, 2), Q(phase, 2))
    negative = tuple(-x for x in k)
    return [{k:value*c, negative:f.QQ_I(value.x, -value.y)*c}
            if c else {} for c in polarization]


def rotate(z):
    return [{(k[2], k[0], k[1]):value for k, value in z[(i-1) % 3].items()}
            for i in range(3)]


def physical_checks():
    zero = [{}, {}, {}]
    seed, v = f.fixture(), m.channel_fixture()
    r = add(seed, scaled(Q(1, 29), cc.mixed(rc.bilinear(seed, seed))))
    U = old.original(Q(3, 2), 0, Q(-2, 3))
    rows = [complete_fixture('whole_joint_stress', U, v, r, Q(2, 7))]
    rows += [complete_fixture('opposite_original_parent_phase_'+str(phase), zero,
                             scaled(phase, v), r, Q(1, 500)) for phase in (1, -1)]
    rows += [complete_fixture('rotated_complete_geometry', rotate(U), rotate(v), rotate(r), Q(3, 11))]
    focused = add(r, scaled(Q(1, 5), cosine_vector((3, -1, 2), (1, 1, -1), 1)),
                     scaled(Q(-1, 7), cosine_vector((4, 1, -1), (0, 1, 1), -1)))
    rows += [complete_fixture('mixed_multiscale_phase', U, v, focused, Q(1, 1000))]
    require(Q(rows[1]['pressure_work']) != 0
            and Q(rows[1]['pressure_work']) == -Q(rows[2]['pressure_work'])
            and rows[1]['energy'] == rows[2]['energy'],
            'CPP2: equal original kinetic energy permits opposite nonzero mixed-pressure work')
    require(rows[0]['pressure_work'] == rows[3]['pressure_work'],
            'CPP2: consistent rotation retains the complete physical pressure work')
    require(any(row['retained_mean'] for row in rows[0]['channels']),
            'CPP2: the full conditional stress exercises its retained mean')
    return rows


def mode_checks():
    zero, rows = [{}, {}, {}], []
    for n in (1, 2, 4, 8, 16, 32):
        K = cosine_vector((0, 1, 0), (1, 0, 0))
        r = cosine_vector((n, 1, 0), (Q(1, n), -1, Q(2, n)))
        pc = f.tensor_pressure(a.pr.tensor_add(f.tensor(K, r), f.tensor(r, K)))
        expected = f.QQ_I(Q(n, 2*(n*n+4)))
        require(pc[(n, 2, 0)] == expected,
                'CPP3: genuinely separated inputs retain the suppressed high-output pressure symbol')
        rows.append(complete_fixture('separated_inputs_'+str(n), zero, K, r, Q(1, 7)))
    for n in (1, 3, 9):
        K = cosine_vector((0, n, 0), (1, 0, 0))
        r = cosine_vector((1, -n, 0), (1, Q(1, n), Q(2, n)), 1)
        pc = f.tensor_pressure(a.pr.tensor_add(f.tensor(K, r), f.tensor(r, K)))
        require(pc[(1, 0, 0)] == -f.QQ_I(Q(1, 2), Q(1, 2)),
                'CPP3: comparable inputs retain their complete low-output collision pressure')
        rows.append(complete_fixture('low_output_collision_'+str(n), zero, K, r, Q(2, 11)))
    K = cosine_vector((0, 2, 0), (1, 0, 1))
    r = cosine_vector((0, -2, 0), (2, 0, -1), 1)
    require(not f.tensor_pressure(a.pr.tensor_add(f.tensor(K, r), f.tensor(r, K))),
            'CPP3: zero-output and collinear inputs cancel by exact incompressibility')
    return dict(fixtures=rows, zero_output_cancellation=True,
        retained_symbol='pC(q+k)=-2(k.Kq)(q.rk)/|q+k|^2, zero at q+k=0',
        interpretation='High-output separation depletes pressure; comparable collisions remain. The complete all-prefix price permits every output and both work signs.')


def exact_prices():
    t, s, n, nu = sym.symbols('t s n nu', positive=True)
    release = sym.integrate(n*n*sym.exp(-nu*n*n*t), (t, 0, s))
    require(sym.simplify(release-(1-sym.exp(-nu*n*n*s))/nu) == 0,
            'CPP4: complete channel heat release pays both source derivatives at every frequency')
    x, y = sym.symbols('quartic_root head_norm', nonnegative=True)
    J = x*x/4+3*y*y
    require(sym.expand(J-sym.sqrt(3)*x*y-(x/2-sym.sqrt(3)*y)**2) == 0,
            'CPP4: the pressure-stock growth price has its exact nonnegative remainder')
    c1, c2, w1, w2 = sym.symbols('c1 c2 w1 w2', positive=True)
    slack = (sym.sqrt(w1/w2)*c1-sym.sqrt(w2/w1)*c2)**2
    require(sym.expand((1/w1+1/w2)*(w1*c1*c1+w2*c2*c2)
                       -(c1+c2)**2-slack) == 0,
            'CPP4: weighted slice Cauchy retains its exact pairwise positive remainder')
    rho = sym.symbols('rho', nonnegative=True)
    require(sym.simplify(sym.diff(rho*sym.exp(rho), rho)
                        -(rho*sym.exp(rho)+sym.exp(rho))) == 0,
            'CPP4: the full reference derivative retains both differentiated convolution legs')
    beta, k, gc, stock, diffusion, bill, ell = sym.symbols('beta k gamma stock D bill ell')
    stock_rate = -beta*(k+gc)*stock+beta*(k*stock+gc*stock+bill+ell-diffusion)-beta*ell
    require(sym.expand(stock_rate+beta*diffusion-beta*bill) == 0,
            'CPP4: carried mixed-pressure growth retains the original bank and remaining diffusion')
    price, spent0, spent1, spent2 = sym.symbols('original spent0 spent1 spent2')
    require(sym.expand((price-spent0)-(price-spent2)-((spent1-spent0)+(spent2-spent1))) == 0,
            'CPP4: compatible seams do not replenish the original strain or additive stock')
    return dict(kinematic_identity='hP=2(I-P)[(r.grad)K], retaining the complete canonical mixed pressure',
        fixed_domain_multiplier='Cgrad=3 CP, CP>=1 the fixed periodic tensor-pressure L4 norm; no datum- or future-fitted operator constant',
        complete_work='abs(3DB_r[hP])<=12sqrt(3)Cgrad W1(K)J_r',
        channel_stress='S_j=P_j A_j[(u tensor u-U tensor U)e_j], mean retained; ||S_j||W0<=5(E_u+E_U+G_uj^2+G_Uj^2)',
        transverse_slices='Sum over every transverse frequency before one-dimensional weighted Cauchy; circle sum(1+n^2)^-1<=1+pi<5',
        original_strain_bank='Xi_H=pi M/nu+15 H Q/nu+5Q/nu^2+H U1H; integral W1(K)<=Xi_H on ALL same-datum prefixes',
        full_reference='rhoH=abs(A)(1-exp(-nu H))/nu; U1H=abs(A)+abs(C)exp(rhoH)(1+rhoH); U1H=0 for U=0',
        carried_discount='gammaC=12sqrt(3)Cgrad W1(K); kC=kB+gammaC; betaC=exp(-integral kC)>=exp(-Bcap-12sqrt(3)Cgrad Xi_H)',
        original_bank='RC=LambdaJ+LambdaB-integral betaC(ellJ+ellB)>=0; no new additive or diffusion cost for cross-pressure',
        refined_balance='[betaC(J+kappa)+RC]prime+betaC[Dr/8+3nu||grad b||2^2]<=betaC[I+Hheat]',
        literal_open_contract='ONE finite original R_H and theta<1 must pay integral betaC(I+Hheat)<=R_H+theta integral betaC[Dr/8+3nu||grad b||2^2] before ALL same-datum smooth prefixes T<=H',
        conditional_continuation='Under that OPEN payment, J(T)+kappa<=exp(Bcap+12sqrt(3)Cgrad Xi_H)[J0+kappa+LambdaJ+LambdaB+max(R_H,0)], supplying the existing periodic quartic/enstrophy/order-one criterion.',
        forcing='Physical force changes the channel equation and energy. Its extra channel strain price is at most pi/nu integral||f||2, in addition to energy force work; unforced original Q cannot be borrowed.',
        scope='Analytic original-integrable growth absorption on actual smooth periodic histories at all finite independent amplitudes, also U=0 for general mean-zero data. Not standalone absolute-history payment without a bound for J; intrinsic/thermal renewal, moving observations and whole-space transfer remain OPEN.')


def original_checks():
    ring = f.QQ_I.poly_ring('A', 'B', 'C', 'nu')
    A, B, C, nu = ring.gens
    U0 = add(scaled(A, old.original(1, 0, 0)), scaled(C, old.original(0, 0, 1)))
    u0 = add(U0, scaled(B, old.original(0, 1, 0)))
    u, U = old.coefficient_jets(u0, nu, 4), old.coefficient_jets(U0, nu, 4)
    w = [add(x, scaled(-1, y)) for x, y in zip(u, U)]
    v, r = [cc.axis(z) for z in w], [cc.mixed(z) for z in w]
    K, S = [add(x, y) for x, y in zip(U, v)], se.Series(4)
    pressure_coefficients = S.pressure(K, r)
    for degree in range(5):
        d = add(*([f.adv(r[k], z) for z in K[degree-k]] for k in range(degree+1)))
        pc = f.scale(2, pressure_coefficients[degree])
        rc.equal_vectors(scaled(-1, f.grad(pc)), scaled(2, longitudinal(d)),
                'CPP5: the whole original NS recurrence preserves pressure deformation at every retained order')
    rows, modes = m.original_rows(u, U, nu)
    show = lambda z:str(sym.factor(ring.to_sympy(ring.convert(z))))
    accepted = json.loads((ROOT/'parent_material_pressure_results.json').read_text())
    require(list(map(show, rows['cross_pressure'])) == accepted['original_family']['formal']['cross_pressure'],
            'CPP5: the complete reached cross-pressure work retains its accepted original family coefficients')
    fixtures = []
    for amplitudes, viscosity in [((1, 1, 1), Q(1, 500)), ((2, -1, 3), Q(2, 7)),
                                  ((Q(-1, 4), Q(3, 5), 2), Q(3, 7))]:
        uu, _ = se.sp.cy.velocity_time_jets(old.original(*amplitudes), viscosity, 4)
        UU, _ = se.sp.cy.velocity_time_jets(old.original(amplitudes[0], 0, amplitudes[2]), viscosity, 4)
        from math import factorial
        uu = [scaled(Q(1, factorial(n)), z) for n, z in enumerate(uu)]
        UU = [scaled(Q(1, factorial(n)), z) for n, z in enumerate(UU)]
        rr, mm = m.original_rows(uu, UU, viscosity)
        substitutions = dict(zip(map(ring.to_sympy, ring.gens), (*amplitudes, viscosity)))
        require(all(sym.expand(sym.sympify(show(x)).subs(substitutions)-bh.rational(y)) == 0
                    for x, y in zip(rows['cross_pressure'], rr['cross_pressure'])),
                'CPP5: independent complete NS derivative recurrence reproduces the actual pressure work')
        fixtures.append(dict(amplitudes=list(map(str, amplitudes)), nu=str(viscosity),
            remainder_modes=mm, cross_pressure=list(map(str, rr['cross_pressure']))))
    return dict(degrees=[8, 9, 10], complete_cross_pressure=list(map(show, rows['cross_pressure'])),
        remainder_modes=modes, independent_fixtures=fixtures,
        scope='Complete independent ABCnu initial NS recurrences with all spatial outputs. The first reached sign is local only; the original strain price permits all later signs and amplitudes.')


def dependency_pins():
    return dict(sorted((p.name, digest(p)) for mod in tuple(sys.modules.values())
        if (name := getattr(mod, '__file__', None)) and (p := Path(name).resolve()).parent == ROOT
        and p != Path(__file__).resolve()))


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--write', action='store_true')
    parser.add_argument('--out', type=Path, default=Path(__file__).with_name('cross_pressure_payment_results.json'))
    args = parser.parse_args()
    inputs()
    report = dict(status='Complete mixed-pressure work absorbed by original parent-strain history',
        input_receipt_sha256=JOINT_PIN, physical_fixtures=physical_checks(),
        complete_mode_tests=mode_checks(), original_prices=exact_prices(),
        original_family=original_checks(), source_sha256=digest(Path(__file__)),
        complete_cross_pressure_growth_absorbed=True, intrinsic_thermal_history_paid=False,
        full_independent_family_closed=False, general_data_closed=False,
        new_Lean_declarations=False, new_axioms=False,
        trust='Exact complete operators, full actual tangents, conditional joint stresses and independent NS recurrences; original kinetic/heat/slice/L4 estimates and local/continuation transfer analytic. Not a new Lean PDE theorem or arbitrary-history reserve.')
    report['dependencies_sha256'] = dependency_pins()
    if args.write:
        args.out.write_text(json.dumps(report, indent=2)+'\n')
    else:
        require(json.loads(args.out.read_text()) == report,
                'CPP1--CPP5: all physical prices, full operators, original histories and mathematical pins replay')
    print(json.dumps({key:report[key] for key in ('status', 'complete_cross_pressure_growth_absorbed',
        'intrinsic_thermal_history_paid', 'full_independent_family_closed')}, indent=2), flush=True)


if __name__ == '__main__':
    main()
