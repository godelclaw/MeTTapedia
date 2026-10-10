#!/usr/bin/env python3
"""Original kinetic dissipation pays generated planar departure interactions.

The full generated fluid and its stochastic value remain on the same state.
Complete pressure, deformation and averaging operators are reconstructed
before pricing their generated planar-parent contribution to the departure
observer. The universal PDE estimates are analytic, supported here by exact
identities, scalar prices and independent actual-original NS recurrences.
The remaining joint full-state pressure/Bellman history is still open.
"""
import argparse
from fractions import Fraction as Q
from math import factorial
import json
from pathlib import Path
import sys

import sympy as sym
import planar_departure_payment as accepted

f, c, rc, cc, heat, old = accepted.f, accepted.c, accepted.rc, accepted.cc, accepted.heat, accepted.old
add, scale, require = accepted.add, accepted.scale, accepted.require
ROOT = Path(__file__).resolve().parent
INPUT_PIN = '444ee5893a5f36b1a8dfcccce63d3c2a77bad0227327d08b4e25dc037ee6bb96'
ZERO = [{}, {}, {}]
MIXED_RETURN = Q(1518968629, 17692403097600)
DEFORMATION_RETURN = Q(1133, 179159040)


def inputs():
    path = ROOT/'planar_departure_payment_results.json'
    require(c.digest(path) == INPUT_PIN,
            'GPP1: the accepted complete departure receipt retains its exact bytes')
    row = json.loads(path.read_text())
    require(c.digest(ROOT/'planar_departure_payment.py') == row['source_sha256'],
            'GPP1: the incoming physical observer source is unchanged')
    for name, pin in row['dependencies_sha256'].items():
        require(Path(name).name == name and c.digest(ROOT/name) == pin,
                'GPP1: every complete incoming mathematical source is pinned')
    accepted.inputs()


def mean(z):
    return {k:v for k, v in z.items() if k[2] == 0}


def physical_sources(q):
    s, r = accepted.planar(q), accepted.departure(q)
    pr = old.pressure(r)
    pc = f.scale(2, f.tensor_pressure(f.tensor(s, r)))
    return dict(self_pressure=scale(-1, f.grad(pr)),
        mixed_pressure=scale(-1, f.grad(pc)),
        deformation=accepted.departure(scale(-1, [f.adv(r, row) for row in s])),
        averaging=accepted.planar([f.adv(r, row) for row in r]))


def complete_fixture(name, q):
    s, r = accepted.planar(q), accepted.departure(q)
    for w in (q, s, r): c.physical(w)
    g = [f.mul(f.dot(r, r), row) for row in r]
    receiver = scale(4, g)
    pq, pr = old.pressure(q), old.pressure(r)
    pc = f.scale(2, f.tensor_pressure(f.tensor(s, r)))
    f.equal(pq, f.add(pr, pc),
            'GPP2: canonical pressure retains both shared mixed covariance legs')
    require(not any(accepted.planar(f.grad(pq))) and not any(rc.bilinear(s, s)),
            'GPP2: the genuine planar parent has zero self-source and no projected pressure gradient')
    ch = [mean(row) for row in r[:2]]
    require(not mean(r[2]) and not f.add(*(f.diff(ch[j], j) for j in range(2))),
            'GPP2: only the vertical departure average vanishes; horizontal means remain solenoidal')
    source = physical_sources(q)
    costs = {key:heat.vector_pair(receiver, row) for key, row in source.items()}
    actual = heat.vector_pair(receiver, accepted.departure(rc.bilinear(q, q)))
    require(not(actual-sum(costs.values(), f.ZERO)),
            'GPP2: every complete intrinsic pressure, deformation and averaging contribution reconstructs')
    require(not heat.vector_pair(receiver, [f.adv(s, row) for row in r])
            and not heat.vector_pair(receiver, [f.adv(r, row) for row in r]),
            'GPP2: scalar quartic transport cancels before projection, without erasing its averaging leg')
    m = mean(g[2]); stress = [mean(f.mul(r[j], r[2])) for j in range(2)]
    divstress = f.add(*(f.diff(stress[j], j) for j in range(2)))
    avg_ibp = -4*sum((heat.scalar_pair(f.diff(m, j), stress[j]) for j in range(2)), f.ZERO)
    require(not(costs['averaging']-4*heat.scalar_pair(m, divstress))
            and not(costs['averaging']-avg_ibp),
            'GPP2: the nonlinear averaging source equals its full joint-stress integration by parts')
    deform_direct = -4*sum((heat.scalar_pair(g[2], f.mul(f.add(r[j], f.scale(-1, ch[j])),
                                                            f.diff(s[2], j))) for j in range(2)), f.ZERO)
    joint = [mean(f.mul(g[2], r[j])) for j in range(2)]
    deform_ibp = 4*heat.scalar_pair(s[2], f.add(
        *(f.diff(joint[j], j) for j in range(2)),
        *(f.scale(-1, f.mul(ch[j], f.diff(m, j))) for j in range(2))))
    require(not(costs['deformation']-deform_direct) and not(costs['deformation']-deform_ibp),
            'GPP2: horizontal mean feedback and generated planar deformation both survive the exact variation')
    divg = f.add(*(f.diff(g[j], j) for j in range(3)))
    require(not(costs['self_pressure']-4*heat.scalar_pair(pr, divg))
            and not(costs['mixed_pressure']-4*heat.scalar_pair(pc, divg)),
            'GPP2: both complete pressure sources equal independent scalar pressure-work variations')
    return dict(name=name, generated_modes=cc.mode_count(q),
        horizontal_mean_modes=len(set().union(*(set(row) for row in ch))),
        costs={key:str(z) for key, z in costs.items()}, complete_work=str(actual),
        scope='Smooth admissible initial fields and full unforced tangents, not asserted as later coupled-family seams.')


def complete_operators():
    seed = add(f.fixture(), scale(Q(1, 13), c.cosine_vector((2, 1, -1), (1, -1, 1), 1)),
               c.cosine_vector((1, 2, 0), (0, 0, 1)))
    rows = [complete_fixture('joint_intrinsic_phase_'+str(sign),
              add(seed, scale(Q(sign, 19), rc.bilinear(seed, seed)))) for sign in (0, 1, -1)]
    require(all(Q(rows[1]['costs'][key])*Q(rows[2]['costs'][key]) < 0
                for key in ('self_pressure', 'mixed_pressure', 'deformation', 'averaging')),
            'GPP2: generic exact fixtures retain opposite nonzero work in every intrinsic source')
    require(all(row['horizontal_mean_modes'] > 0 for row in rows),
            'GPP2: the fixtures exercise actual horizontal zero-z parents rather than silently deleting them')
    return rows


def scalar_prices():
    x, a, e = sym.symbols('x a e', nonnegative=True)
    require(sym.expand(256*e**3*(e*x**4-a*x**3)+27*a**4)
            == sym.expand((4*e*x-3*a)**2*(16*e**2*x**2+8*e*a*x+3*a**2)),
            'GPP3: exact quartic Young defect has a nonnegative factorization')
    require(sym.expand(4*e*(e*x**2-a*x)+a*a) == sym.expand((2*e*x-a)**2),
            'GPP3: exact quadratic Young defect pays the remaining diffusion leg')
    delta, nu, B, Fs, C, C26, G = sym.symbols('delta nu B Fs C C26 G', positive=True)
    require(sym.cancel(27*(4*B**4*Fs*C)/(256*(2*delta*nu)**3)
                       -27*B**4*Fs*C/(512*delta**3*nu**3)) == 0,
            'GPP3: complete mixed/deformation cubic diffusion price retains its exact coefficient')
    require(sym.cancel(B*B*sym.sqrt(Fs)*C/(4*(2*delta*nu))
                       -B*B*sym.sqrt(Fs)*C/(8*delta*nu)) == 0
            and sym.cancel((24*C26)**2*G*C/(4*(4*delta*nu))
                           -36*C26*C26*G*C/(delta*nu)) == 0,
            'GPP3: the mixed-pressure and averaging prices consume only their assigned departure diffusion')
    require(27/(512*Q(1, 8)**3) == 27 and 1/(8*Q(1, 8)) == 1
            and 36/Q(1, 8) == 288 and Q(1, 2)-Q(1, 8)-Q(1, 8) == Q(1, 4),
            'GPP3: both complete generated-parent prices leave a quarter of departure diffusion')
    require(Q(1, 4)+Q(1, 8) == Q(3, 8)
            and Q(1, 8)+Q(1, 2) == Q(5, 8)
            and Q(1, 4)+Q(1, 2) == Q(3, 4),
            'GPP3: pressure source, receiver and vertical gradient use exact dual mixed Holder exponents')
    E0, CL = sym.symbols('E0 CL', positive=True)
    require(sym.simplify(288*C26*C26/nu*(2*E0/nu)-576*C26*C26*E0/nu**2) == 0
            and sym.simplify(27*B**4/nu**3*(8*CL*E0**2/nu)
                             -216*CL*B**4*E0**2/nu**4) == 0
            and sym.simplify(B*B/nu*(2*sym.sqrt(CL)*E0/nu)
                             -2*sym.sqrt(CL)*B*B*E0/nu**2) == 0,
            'GPP4: every generated growth coefficient has one finite original kinetic bank')
    require(sym.simplify((2*sym.sqrt(CL)*sym.sqrt(E0)*sym.sqrt(1/(2*nu))
                         *sym.sqrt(2*E0/nu))**2-4*CL*E0**2/nu**2) == 0,
            'GPP4: the time-integrated planar square-root stock needs only original energy and dissipation')
    return dict(constants='CL,C24,C26,CM>=1 fixed by normalized T2/T3 and norm exponents, never fitted from data or fixtures',
        pressure_input='Full tensor pressure bounded on Lxy^(8/3)Lz^4; primary mixed-norm Calderon-Zygmund estimate plus regularized periodic multiplier restriction',
        planar_stock='Fs=||h||4^4<=CL Eh Gh; int Fs<=8CL E0^2/nu, int sqrt(Fs)<=2sqrt(CL)E0/nu',
        ordinary_resources='E0=||original u0||2^2, Eq<=4E0 exp(-2nu t), int Gr<=int Gq<=2E0/nu',
        averaging='abs(Iavg)<=Dr/8+(288 C26^2/nu)Gr C',
        joint_generated_parent='abs(Imixedp+Ideform)<=Dr/8+[27Bstar^4 Fs/nu^3+Bstar^2sqrt(Fs)/nu]C',
        Bstar='C24(28+24sqrt(3)CM)',
        growth='kgen=288C26^2 Gr/nu+27Bstar^4 Fs/nu^3+Bstar^2sqrt(Fs)/nu',
        original_bank='Kgen=576C26^2 E0/nu^2+216CL Bstar^4 E0^2/nu^4+2sqrt(CL)Bstar^2 E0/nu^2',
        trust='Exact scalar prices and source identities; slice Holder/GN, mixed-norm pressure, physical energy and all-prefix reserve estimates analytic.')


def source_histories(q):
    rows = q+[ZERO]*max(0, 6-len(q))
    s, r = list(map(accepted.planar, rows)), list(map(accepted.departure, rows))
    def tensor_pressure(x, y, n):
        return f.tensor_pressure([[f.add(*(f.mul(x[j][i], y[n-j][k])
                    for j in range(n+1))) for k in range(3)] for i in range(3)])
    sources = {key:[] for key in ('self_pressure', 'mixed_pressure', 'deformation', 'averaging')}
    for n in range(6):
        sources['self_pressure'].append(scale(-1, f.grad(tensor_pressure(r, r, n))))
        sources['mixed_pressure'].append(scale(-2, f.grad(tensor_pressure(s, r, n))))
        sources['deformation'].append(accepted.departure(scale(-1, add(
                    *([f.adv(r[j], row) for row in s[n-j]] for j in range(n+1))))))
        sources['averaging'].append(accepted.planar(add(
                    *([f.adv(r[j], row) for row in r[n-j]] for j in range(n+1)))))
    return sources


def work_histories(q):
    sources = source_histories(q); rr=list(map(accepted.departure, q))+[ZERO]*4
    square = [f.add(*(f.dot(rr[j], rr[n-j]) for j in range(n+1))) for n in range(9)]
    receiver = [scale(4, add(*([f.mul(square[j], row) for row in rr[n-j]]
                        for j in range(n+1)))) for n in range(9)]
    costs = {key:[sum((heat.vector_pair(receiver[j], source[n-j])
                     for j in range(max(6, n-5), min(n, 8)+1)), f.ZERO)
                    for n in range(12)] for key, source in sources.items()}
    total = accepted.departure_work(q)
    require(all(not(total[n]-sum((row[n] for row in costs.values()), f.ZERO)) for n in range(12)),
            'GPP5: complete original joint source histories reconstruct every intrinsic departure coefficient')
    return costs


def independent_work_histories(q):
    """Scalar quartic-product variations of independently generated full NS jets."""
    ser = heat.se.Series(11)
    rr = list(map(accepted.departure, q))+[ZERO]*7
    square = ser.dot(rr, rr)
    return {key:[4*z for z in ser.pair(square, ser.dot(rr, source+[ZERO]*6))]
            for key, source in source_histories(q).items()}


def original_histories():
    ring = f.QQ_I.poly_ring('A', 'B', 'C', 'nu'); A, B, C, nu = ring.gens
    initial = add(scale(A, old.original(1, 0, 0)), scale(B, old.original(0, 1, 0)),
                  scale(C, old.original(0, 0, 1)))
    u = old.coefficient_jets(initial, nu, 4)
    a = [scale((-nu)**n/Q(factorial(n)), initial) for n in range(5)]
    q = [add(x, scale(-1, y)) for x, y in zip(u, a)]
    accepted.accepted.accepted.generated_recurrences(a, q, nu)
    costs = work_histories(q)
    expected = dict(self_pressure=f.ZERO, mixed_pressure=-MIXED_RETURN*A**6*B**4*C**6,
                    deformation=DEFORMATION_RETURN*A**6*B**4*C**6, averaging=f.ZERO)
    require(all(all(not(z) for z in row[:11]) and not(row[11]-expected[key])
                for key, row in costs.items()),
            'GPP5: all-amplitude original histories expose positive deformation and greater negative mixed pressure')
    require(MIXED_RETURN-DEFORMATION_RETURN == accepted.RETURN_CONSTANT,
            'GPP5: the complete signed first return agrees with the accepted joint recurrence')
    histories = []
    for amps, viscosity in [((1, 1, 1), Q(1, 500)), ((3, 1, 1), Q(1, 5000)),
                           ((1, 3, 2), Q(2, 7)), ((2, -1, 3), Q(2, 7)), ((0, 2, 3), Q(1, 5))]:
        data = old.original(*amps)
        derivatives, _ = heat.se.sp.cy.velocity_time_jets(data, viscosity, 4)
        uu = [scale(Q(1, factorial(n)), z) for n, z in enumerate(derivatives)]
        aa = [scale(Q((-viscosity)**n, factorial(n)), data) for n in range(5)]
        qq = [add(x, scale(-1, y)) for x, y in zip(uu, aa)]
        accepted.accepted.accepted.generated_recurrences(aa, qq, viscosity)
        direct, scalar = work_histories(qq), independent_work_histories(qq)
        amplitude = Q(amps[0])**6*Q(amps[1])**4*Q(amps[2])**6
        law = dict(self_pressure=Q(0), mixed_pressure=-MIXED_RETURN*amplitude,
                   deformation=DEFORMATION_RETURN*amplitude, averaging=Q(0))
        require(all(all(not(x-y) for x, y in zip(direct[key], row))
                    and all(not(z) for z in row[:11]) and not(row[11]-law[key])
                    for key, row in scalar.items()),
                'GPP5: five independent pressure-gradient NS recurrences verify every complete signed source coefficient')
        histories.append(dict(amplitudes=list(amps), nu=str(viscosity),
            coefficients={key:list(map(str, row)) for key, row in scalar.items()}))
        print('Independent complete intrinsic anatomy checked: '+str(amps), flush=True)
    show = lambda z:str(sym.factor(ring.to_sympy(ring.convert(z))))
    return dict(degrees=list(range(12)), formal_coefficients={key:list(map(show, row)) for key, row in costs.items()},
        independent_NS_histories=histories, complete_NS_depth=4,
        degree_coverage='r begins at degree2; the cubic receiver at6 and intrinsic source at3. Work through11 needs only q1..q4. Every spatial convolution output is retained.',
        scope='Actual original smooth local histories transfer these derivatives analytically; no later sign, current large-budget value derivative or full family payment is assigned.')


def physical_payment():
    return dict(original_state='a=heat(original u0), q=u-a, q0=0, s=(0,0,average_z q3), r=q-s; full pressure, phases, modes and all generated parents retained',
        joint_bill='IR=Iselfp+Imixedp+Ideform+Iavg; Iselfp=-4<|r|^2r,grad p(r)>; all horizontal zero-z parents remain in r',
        paid_analytic='ENTIRE mixed pressure, generated planar deformation and nonlinear averaging work of IR, with either sign on every smooth periodic prefix at every finite amplitude',
        reserve='beta_new=beta_geom exp(-int kgen); Sigma_new=beta_new[J(q)+V_xi(q)+kappa+F(r)]; beta_new>=exp(-Kgeom-Kgen)>0',
        original_capital='Sigma_new(0)=kappa=||original u0||4^4/4 EXACTLY; no added or refreshed credit',
        all_prefix_balance='Sigma_new prime+beta_new[Dfull(q)+Dr/4]<=beta_new[P_a+Iselfp]',
        complete_unpaid='P_a=DJ_q[N(q)]+Dminus_xi(q;N(q)) remains ENTIRE full-state joint work. Its planar interactions have not separately been erased. Iselfp is also retained.',
        consumer='ONE finite original RH and theta<1 paying integral beta_new[P_a+Iselfp]<=RH+theta integral beta_new[Dfull(q)+Dr/4] before ALL original prefixes gives F(q)<=4exp(Kgeom+Kgen)(kappa+max(RH,0)), hence full-fluid L4 continuation.',
        seams='Carry a,q,r,h,remaining xi,beta,kappa,original energy and spent strain/heat-square/Gr/Fs resources; never restart or refill.',
        domain='Smooth mean-zero normalized periodic data. The original independent coupled family is included at all finite amplitudes. No whole-space averaging/spectral-decay transfer is claimed.',
        forcing='Original kinetic dissipation used here is unforced; an applied force adds its own energy and observer work. Auxiliary passive controls are not applied fluid forcing.',
        trust='Physical GN/Holder, mixed-norm pressure, all-prefix original energy payment and continuation transfer analytic; exact finite operators and scalar coefficients checked, not new Lean PDE certificates.')


def main(args):
    inputs()
    operators, prices = complete_operators(), scalar_prices()
    print('Complete generated-parent sources and original scalar banks checked', flush=True)
    histories = original_histories()
    result = dict(complete_intrinsic_operators=operators, analytic_prices=prices,
        actual_original_histories=histories, analytic_all_prefix_payment=physical_payment(),
        input_receipt_sha256=INPUT_PIN, source_sha256=c.digest(Path(__file__)),
        generated_planar_departure_paid_analytic=True, complete_independent_family_paid=False,
        arbitrary_history_paid=False, new_Lean_PDE_certificate=False)
    result['dependencies_sha256'] = dict(sorted((path.name, c.digest(path)) for mod in tuple(sys.modules.values())
        if (name:=getattr(mod, '__file__', None)) and (path:=Path(name).resolve()).parent == ROOT
        and path != Path(__file__).resolve()))
    target = Path(__file__).with_name('generated_planar_parent_payment_results.json')
    encoded = json.dumps(result, indent=2)+'\n'
    if args.write_results: target.write_text(encoded)
    else: require(target.read_text() == encoded, 'GPP6: fresh replay matches every accepted receipt byte')
    print(json.dumps(dict(status='Complete generated planar departure prices checked',
        source_sha256=result['source_sha256'], independent_histories=len(histories['independent_NS_histories']),
        generated_planar_departure_paid_analytic=True, full_family_paid=False), indent=2), flush=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write-results', action='store_true')
    main(parser.parse_args())
