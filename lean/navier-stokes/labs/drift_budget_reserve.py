#!/usr/bin/env python3
"""A parent-strain budget pays transport in the complete thermal observer.

Exact full pressure and heat commutators support an analytic Bellman value
over passive stochastic histories. Actual NS parents spend one original
strain budget; direct pressure, deformation and born variations have finite
original growth prices. Intrinsic and full joint channel recharge remain.
Auxiliary drift controls are not identified with forced or unforced fluids.
"""
import argparse
from fractions import Fraction as Q
import json
from pathlib import Path
import sys

import sympy as sym
import remainder_heat_reserve as heat

f, c, rc, cc, old = heat.f, heat.c, heat.rc, heat.cc, heat.old
add, scale, require = c.add, c.scaled, c.require
ROOT = Path(__file__).resolve().parent
INPUT_PIN = '108b4c50cb621fc2afe4a7443065aace40282f28733b7fdf7afba8c3f6c552e7'


def inputs():
    path = ROOT/'remainder_heat_reserve_results.json'
    require(c.digest(path) == INPUT_PIN,
            'DBR1: the complete accepted remainder-heat receipt retains its exact bytes')
    row = json.loads(path.read_text())
    require(c.digest(ROOT/'remainder_heat_reserve.py') == row['source_sha256'],
            'DBR1: the accepted complete physical source is unchanged')
    for name, pin in row['dependencies_sha256'].items():
        require(Path(name).name == name and c.digest(ROOT/name) == pin,
                'DBR1: all accepted mathematical dependencies retain their bytes')
    heat.inputs()


def tensor_sum(*matrices):
    return [[f.add(*(m[i][j] for m in matrices)) for j in range(3)] for i in range(3)]


def transport(K, w):
    return scale(-1, [f.adv(K, z) for z in w])


def tensor_transport(K, matrix):
    return [[f.scale(-1, f.adv(K, z)) for z in row] for row in matrix]


def pressure_commutator(K, matrix):
    return f.add(f.tensor_pressure(tensor_transport(K, matrix)),
                 f.adv(K, f.tensor_pressure(matrix)))


def heat_variation(w, direction):
    b, d = heat.observer_fields(w)
    db = f.add(f.dot(w, direction),
               f.tensor_pressure(tensor_sum(f.tensor(w, direction), f.tensor(direction, w))))
    gw = [[f.diff(v, j) for v in w] for j in range(3)]
    gz = [[f.diff(v, j) for v in direction] for j in range(3)]
    dg = tensor_sum(*(tensor_sum(f.tensor(v, z), f.tensor(z, v)) for v, z in zip(gw, gz)))
    dd = f.add(f.trace(dg), f.scale(2, f.tensor_pressure(dg)))
    return -6*(heat.scalar_pair(db, d)+heat.scalar_pair(b, dd))


def fourth_moment(w):
    square = f.dot(w, w)
    return heat.bh.rational(heat.scalar_pair(square, square))


def complete_transport_identity(K, w):
    b, d = heat.observer_fields(w)
    g = c.j.gradient_stress(w)
    gradients = [[f.diff(v, j) for v in w] for j in range(3)]
    deformation = [[{} for _ in range(3)] for _ in range(3)]
    for i in range(3):
        for j in range(3):
            row = tensor_sum(f.tensor(gradients[i], gradients[j]),
                             f.tensor(gradients[j], gradients[i]))
            deformation = tensor_sum(deformation,
                [[f.mul(f.diff(K[j], i), z) for z in line] for line in row])
    Cp = pressure_commutator(K, f.tensor(w, w))
    Cg = pressure_commutator(K, g)
    assembled = (-6*heat.scalar_pair(Cp, d)-12*heat.scalar_pair(b, Cg)
                 +6*heat.scalar_pair(b, f.add(f.trace(deformation),
                                      f.scale(2, f.tensor_pressure(deformation)))))
    require(heat_variation(w, transport(K, w)) == assembled,
            'DBR2: full material thermal transport retains pressure and both gradient-strain legs')
    correction = [f.scale(-1, f.add(*(
        f.diff(f.mul(f.add(f.diff(K[j], i), f.diff(K[i], j)), f.diff(w[a], j)), i)
        for i in range(3) for j in range(3)))) for a in range(3)]
    rc.equal_vectors(add([f.lap(v) for v in transport(K, w)],
                        scale(-1, transport(K, [f.lap(v) for v in w]))), correction,
            'DBR2: heat/transport keeps the complete divergence-form symmetric-strain commutator')
    return assembled


def projector_symbol(k):
    norm = sum(d*d for d in k)
    return [Q(-k[i]*k[j], norm) if norm else Q(0)
            for i in range(3) for j in range(3)]


def cross(a, b):
    return (a[1]*b[2]-a[2]*b[1], a[2]*b[0]-a[0]*b[2], a[0]*b[1]-a[1]*b[0])


def kernel_checks():
    cases = 0
    for n in (1, 2, 4, 8, 16, 32, 64):
        for q in ((0, n, 0), (n, 0, -n), (n, n+1, -1)):
            a, b = cross(q, (1, 0, 0)), cross(q, (0, 0, 1))
            vector = tuple(f.QQ_I(x, y) for x, y in zip(a, b))
            require(not sum(q[i]*vector[i] for i in range(3)),
                    'DBR3: complex parent modes are exactly transverse')
            for k in ((0, 0, 0), tuple(-v for v in q),
                      (1, -n, 0), (n+1, 1, -1), (-n, n, 1),
                      tuple(-q[i]+(1 if i == 0 else 0) for i in range(3))):
                output = tuple(k[i]+q[i] for i in range(3))
                difference = sum((x-y)**2 for x, y in
                                 zip(projector_symbol(output), projector_symbol(k)))
                weight = c.absolute_square(sum(vector[i]*k[i] for i in range(3)))
                parent = [{q:v} if v else {} for v in vector]
                for i in range(3):
                    for j in range(3):
                        tensor = [[{} for _ in range(3)] for _ in range(3)]
                        tensor[i][j] = {k:f.QQ_I.one}
                        coefficient = (-f.II*sum(vector[d]*k[d] for d in range(3))
                            *(projector_symbol(output)[3*i+j]-projector_symbol(k)[3*i+j]))
                        f.equal(pressure_commutator(parent, tensor),
                                {output:coefficient} if coefficient else {},
                            'DBR3: independent complete operators retain every signed tensor kernel coefficient')
                bound = 4*sum(v*v for v in q)*sum(c.absolute_square(v) for v in vector)
                require(weight*difference <= bound,
                        'DBR3: complete commutator kernel has a fixed parent-strain price at every output')
                if any(k) and any(output):
                    wedge = cross(k, q)
                    require(difference == Q(2*sum(v*v for v in wedge),
                                             sum(v*v for v in k)*sum(v*v for v in output)),
                            'DBR3: full Frobenius symbol difference retains its exact angle law')
                else:
                    require(weight == 0,
                            'DBR3: zero input/output cancels through actual incompressibility')
                cases += 1
    return dict(complex_mode_cases=cases, independent_signed_tensor_cases=9*cases,
        kernel='-i(Kq.k)[m(k+q)-m(k)]',
        uniform_analytic_price='||[T,-K.grad]M||2<=2 W1(K)||M||2',
        passive_stock_price='|DJ[-K.grad w]|<=6sqrt(3)W1(K)||w||4^4',
        scope='Exact finite kernels support the analytic all-mode Frobenius/Parseval argument, including low-output collisions. The constant is fixed before the fixtures.')


def dilate(w, n):
    return [{tuple(n*d for d in k):value for k, value in row.items()} for row in w]


def material_checks():
    K = c.cosine_vector((0, 4, 0), (1, 0, 1), 1)
    w = f.fixture()
    c.physical(K)
    c.physical(w)
    ring = f.QQ_I.poly_ring('z')
    z, = ring.gens
    cooled = heat.cooled(w, z)
    direction = heat.cooled(transport(K, w), z)
    local = complete_transport_identity(K, cooled)
    defect = heat_variation(cooled, add(direction, scale(-1, transport(K, cooled))))
    full = heat_variation(cooled, direction)
    require(full == local+defect and bool(full) and bool(local) and bool(defect),
            'DBR4: informative full thermal variation retains a nonzero heat/transport defect')
    polynomials = {name:heat.real_coefficients(p, ring)
                   for name, p in [('full', full), ('local', local), ('cooling_defect', defect)]}
    require(polynomials['full'] == {20:Q(64, 231)}
            and polynomials['local'] == {12:Q(64, 231)},
            'DBR4: the complete distinct cooling rates retain their exact coefficients')
    b, _ = heat.observer_fields(w)
    DJ = heat.bh.rational(heat.vector_pair(heat.observer_gradient(w), transport(K, w)))
    require(DJ == heat.bh.rational(6*heat.scalar_pair(b, pressure_commutator(K, f.tensor(w, w))))
            == Q(-80, 231),
            'DBR4: pressure-aware transport stock equals the full pressure commutator')
    W1, F = c.wiener_upper(K, derivative=True), fourth_moment(w)
    require(DJ*DJ <= 108*W1*W1*F*F,
            'DBR4: the complete stock variation meets the fixed strain price')
    for n in (2, 4, 16, 64):
        wn, Kn = dilate(w, n), scale(Q(1, n), dilate(K, n))
        p = heat.real_coefficients(heat_variation(heat.cooled(wn, z),
                         heat.cooled(transport(Kn, wn), z)), ring)
        require(p == {n*n*rate:n*n*value for rate, value in polynomials['full'].items()},
                'DBR4: complete thermal primitives retain the same derivative under matched scale/time transport')
    # A constant drift translates all heat fields together. It costs no strain.
    constant = [{f.ORIGIN:f.QQ_I(v)} if v else {} for v in (1, -2, 3)]
    require(heat_variation(cooled, heat.cooled(transport(constant, w), z)) == 0,
            'DBR4: zero-cost translations leave the full integrated thermal observer unchanged')
    return dict(input_modes=cc.mode_count(w), parent_modes=cc.mode_count(K),
        complete_transport_modes=cc.mode_count(transport(K, w)),
        complete_cooling_coefficients={name:{str(k):str(v) for k, v in p.items()}
                                       for name, p in polynomials.items()},
        integrated_at_exp_negative_horizon_half={name:str(heat.primitive(p, Q(1, 2)))
                                                 for name, p in polynomials.items()},
        stock_transport=str(DJ), matched_scales=[2, 4, 16, 64], free_translation_cancelled=True,
        interpretation='Finite-horizon primitive variations retain the full cooling commutator. They are not claims about an active optimal value or a reset of a reached original-family state.')


def physical_checks():
    r, v = f.fixture(), c.m.channel_fixture()
    U, nu = old.original(Q(3, 2), 0, Q(-2, 3)), Q(2, 7)
    K, u = add(U, v), add(U, v, r)
    for w in (r, v, U, K, u):
        c.physical(w)
    parents = c.m.parents(K, r, U, v)
    require(any(parents['born']) and any(parents['deformation']) and any(parents['cross_pressure']),
            'DBR5: actual data exercise all new direct parent prices')
    rc.equal_vectors(parents['born'], add(rc.bilinear(K, K), scale(-1, rc.bilinear(U, U))),
            'DBR5: the complete born motion is the actual two-parent nonlinear difference')
    complete = cc.mixed(add(old.rhs(u, nu), scale(-1, old.rhs(U, nu)),
                           scale(-nu, [f.lap(z) for z in r])))
    deltaN = add(rc.bilinear(u, u), scale(-1, rc.bilinear(U, U)))
    rc.equal_vectors(deltaN, add(old.rhs(u, nu), scale(-1, old.rhs(U, nu)),
                            scale(-nu, [f.lap(z) for z in add(u, scale(-1, U))])),
            'DBR5: the full joint nonlinear source separates actual channel diffusion exactly')
    channel = scale(-1, cc.axis(deltaN))
    z = add(rc.bilinear(r, r), parents['deformation'], parents['cross_pressure'], parents['born'], channel)
    rc.equal_vectors(complete, add(parents['transport'], z),
            'DBR5: passive comparison plus its full defect reconstructs the actual unforced tangent')
    require(any(channel), 'DBR5: generated joint channel feedback remains nonzero and retained')
    parent_pressure = scale(-1, f.grad(old.pressure(K)))
    rc.equal_vectors(parent_pressure, c.longitudinal([f.adv(K, row) for row in K]),
            'DBR5: whole-fluid parent pressure retains the exact Helmholtz identity')
    rc.equal_vectors(old.rhs(u, nu), add(scale(nu, [f.lap(row) for row in u]),
        transport(K, u), rc.bilinear(r, r), parents['deformation'],
        parents['cross_pressure'], parent_pressure),
            'DBR5: the whole-fluid observer reconstructs every actual NS mode without deleting parent pressure')
    require(any(parent_pressure), 'DBR5: the full-fluid parent-pressure leg is genuinely nonzero')
    whole_intrinsic = heat.bh.rational(heat.vector_pair(heat.observer_gradient(u), rc.bilinear(r, r)))
    remainder_intrinsic = heat.bh.rational(heat.vector_pair(heat.observer_gradient(r), rc.bilinear(r, r)))
    require(whole_intrinsic != remainder_intrinsic,
            'DBR5: full shared observer work is not silently identified with remainder-only work')
    for direction in (rc.bilinear(r, r), parent_pressure):
        def joint_stock(w):
            b, _ = heat.observer_fields(w)
            return fourth_moment(w)/4+3*heat.bh.rational(heat.scalar_pair(b, b))
        values = {n:joint_stock(add(u, scale(n, direction))) for n in (-2, -1, 1, 2)}
        derivative = heat.bh.rational(heat.vector_pair(heat.observer_gradient(u), direction))
        require((values[-2]-8*values[-1]+8*values[1]-values[2])/12 == derivative,
                'DBR5: independent whole-fluid quartic polarization retains intrinsic and parent-pressure legs')
    W1K, W1U = c.wiener_upper(K, True), c.wiener_upper(U, True)
    K2, U2 = fourth_moment(K), fourth_moment(U)
    deformation4 = fourth_moment(parents['deformation'])
    require(deformation4 <= W1K**4*fourth_moment(r),
            'DBR5: full deformation satisfies its pointwise parent-gradient price')
    # These fourth-power elementary products precede the fixed-domain
    # Leray multiplier and the original L6 channel argument in the proof.
    for parent, W1, F in ((K, W1K, K2), (U, W1U, U2)):
        raw = [f.adv(parent, row) for row in parent]
        fourth = fourth_moment(raw)
        require(fourth <= W1**4*F,
                'DBR5: entire direct products keep their complete parent strain price')
    energies = []
    for phase in (1, -1):
        signed = scale(phase, K)
        state = add(signed, r)
        c.physical(state)
        energy = heat.bh.rational(heat.vector_pair(state, state))
        energies.append(str(energy))
        raw = transport(signed, r)
        require(raw == scale(phase, parents['transport']),
                'DBR5: opposite visible parent phases retain their complete transport correlation')
    require(energies[0] == energies[1],
            'DBR5: equal initial kinetic energy does not erase opposite parent phases')
    return dict(nu=str(nu), actual_source_modes=cc.mode_count(complete),
        complete_remainder_defect_modes=cc.mode_count(z),
        joint_channel_modes=cc.mode_count(channel), born_modes=cc.mode_count(parents['born']),
        whole_parent_pressure_modes=cc.mode_count(parent_pressure),
        whole_observer_intrinsic=str(whole_intrinsic), remainder_observer_intrinsic=str(remainder_intrinsic),
        equal_energy_opposite_phases=energies,
        exact_remaining_source='N(r)-Pi[N(u)-N(U)] remains joint in the unpaid observer history',
        scope='Actual admissible smooth initial data and full positive-viscosity NS tangents. Analytic local evolution and original caps, not a constructed singular or arbitrary-horizon solution.')


def analytic_price_checks():
    xi, x, M = sym.symbols('xi x M', nonnegative=True)
    Qxi = sym.Rational(5, 2)+6*sym.sqrt(3)*xi
    require(sym.simplify((128*Qxi/3).subs(xi, 0)-sym.Rational(320, 3)) == 0,
            'DBR6: the uniform controlled quartic price recovers the accepted pure-heat price')
    require(sym.expand(x**4+1-x**3-((x-1)**2*(x*x+x+1)+x)) == 0,
            'DBR6: an exact positive polynomial proves the original-energy-shift growth price')
    kappa = M**4/4
    require(sym.expand(4*(x**4/4+kappa)-x**4-M**4) == 0,
            'DBR6: F^(3/4)<=4(S+kappa)/M uses the same original energy shift')
    return dict(controlled_value='V_xi(r)=sup integral h(w_s)ds over w_s=Delta w-B_s.grad w and integral W1(B)<=xi',
        finite_cap='0<=V_xi<=Qxi F-J; F/4<=S_xi=J+V_xi<=Qxi F; Qxi=5/2+6sqrt(3)xi',
        uniform_variation='All fixed-control quartics and their values have L4 variation price Lxi=(128/3)Qxi. The conservative uniform A1 variation D_H retains all budgets 0<=eta<=XiH.',
        actual_budget='xi(t)=XiH-integral_0^t W1(K)>=0; cooling time s=nu t and drift B=K/nu spend exactly the actual parent strain',
        identified_comparison='upper derivative V_xi(r)<=-Hheat+D_H(r; N(r)+hD+hP+hB-Pi[N(u)-N(U)])',
        born_price='||hB||4<=(1+Cgrad)[V6H W1(K)+Ubar U1H]; V6H is the existing original uniform L6 parent cap',
        new_growth='gamma=(4+8Cgrad)L_H W1(K)+(4L_H/M)(1+Cgrad)[V6H W1(K)+Ubar U1H]',
        original_growth_integral='GammaNew_H=(4+8Cgrad)L_H XiH+(4L_H/M)(1+Cgrad)[V6H XiH+H Ubar U1H]',
        full_physical_balance='[beta(S_xi+kappa)+Rspent]prime+beta Drem<=beta[I+D_H(r;N(r)-Pi[N(u)-N(U)])]',
        whole_fluid_identity='ut=nu Delta u-K.grad u+N(r)-r.grad K-grad pC-grad p(K); all parent motion and pressure remain',
        whole_fluid_prices='Lstar=320/3+L_H, kappaH=(M^4+V6H^4)/4; kstar=[24sqrt(3)+(8+20Cgrad)Lstar]W1(K); its integral is at most the same bracket times ORIGINAL XiH',
        whole_fluid_balance='Sigma=beta[J_u+V_xi(u)+kappaH]; Sigma prime+beta Dfull(u)<=beta[DJ_u[N(r)]+D_H(u;N(r))]. The new joint intrinsic history remains OPEN; it is not the older remainder I.',
        whole_fluid_original_stock='Sigma0<=(5/2+6sqrt(3)XiH)||u0||4^4+kappaH; all full diffusion remains, no new additive bank is spent',
        retained_banks='beta=exp(-integral(kC+gamma)); Rspent=LambdaJ+LambdaB-integral beta(ellJ+ellB)>=0; its original lower discount cap includes GammaNew_H',
        literal_open_contract='ONE original finite RH and theta<1 must pay this entire joint remaining history on ALL same-datum prefixes T<=H. Intrinsic and full channel observer recharge remain OPEN.',
        forcing='Forcing changes the original energy/channel/strain budgets and adds its entire projected source. Unforced XiH is not assigned to forced flows.',
        original_geometry='Physical intrinsic degree13 law is unchanged; the enlarged drift-controlled value is not asserted to inherit the pure-heat zero neighborhood.',
        scope='Analytic passive stochastic/Bellman comparison identifies actual parent segments and pays direct pressure/deformation/born directions. No complete coupled-family, general-history, moving-scale or whole-space closure.')


def main(args):
    inputs()
    kernels = kernel_checks()
    print('Complete pressure/transport kernels checked', flush=True)
    material = material_checks()
    print('Complete thermal/cooling commutators checked', flush=True)
    physical = physical_checks()
    prices = analytic_price_checks()
    result = dict(kernels=kernels, full_material_cooling=material,
        complete_actual_sources=physical, analytic_physical_prices=prices,
        inherited_original_birth=heat.original_checks(),
        input_receipt_sha256=INPUT_PIN, source_sha256=c.digest(Path(__file__)),
        complete_independent_family_paid=False, complete_joint_channel_recharge_paid=False,
        arbitrary_history_paid=False,
        trust='Complete exact kernels/operators and original NS births. Stochastic passive diffusion, uniform controlled quartic caps, actual Bellman inclusion, BV comparison, original growth prices and continuation transfer are analytic, not new Lean PDE certificates.')
    result['dependencies_sha256'] = dict(sorted((p.name, c.digest(p)) for mod in tuple(sys.modules.values())
        if (name := getattr(mod, '__file__', None)) and (p := Path(name).resolve()).parent == ROOT
        and p != Path(__file__).resolve()))
    target = Path(__file__).with_name('drift_budget_reserve_results.json')
    encoded = json.dumps(result, indent=2)+'\n'
    if args.write_results:
        target.write_text(encoded)
    else:
        require(target.read_text() == encoded,
                'DBR7: fresh full replay matches the entire accepted result archive')
    print(json.dumps(dict(status='Complete parent-strain Bellman checks passed',
        source_sha256=result['source_sha256'], kernel_cases=kernels['complex_mode_cases'],
        actual_source_modes=physical['actual_source_modes'], full_family_paid=False), indent=2), flush=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write-results', action='store_true')
    main(parser.parse_args())
