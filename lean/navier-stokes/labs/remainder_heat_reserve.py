#!/usr/bin/env python3
"""Selective heat payment retains actual mixed-pressure and renewal costs.

The complete Bernoulli observer has a finite heat stopping value and a
uniform L4 variation price. An actual rotated cellular history refutes
instantaneous thermal absorption, yet has one original all-time payment.
Original coupled-family jets retain their positive intrinsic first return.
Physical inequalities and local PDE transfers are analytic, supported by
exact complete operators; no new Lean or arbitrary-history closure is claimed.
"""
import argparse
from fractions import Fraction as Q
from math import factorial
import hashlib
import json
from pathlib import Path
import sys

import sympy as sym
import cross_pressure_payment as c
import heat_stopping_reserve as hs
import tracefree_thermal_reserve as tr

f, old, rc, cc, bh, se = c.f, c.old, c.rc, c.cc, c.bh, c.se
add, scaled, pair, require = c.add, c.scaled, c.pair, c.require
ROOT = Path(__file__).resolve().parent
PINS = {
    'cross_pressure_payment_results.json': '3b8a6dd132066b08c9778bba344d0075b96f6bb4354d17b5517c8decd5c1ffe0',
    'heat_stopping_reserve_results.json': '8fbf91734a53f7d8b54d81158b43291788ed67f2be993c7f3e977bec0d9a15cc',
    'tracefree_thermal_reserve_results.json': '7fcff9436ebf014d21e231dde815d0e670da66812b5089e2890fe9fc48583f71',
}
POLAR = Q(80, 3)
DERIVATIVE = 4*POLAR
ROTATION = ((1, 2, 2), (2, 1, -2), (-2, 2, -1))


def inputs():
    for name, pin in PINS.items():
        require(c.digest(ROOT/name) == pin,
                'RHR1: each accepted physical receipt retains its literal bytes')
        record = json.loads((ROOT/name).read_text())
        require(c.digest(ROOT/name.replace('_results.json', '.py')) == record['source_sha256'],
                'RHR1: each accepted complete physical source is unchanged')
        for dependency, digest in record['dependencies_sha256'].items():
            require(Path(dependency).name == dependency and c.digest(ROOT/dependency) == digest,
                    'RHR1: every mathematical dependency retains its accepted bytes')
    c.inputs()
    hs.inputs()


def scalar_pair(x, y):
    """Keep polynomial coefficients, including independent cooling variables."""
    return sum((value*y.get(tuple(-d for d in k), 0) for k, value in x.items()), 0)


def vector_pair(x, y):
    return sum((scalar_pair(a, b) for a, b in zip(x, y)), 0)


def observer_fields(w):
    # The auxiliary ambient extension uses the quadratic tensor operator.
    # Its incompressible derivative-pressure identity is used only on actual
    # solenoidal fields, never on an isolated pressure-gradient variation.
    square = f.dot(w, w)
    b = f.add(f.tensor_pressure(f.tensor(w, w)), f.scale(Q(1, 2), square))
    matrix = c.j.gradient_stress(w)
    return b, f.add(f.trace(matrix), f.scale(2, f.tensor_pressure(matrix)))


def observer_gradient(w):
    b, _ = observer_fields(w)
    square = f.dot(w, w)
    return add([f.mul(f.add(square, f.scale(6, b)), z) for z in w],
               scaled(12, f.matvec(bh.adjoint(b), w)))


def bills(w, nu=Q(1)):
    b, d = observer_fields(w)
    square = f.dot(w, w)
    F = bh.rational(scalar_pair(square, square))
    B = bh.rational(scalar_pair(b, b))
    Ds = bh.rational(vector_pair(f.grad(square), f.grad(square)))
    Z = bh.rational(scalar_pair(square, f.trace(c.j.gradient_stress(w))))
    gradb = bh.rational(vector_pair(f.grad(b), f.grad(b)))
    J = F/4+3*B
    H = -6*nu*bh.rational(scalar_pair(b, d))
    D = nu*(Ds/2+Z+6*gradb)
    I = bh.rational(vector_pair(observer_gradient(w), rc.bilinear(w, w)))
    heat_rate = bh.rational(vector_pair(observer_gradient(w), scaled(nu, [f.lap(z) for z in w])))
    if not rc.divergence(w):
        rc.equal_vectors(observer_gradient(w), bh.gradient(w),
                'RHR2: the ambient observer agrees exactly with the complete physical receiver')
    require(heat_rate+D == H and B <= 3*F/4
            and gradb <= 3*Z/2+3*Ds/8 and Q(5, 2)*F-J >= 0,
            'RHR2: complete heat identity and trace-free caps retain every direction')
    return dict(F=F, B=B, J=J, I=I, H=H, D=D,
        Drem=nu*((Ds/2+Z)/8+3*gradb), heat_rate=heat_rate,
        thermal_stock=Q(5, 2)*F-J, Ds=Ds, Z=Z, gradb=gradb)


def transported(w):
    out = [{}, {}, {}]
    for k in set().union(*w):
        q = tuple(sum(ROTATION[i][j]*k[j] for j in range(3)) for i in range(3))
        for i in range(3):
            value = sum(Q(ROTATION[i][j], 3)*w[j].get(k, 0) for j in range(3))
            if value:
                out[i][q] = value
    return out


def rotation_checks():
    M = sym.Matrix(ROTATION)
    require(M.T*M == 9*sym.eye(3) and M.det() == 27,
            'RHR2: the integer cover is conformal and its velocity rotation is orthogonal')
    horizontal, chi, constants = tr.ctr.geometry()
    w = [horizontal[0], horizontal[1],
         f.scale(Q(1, 2), f.mul(chi, tr.ctr.wave((32, 0, 0))))]
    r, nu = transported(w), Q(2, 7)
    c.physical(w)
    c.physical(r)
    require(not any(cc.axis(r)) and cc.mixed(r) == r,
            'RHR2: the complete transported datum lies in the actual mixed remainder')
    rc.equal_vectors(old.rhs(r, nu), scaled(3, transported(old.rhs(w, 3*nu))),
            'RHR2: all outputs and viscosity reconstruct the actual unforced NS tangent')
    scalar_transport = lambda row: {
        tuple(sum(ROTATION[i][j]*k[j] for j in range(3)) for i in range(3)):value
        for k, value in row.items()}
    f.equal(old.pressure(r), scalar_transport(old.pressure(w)),
            'RHR2: complete canonical pressure commutes with the conformal cover')
    for i in range(3):
        require(ROTATION[i][2] != 0,
                'RHR2: no nonzero original planar frequency can become a coordinate-axis mode')
    original, covered = bills(w), bills(r)
    for key in ('F', 'B', 'J', 'thermal_stock'):
        require(covered[key] == original[key], 'RHR2: the cover preserves the complete '+key)
    for key in ('H', 'D', 'Drem', 'heat_rate', 'Ds', 'Z', 'gradb'):
        require(covered[key] == 9*original[key],
                'RHR2: complete spatial derivatives retain the covered '+key)
    require(covered['I'] == 3*original['I'] == 0
            and covered['heat_rate'] > 0 and covered['H'] > covered['D'] > covered['Drem'],
            'RHR2: an admissible actual remainder has strictly positive viscous stock growth')
    # The unchanged scalar profile satisfies 0<=chi<=1, so its full passive
    # amplitude is bounded by its original maximum, without smallness.
    U, E, nu_sym = sym.symbols('U E nu', nonnegative=True)
    cap = 3*U**2*E+6*3*U**2*E
    ET = sym.symbols('ET', nonnegative=True)
    require(sym.expand(cap-21*U**2*E) == 0
            and sym.expand(Q(21, 2)*U**2*(E-ET)+Q(5, 2)*U**2*ET
                           -(Q(21, 2)*U**2*E-8*U**2*ET)) == 0,
            'RHR2: the complete original kinetic/diffusion payment keeps its constants')
    return dict(rotation=[list(row) for row in ROTATION], cover_degree=27,
        input_modes=cc.mode_count(r), nu=str(nu),
        unit_viscosity_bills={k:str(v) for k,v in covered.items()},
        failed_claim='Hheat<=theta Drem for every actual smooth remainder and theta<=1',
        actual_transfer='Positive viscosity and smooth local PDE evolution preserve the strict initial excess on a nonempty actual interval. This is different initial data, not a late reset of the original ABC family.',
        all_time_family='Rotate any exact cellular/passive history (A cos(y),A cos(x),theta(t,x,y)) with smooth mean-zero theta0 by the same cover. All modes remain mixed; U=K=0 and r=u for its entire unforced history.',
        original_payment='L=sqrt(2)*abs(A)+||theta0||infinity, E0=||u0||2^2; integral(I+Hheat)<=(21/2)L^2 E0-J0 on every original prefix. Every decreasing original discount retains this upper allowance, theta_payment=0.',
        scope='Analytic all-time payment for a rotated two-dimensional/three-component triangular class, at every finite amplitude and arbitrary smooth passive phase. It is not the independent three-parent family or general 3D regularity.')


def cooled(w, z):
    return [{k:value*z**sum(d*d for d in k) for k,value in row.items()} for row in w]


def real_coefficients(poly, ring):
    result = {}
    for powers, value in ring.convert(poly).terms():
        value = f.QQ_I.convert(value)
        require(not value.y, 'RHR3: the complete cooling polynomial is real')
        result[powers[0]] = Q(str(value.x))
    return result


def heat_polynomial(w):
    ring = f.QQ_I.poly_ring('z')
    z, = ring.gens
    v = cooled(w, z)
    b, d = observer_fields(v)
    return real_coefficients(-6*scalar_pair(b, d), ring)


def primitive(poly, q):
    require(all(n > 0 for n in poly),
            'RHR3: every complete thermal monomial has a positive cooling exponent')
    return sum((value*(1-q**n)/n for n,value in poly.items()), Q(0))


def heat_checks():
    seed = f.fixture()
    K = c.cosine_vector((0, 1, 0), (1, 0, 0))
    hp = scaled(2, c.longitudinal([f.adv(seed, z) for z in K]))
    require(any(hp) and rc.divergence(hp),
            'RHR3: the ambient observer price exercises a genuine pressure-gradient direction')
    cases = [('complete_mixed_seed', seed), ('ambient_pressure_gradient', hp)]
    rows = []
    for name, w in cases:
        polynomial = heat_polynomial(w)
        bw = bills(w)
        require(sum(polynomial.values()) == bw['H'],
                'RHR3: all complete cooling outputs recover the instantaneous thermal work')
        values = []
        for q in (Q(0), Q(1, 2), Q(1, 4), Q(1)):
            value = primitive(polynomial, q)
            v = cooled(w, q)
            require(-bw['J'] <= value <= bw['thermal_stock']
                    and abs(value) <= Q(5, 2)*bw['F'],
                    'RHR3: complete integrated heat polynomials meet the uniform quartic cap')
            values.append(dict(exp_negative_horizon=str(q), integrated_complete_heat=str(value),
                               cooled_stock=str(bills(v)['J'])))
        rows.append(dict(name=name, input_modes=cc.mode_count(w),
            nonzero_cooling_exponents=len(polynomial), sampled_primitive=values))
    return rows


def recharge_checks():
    r, v = f.fixture(), c.m.channel_fixture()
    U, nu = old.original(Q(3, 2), 0, Q(-2, 3)), Q(2, 7)
    K, u = add(U, v), add(U, v, r)
    parents = c.m.parents(K, r, U, v)
    N = rc.bilinear(r, r)
    source = add(N, *parents.values())
    feedback = scaled(-1, cc.axis(source))
    actual = cc.mixed(add(old.rhs(u, nu), scaled(-1, old.rhs(U, nu)),
                          scaled(-nu, [f.lap(z) for z in r])))
    rc.equal_vectors(actual, add(source, feedback),
            'RHR3: every parent and the complete channel reaction reconstruct actual nonlinear recharge')
    c.physical(actual)
    require(any(feedback) and any(parents['cross_pressure'])
            and rc.divergence(parents['cross_pressure']),
            'RHR3: actual channel memory and ambient pressure-gradient work both remain nontrivial')
    for name, direction in [('mixed_pressure', parents['cross_pressure']),
                            ('complete_actual_source', actual)]:
        value = bh.rational(vector_pair(observer_gradient(r), direction))
        def stock(z):
            b,_=observer_fields(z)
            s=f.dot(z,z)
            return bh.rational(scalar_pair(s,s)/4+3*scalar_pair(b,b))
        values={j:stock(add(r,scaled(j,direction))) for j in (-2,-1,1,2)}
        require((values[-2]-8*values[-1]+8*values[1]-values[2])/12 == value,
                'RHR3: independent full quartic polarization verifies the '+name+' observer variation')
    receipt=json.loads((ROOT/'remainder_pressure_receiver_results.json').read_text())
    retained=receipt['original_birth']['formal']['intrinsic_joint']
    require(retained == ['0','0','0',
        '706128819495773917*A**6*B**6*C**6/79844194555345059840000'],
            'RHR3: the accepted positive original intrinsic law retains its exact coefficients')
    return dict(complete_actual_source_modes=cc.mode_count(actual),
        retained_channel_modes=cc.mode_count(feedback),
        complete_parent_modes={name:cc.mode_count(z) for name,z in parents.items()},
        inherited_intrinsic_degrees=[10,11,12,13],inherited_intrinsic_coefficients=retained,
        complete_recharge='a_r=N(r)+transport+deformation+hP+born-Pi[N(r)+transport+deformation+hP+born]',
        observer_variation='Pressure-gradient legs use the ambient tensor observer; the complete source reconstructs actual solenoidal NS.')


def original_checks():
    ring = f.QQ_I.poly_ring('A', 'B', 'C', 'nu')
    A, B, C, nu = ring.gens
    initial = add(scaled(A, old.original(1, 0, 0)), scaled(B, old.original(0, 1, 0)),
                  scaled(C, old.original(0, 0, 1)))
    reference = add(scaled(A, old.original(1, 0, 0)), scaled(C, old.original(0, 0, 1)))
    u, U = old.coefficient_jets(initial, nu, 2), old.coefficient_jets(reference, nu, 2)
    r = [cc.mixed(add(v, scaled(-1, V))) for v,V in zip(u,U)]
    require(not any(r[0]) and not any(r[1]) and cc.mode_count(r[2]) == 8,
            'RHR4: the original actual remainder retains its complete first birth')
    base = cc.mixed(add(old.coefficient_jets(old.original(1, 1, 1), Q(1, 7), 2)[2],
                       scaled(-1, old.coefficient_jets(old.original(1, 0, 1), Q(1, 7), 2)[2])))
    rc.equal_vectors(r[2], scaled(A*B*C, base),
            'RHR4: every independent finite amplitude has the same complete leading geometry')
    require(all(sum(d*d for d in k) == 3 for k in set().union(*base)),
            'RHR4: the complete first shape is a single heat eigenfield')
    b = bills(base)
    polynomial = heat_polynomial(base)
    require(polynomial == {12:Q(-5, 1024)} and b['J'] == Q(29, 24576),
            'RHR4: all eight generated modes retain the exact favorable thermal gap')
    # Finite-cooling Lipschitz controls horizons<=1; the uniform integrated
    # quartic price controls the entire remaining cooling tail.
    eps = Q(1, 2**40)
    Ubase = hs.norm_prices(base)['U']
    Gbase = hs.norm_prices(base)['G']
    delta_b = 3*Ubase*eps+Q(3, 2)*eps**2
    delta_d = 6*Gbase*eps+3*eps**2
    bcap, dcap = Q(3, 2)*Ubase**2, 3*Gbase**2
    local_price = 6*(delta_b*dcap+(bcap+delta_b)*delta_d)
    finite_gap = Q(5, 1024*3**12)  # exp(1)<3
    tail_price = DERIVATIVE*(Ubase+eps)**3*eps
    tail_gap = Q(5, 24576)  # 1-exp(-12)>1/2
    require(local_price < finite_gap and tail_price < tail_gap,
            'RHR4: both complete cooling ranges retain their strict negative signed gap')
    fixtures=[]
    for amps, viscosity in [((1,1,1),Q(1,500)), ((2,-1,3),Q(2,7)),
                            ((Q(-1,4),Q(3,5),2),Q(3,7)), ((0,2,3),Q(1,5)),
                            ((2,0,3),Q(2,7)), ((2,3,0),Q(3,7))]:
        iu,_=se.sp.cy.velocity_time_jets(old.original(*amps),viscosity,2)
        iU,_=se.sp.cy.velocity_time_jets(old.original(amps[0],0,amps[2]),viscosity,2)
        born=cc.mixed(scaled(Q(1,2),add(iu[2],scaled(-1,iU[2]))))
        rc.equal_vectors(born,scaled(Q(amps[0])*Q(amps[1])*Q(amps[2]),base),
                'RHR4: an independent NS derivative recurrence reconstructs every birth')
        fixtures.append(dict(amplitudes=list(map(str,amps)),nu=str(viscosity),modes=cc.mode_count(born)))
    return dict(leading_unit_bills={k:str(v) for k,v in b.items()},
        leading_cooling='h(E_s r2)=-5 exp(-12s)/1024; r2 has eight complete modes',
        neighborhood_A1=str(eps), finite_cooling_error=str(local_price), finite_cooling_gap=str(finite_gap),
        integrated_tail_error=str(tail_price), integrated_tail_gap=str(tail_gap),
        actual_scope='For each fixed nondegenerate finite ABC and nu>0, r(t)/(ABC t^2) converges to r2 in A1. Thus the entire heat stopping value and its recharge vanish on one original short interval. No uniform lifetime or later geometry is assumed.',
        degenerate_parameters='Any zero amplitude leaves the original remainder identically zero.',
        positive_intrinsic_retained='706128819495773917 A^6 B^6 C^6 t^13/79844194555345059840000+O(t^14), inherited unchanged from the accepted complete remainder receiver.',
        independent_initial_recurrences=fixtures)


def exact_prices():
    require(Q(5, 2)*Q(4**4, factorial(4)) == POLAR
            and DERIVATIVE == Q(320, 3)
            and 8*DERIVATIVE == Q(2560, 3),
            'RHR5: complete real quartic polarization retains all uniform derivative constants')
    return dict(heat_stock='G_a(r)=integral_0^a h(E_s r)ds; V(r)=sup_(a>=0) G_a(r); S=J+V',
        universal_cap='-J<=G_a<=5F/2-J; |G_a|<=5F/2; 0<=V<=5F/2-J; F/4<=S<=5F/2',
        ambient_extension='The complete trace-free tensor and heat caps hold for every vector field. Observer variations along pressure gradients are defined in ambient L4; they are not additional physical fluid controls.',
        uniform_variation='|DG_a(r)[z]|<=320 ||r||4^3 ||z||4/3, uniformly in the entire cooling horizon; the same L4 price bounds the ambient A1 Clarke variation of V with the conserved mean fixed.',
        full_physical_recharge='Dini V(r)<=-Hheat(r)+V^circ(r;a_r), a_r=rt-nu Delta r=(I-Pi)[N(u)-N(U)]. All actual generated parents, both phases and the complete source remain.',
        mixed_pressure_price='V^circ(r;hP)<=gammaV J<=gammaV S; gammaV=(2560/3) Cgrad W1(K); integral gammaV<=(2560/3) Cgrad XiH.',
        carried_discount='kV=kC+gammaV; betaV=exp(-integral kV); RV=LambdaJ+LambdaB-integral betaV(ellJ+ellB)>=0 on every same-original smooth prefix.',
        original_discount_cap='betaV>=exp[-Bcap-(12sqrt(3)+2560/3)Cgrad XiH]>0, fixed from the full original data, viscosity and horizon.',
        refined_physical_balance='[betaV(S+kappa)+RV]prime+betaV Drem<=betaV[I+V^circ(r;a_r-hP)]; a_r-hP retains material, born and channel observer recharge. Their previous J payments are not silently payments of the new observer.',
        literal_open_contract='ONE finite original RH and theta<1 must pay integral betaV[I+V^circ(r;a_r-hP)]<=RH+theta integral betaV Drem before every same-datum prefixT<=H. This complete new observer recharge is OPEN.',
        conditional_consumer='That OPEN payment bounds S+kappa by the reciprocal original discount cap times S0+kappa+LambdaJ+LambdaB+max(RH,0); S>=F/4 supplies the existing periodic continuation criterion.',
        forcing='An applied force changes both actual energy/channel banks and a_r by (I-Pi)f. Its complete observer variation remains; no unforced original price is assigned to forced histories.',
        scope='Analytic complete thermal transformation and original-integrable mixed-pressure absorption. Complete independent-amplitude family, general geometry, moving scales and whole-space transfer remain open.')


def main(args):
    inputs()
    rotation=rotation_checks()
    print('Complete conformal NS transport and thermal excess checked',flush=True)
    heat=heat_checks()
    print('Complete integrated cooling polynomials checked',flush=True)
    recharge=recharge_checks()
    print('Full physical nonlinear recharge and ambient variations checked',flush=True)
    result=dict(transported_actual_thermal_history=rotation,
        complete_cooling_polynomials=heat,complete_actual_recharge=recharge,original_family=original_checks(),
        physical_prices=exact_prices(), input_receipts_sha256=PINS,
        complete_original_family_paid=False, arbitrary_history_paid=False,
        trust='Exact full Fourier operators, conformal NS transport, rational complete cooling polynomials and independent NS birth recurrences. Heat stopping, uniform Banach-space polarization, actual history payment and local/continuation transfer are analytic, not new Lean PDE theorems.',
        source_sha256=c.digest(Path(__file__)))
    result['dependencies_sha256']=dict(sorted((p.name,c.digest(p)) for mod in tuple(sys.modules.values())
        if (name:=getattr(mod,'__file__',None)) and (p:=Path(name).resolve()).parent==ROOT
        and p!=Path(__file__).resolve()))
    target=Path(__file__).with_name('remainder_heat_reserve_results.json')
    encoded=json.dumps(result,indent=2)+'\n'
    if args.write_results:
        target.write_text(encoded)
    else:
        require(target.read_text()==encoded,
                'RHR6: fresh full mathematical replay matches the complete accepted receipt')
    print(json.dumps(dict(status='Complete remainder heat reserve checks passed',
        source_sha256=result['source_sha256'],thermal_fixture_modes=result['transported_actual_thermal_history']['input_modes'],
        cooling_fixtures=len(result['complete_cooling_polynomials']),
        independent_birth_fixtures=len(result['original_family']['independent_initial_recurrences']),
        original_family_closed=False),indent=2),flush=True)


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write-results',action='store_true')
    main(parser.parse_args())
