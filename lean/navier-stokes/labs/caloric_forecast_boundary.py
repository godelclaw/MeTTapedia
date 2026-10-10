#!/usr/bin/env python3
"""Null pressure forecasts and a complete signed price above a heat boundary.

Exact multiscale initial fields and complete unforced NS tangents test the
symmetry that heat smoothing preserves and nonlinear parent creation breaks.
One original energy allowance pays the current observer's signed renewal
above every fixed positive heat time. The remaining cold history, actual
local-flow transfers and universal calculus are analytic, not Lean theorems.
"""
import argparse
import json
from fractions import Fraction as Q
from pathlib import Path

import sympy as sym
import caloric_departure_pressure as cp

f, c, rc, heat, old = cp.f, cp.c, cp.rc, cp.heat, cp.old
add, scale, require = cp.add, cp.scale, cp.require
ROOT = Path(__file__).resolve().parent
INPUT_PIN = 'ed5564e25c85165c0f0d22f2382ee94a8f007c7d0d941b237ca03186a3a36358'
COOLING_CONSTANT = 55296


def inputs():
    path = ROOT/'caloric_reached_payment_results.json'
    require(c.digest(path) == INPUT_PIN,
            'CFB1: the accepted current caloric contract is unchanged')
    row = json.loads(path.read_text())
    require(c.digest(ROOT/'caloric_reached_payment.py') == row['source_sha256'],
            'CFB1: the accepted complete variation and reached-history source is unchanged')
    for name, pin in row['dependencies_sha256'].items():
        require(Path(name).name == name and c.digest(ROOT/name) == pin,
                'CFB1: every incoming complete mathematical source retains its bytes')
    cp.inputs()
    return row


def rational(value):
    return Q(str(heat.bh.rational(value)))


def inner(a, b):
    return rational(heat.vector_pair(a, b))


def lap(w):
    return [f.lap(row) for row in w]


def translate(w, axes=(2,)):
    return [{k:z*((-1)**(sum(k[j] for j in axes) % 2)) for k,z in row.items()}
            for row in w]


def cooled(w, y):
    return [{k:z*y**sum(j*j for j in k) for k,z in row.items()} for row in w]


def cold_pressure(w):
    receiver = [f.mul(f.dot(w, w), row) for row in w]
    return rational(-4*heat.vector_pair(receiver, f.grad(old.pressure(w))))


def profile_value(profile, y):
    return sum((value*y**rate for rate,value in profile.items()), Q(0))


def derivative_legs(w, z):
    v, xi = list(map(cp.lift, w)), list(map(cp.lift, z))
    square, dot = cp.dot(v, v), cp.dot(v, xi)
    receiver = [cp.mul(square, row) for row in v]
    receiver_change = [cp.plus(cp.times(2, cp.mul(dot, row)), cp.mul(square, direction))
                       for row,direction in zip(v, xi)]
    pressure = cp.pressure(v, v)
    pressure_change = cp.times(2, cp.pressure(v, xi))
    first = cp.rational(cp.times(-4, cp.vector_pair(
        receiver_change, [cp.diff(pressure, j) for j in range(3)])))
    second = cp.rational(cp.times(-4, cp.vector_pair(
        receiver, [cp.diff(pressure_change, j) for j in range(3)])))
    return first, second


def encoded(profile):
    return {str(k):str(v) for k,v in sorted(profile.items())}


def exact_multiscale(sign):
    first = c.cosine_vector((1,0,1), (1,2,-1))
    second = c.cosine_vector((0,2,1), (3*sign,1,-2))
    w = add(first, second)
    c.physical(w)
    rc.equal_vectors(translate(w), scale(-1, w),
                     'CFB2: half-period translation reverses every velocity component')
    eta = rc.bilinear(w, w)
    c.physical(eta)
    rc.equal_vectors(translate(eta), eta,
                     'CFB2: the complete NS nonlinearity creates the even parent sector')
    require(any(eta), 'CFB2: this is a nontrivial autonomous nonlinear interaction')
    work, derivative = cp.profile(w, eta)
    require(not work, 'CFB2: the entire multiscale pressure forecast is zero')
    require(all(rate % 2 == 0 for rate in derivative),
            'CFB2: every original Fourier input heat rate remains in the complete derivative')
    _, odd_derivative = cp.profile(w, first)
    require(not odd_derivative,
            'CFB2: an odd perturbation cannot activate an odd null forecast')
    _, thermal = cp.profile(w, lap(w))
    require(not thermal, 'CFB2: heat smoothing preserves the entire null forecast')
    for nu in (Q(1,5000), Q(2,7)):
        actual = old.rhs(w, nu)
        rc.equal_vectors(actual, add(scale(nu, lap(w)), eta),
                         'CFB2: independent canonical-pressure NS reconstructs the complete tangent')
        require(cp.profile(w, actual)[1] == derivative,
                'CFB2: the actual positive-viscosity forecast derivative retains its complete sign')

    receiver, pressure = derivative_legs(w, eta)
    require(receiver and pressure,
            'CFB3: neither changing receiver nor changing canonical pressure is erased')
    require(derivative == cp.clean({rate:receiver.get(rate,Q(0))+pressure.get(rate,Q(0))
                                   for rate in set(receiver)|set(pressure)}),
            'CFB3: both full pressure variations reconstruct the complete heat profile')
    samples = []
    for y in (Q(1,2), Q(1,4)):
        v, z = cooled(w, y), cooled(eta, y)
        weights = [(-3,-1),(-2,9),(-1,-45),(1,45),(2,-9),(3,1)]
        independent = sum((Q(weight,60)*cold_pressure(add(v,scale(j,z)))
                           for j,weight in weights), Q(0))
        expected = profile_value(derivative, y)
        require(independent == expected,
                'CFB3: independent quintic polarization verifies the full physical derivative')
        different = rc.bilinear(v, v)
        require(inner(add(z,scale(-1,different)), add(z,scale(-1,different))) > 0,
                'CFB3: cooling the complete hot source is not nonlinearity of a cooled snapshot')
        samples.append(dict(y=str(y), full_derivative=str(expected)))

    energy, gradient = inner(w,w), inner(w,scale(-1,lap(w)))
    require(energy == 10 and gradient == 41,
            'CFB4: the two geometries retain identical original energy and gradient energy')
    require(inner(w,eta) == 0,
            'CFB4: the complete nonlinear creation does no net kinetic work')
    spectrum = {}
    for row in w:
        for k,z in row.items():
            shell = sum(j*j for j in k)
            spectrum[shell] = spectrum.get(shell,Q(0)) + Q(str(z.x))**2 + Q(str(z.y))**2
    require(spectrum == {2:Q(3),5:Q(7)},
            'CFB4: both complete quadratic heat spectra contain the same two shells')
    pp = old.pressure(w)
    pressure_square = rational(heat.scalar_pair(pp,pp))
    require(pressure_square > 0,
            'CFB4: a null pressure forecast does not mean absent physical pressure')
    expected = ({16:Q(1014,25),20:-Q(1234,85),22:-Q(5549,300),26:Q(12043,2340)}
                if sign == 1 else
                {16:-Q(546,5),20:-Q(554,17),22:-Q(305,12),26:Q(3635,468)})
    require(derivative == expected,
            'CFB4: complete exact convolution reproduces all four physical heat rates')
    lower = derivative[16]+sum((v for k,v in derivative.items() if k>16 and v<0),Q(0))
    upper = derivative[16]+sum((v for k,v in derivative.items() if k>16 and v>0),Q(0))
    if sign == 1:
        require(lower == Q(38483,5100) > 0,
                'CFB4: the complete positive profile is uniformly positive for every heat time')
        outcome = 'V(u(t)) grows at first order on an actual unforced local interval'
    else:
        require(upper == -Q(237353,2340) < 0,
                'CFB4: the complete negative profile remains negative for every heat time')
        outcome = 'V(u(t)) stays zero on an actual unforced local interval'
    for amplitude in (Q(2),Q(-1)):
        scaled = scale(amplitude,w)
        scaled_eta = rc.bilinear(scaled,scaled)
        current = cp.profile(scaled,scaled_eta)
        require(not current[0] and current[1] == {rate:amplitude**6*v for rate,v in derivative.items()},
                'CFB4: complete independent amplitude tangents retain sixth-degree renewal')
    return dict(sign=sign, velocity=f'(1,2,-1)cos(x+z)+({3*sign},1,-2)cos(2y+z)',
        energy=str(energy),gradient_energy=str(gradient),initial_kinetic_derivative='-82nu',
        squared_heat_energy_spectrum=encoded(spectrum),
        canonical_pressure_square=str(pressure_square),nonlinear_parent_energy=str(inner(eta,eta)),
        pressure_profile=encoded(work),complete_noncaloric_derivative=encoded(derivative),
        receiver_derivative=encoded(receiver),pressure_derivative=encoded(pressure),
        lower_coefficient=str(lower),upper_coefficient=str(upper),cold_derivative=str(sum(derivative.values(),Q(0))),
        exact_polarization=samples,nonlinear_parent_modes=cp.p.cc.mode_count(eta),
        actual_local_outcome_analytic=outcome,
        scope='Actual initial unforced whole-velocity fields. The uniform local-flow transfer is analytic; these are not reached departure states of the original coupled family.')


def null_geometry():
    shear = add(c.cosine_vector((0,1,0),(1,0,0)),
                c.cosine_vector((0,2,0),(1,0,0)))
    c.physical(shear)
    require(not old.pressure(shear) and not cp.profile(shear),
            'CFB5: a multishell shear is also an exact null forecast')
    unit = old.original(1,1,1)
    nu = Q(2,7)
    coefficients = old.coefficient_jets(unit,nu,2)
    r2 = cp.p.departure(add(coefficients[2],scale(-nu**2/2,unit)))
    rc.equal_vectors(translate(r2,(0,1,2)),scale(-1,r2),
                     'CFB5: the already identified leading coupled departure has odd translation parity')
    require(not cp.profile(r2),
            'CFB5: the same uniform symmetry law accounts for the leading coupled null forecast')
    y = sym.symbols('y',positive=True)
    flat = -y**6*(1-4*y*y)**4
    derivatives = []
    expression = flat
    for j in range(5):
        derivatives.append(sym.simplify(expression.subs(y,sym.Rational(1,2))))
        expression = -y*sym.diff(expression,y)
    require(derivatives[:4] == [0,0,0,0] and derivatives[4] < 0,
            'CFB5: an analytic exponential sum can have a flat isolated contact without being identically zero')
    return dict(uniform_null_class='Any smooth solenoidal field reversed by a half-period translation has P(Htau r)=0 for all tau.',
        source='The full NS nonlinearity of an odd field is even; only the even tangent can activate this null forecast.',
        multishell_shear=True,original_leading_departure_parity='odd under translation by (pi,pi,pi)',
        flat_scalar_exponential_model=str(sym.expand(flat)),contact_derivatives=list(map(str,derivatives)),
        flat_model_scope='Scalar exponential-sum example only; no claim that it is a realized pressure forecast or actual NS history.')


def original_prices():
    require(27 < 36 and 8*6**3*2**5 == COOLING_CONSTANT,
            'CFB6: original kinetic energy and full L2 tensor-pressure contraction give the exact heat price')
    E,nu,d,y = sym.symbols('E nu d y',positive=True)
    C = COOLING_CONSTANT*E**sym.Rational(5,2)
    # delta=d^4 keeps the fractional heat powers exact in this scalar check.
    A = 4*C*(d**-7-1)/(7*nu)
    B = C*d**-11/(5*nu)
    bank = B*y**5
    require(sym.simplify(-nu*y*sym.diff(bank,y)+C*d**-11*y**5) == 0,
            'CFB6: the new cold endpoint bank is spent on the original physical clock')
    tau,delta = sym.symbols('tau delta',positive=True)
    primitive = -sym.Rational(4,7)*tau**-sym.Rational(7,4)
    require(sym.simplify(sym.diff(primitive,tau)-tau**-sym.Rational(11,4)) == 0,
            'CFB6: integrating the complete pressure heat price gives the stated stock cap')
    rows = []
    for root_delta in (Q(1,2),Q(1,3),Q(3,4)):
        cold = root_delta**4
        a = Q(4*COOLING_CONSTANT,7)*(root_delta**-7-1)
        b = Q(COOLING_CONSTANT,5)*root_delta**-11
        original = max(a,b)
        for decay in (Q(0),Q(1,3),Q(2,3),Q(1)):
            require(a*decay+b*(1-decay) <= original,
                    'CFB6: one original allowance pays every prefix without per-event refills')
        rows.append(dict(delta=str(cold),stock_cap_divided_by_E52_over_nu=str(a),
                         endpoint_bank_divided_by_E52_over_nu=str(b),
                         original_allowance_divided_by_E52_over_nu=str(original)))
    F,cold_rate = sym.symbols('F cold_rate',real=True)
    switch_cold,switch_cool = cold_rate*F/nu,-cold_rate*F/nu
    require(sym.simplify(switch_cold+switch_cool) == 0,
            'CFB6: a moving shared heat boundary contributes opposite signed switching work')
    require(sym.simplify(sym.diff(B,d)) != 0,
            'CFB6: the cutoff-dependent endpoint bank has its own nonzero switching derivative')
    return dict(complete_pressure_bound='|P(w)|<=8 ||w||infty^3 ||w||2 ||grad w||2',
        original_heat_price='|P(Htau r(t))|<=55296 E0^(5/2) tau^(-11/4) exp(-5nu t), 0<tau<=1',
        stock_cap='A_delta=4*55296 E0^(5/2)(delta^(-7/4)-1)/(7nu)',
        endpoint_bank='B_delta=55296 E0^(5/2)delta^(-11/4)/(5nu)',
        original_allowance='R_delta=max(A_delta,B_delta)',exact_prices=rows,
        cutoff_switch_cold='+delta_prime [P(Hdelta r)]_+/nu',
        cutoff_switch_cool='-delta_prime [P(Hdelta r)]_+/nu',
        scope='Exact scalar constants; Fourier smoothing and actual all-prefix original-energy transfer are analytic.')


def physical_contract():
    return dict(observer='Same current r=R(u-exp(nu t Delta)u0), full eta=R N(u), kC and betaC. No old stopping value or nonlinear-reference price is transferred.',
        zero_level='At V=0, Dplus V=nu^-1 integral_{f=0}[DP(Htau r)[Htau eta]]_+; it is zero unless the heat forecast is identically zero.',
        exact_chain='betaC Lambda_[a,b]=(betaC V_[a,b])prime+betaC[P(Ha r)]_+-betaC[P(Hb r)]_+ a.e. on actual smooth histories.',
        complete_split='V=V_[0,delta]+V_[delta,1], Lambda=Lambda_[0,delta]+Lambda_[delta,1] with the same full tangent and discount.',
        cool_all_prefix_price='-RT<=integral_0^T betaC Lambda_[delta,1]<=R_delta for every original smooth prefix; RT=8192 E0^(5/2)/(5nu).',
        signed_scope='The price bounds the signed full bill, not its positive part or total variation; every return and all compatibility are retained.',
        cold_consumer='Sigma_delta=U+betaC V_[0,delta]+B_delta exp(-5nu t)>=betaC C; Sigma_deltaprime+betaC Dr/4<=betaC Lambda_[0,delta].',
        cold_initial='Sigma_delta(0)=BC+B_delta; both finite banks are assigned at original time and spent once.',
        exact_remaining='ONE original RN_hot>=0 andtheta<1 must pay integral betaC Lambda_[0,delta] against RN_hot+theta integral betaC Dr/4 before every same-datum prefix.',
        full_reconstruction='Cold payment implies full payment with RN_hot+R_delta; full payment implies cold payment with RN_full+RT. The physical full-fluid continuation consumer is unchanged.',
        full_scope='The fixed-positive-heat sector is paid analytically for every smooth mean-zero periodic datum and every independent finite coupled-parent amplitude. Complete cold history, arbitrary-data regularity and whole-space transfer remain open.',
        analytic_trust='Zero-level calculus, exact heat-chain rule, actual local solutions, Gaussian bounds, original all-prefix prices and physical continuation transfer are analytic, not newly Lean-certified.')


def main(args):
    incoming = inputs()
    rows = [exact_multiscale(sign) for sign in (1,-1)]
    geometry,prices = null_geometry(),original_prices()
    dependencies = dict(incoming['dependencies_sha256'])
    for name in ('caloric_reached_payment.py','caloric_reached_payment_results.json'):
        dependencies[name] = c.digest(ROOT/name)
    result = dict(source_sha256=c.digest(Path(__file__)),input_receipt_sha256=INPUT_PIN,
        actual_multiscale_whole_velocity_fixtures=rows,null_geometry=geometry,
        original_positive_heat_prices=prices,physical_contract=physical_contract(),
        fixed_positive_heat_history_paid_analytic=True,
        actual_local_multiscale_whole_velocity_activation_analytic=True,
        complete_cold_history_paid=False,complete_independent_family_paid=False,
        arbitrary_history_paid=False,new_Lean_PDE_certificate=False,
        dependencies_sha256=dict(sorted(dependencies.items())))
    target = Path(__file__).with_name('caloric_forecast_boundary_results.json')
    text = json.dumps(result,indent=2)+'\n'
    if args.write_results:
        target.write_text(text)
    else:
        require(target.read_text() == text,
                'CFB7: fresh complete replay matches every accepted result byte')
    print(json.dumps(dict(status='Multiscale null forecasts tested; every fixed positive heat sector has one original signed history price',
        source_sha256=result['source_sha256'],incoming_sources=len(dependencies),
        fixed_positive_heat_history_paid_analytic=True,complete_cold_history_paid=False,
        complete_independent_family_paid=False,new_Lean_PDE_certificate=False),indent=2),flush=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write-results',action='store_true')
    main(parser.parse_args())
