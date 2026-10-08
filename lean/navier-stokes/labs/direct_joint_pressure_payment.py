#!/usr/bin/env python3
"""Continuous joint-velocity stock and integrated actual-error payment.

The exact target is the shared reconstructed velocity curve from an
existing full NS residual enclosure. All actual-flow comparisons are
analytic; the arithmetic receipt is not a Lean proof.
"""
import argparse
from fractions import Fraction as Q
import hashlib
import json
from pathlib import Path
import time

import numpy as np
import pressure_prefix_certificate as pc
from pressure_gradient_certificate import shared_velocity
from pressure_operator_enclosure import Ball, OperatorEnclosure, linear, product
from pressure_polynomial_enclosure import (polynomial_upper, signed_inner,
    rational_upper, sqrt_upper)


def root(x):
    return Q(sqrt_upper(x))


def plus(a, b):
    return a[0]+b[0], a[1]+b[1]


def scale(a, c):
    return (c*a[0], c*a[1]) if c >= 0 else (c*a[1], c*a[0])


def compact(a):
    return Q(-rational_upper(-a[0])), Q(rational_upper(a[1]))


def square_polynomial(fields, enc, spectral=False):
    """Squared-norm polynomial, retaining signed mixed coefficient pairings."""
    n = len(fields)
    coefficients = [(Q(0), Q(0)) for _ in range(2*n-1)]
    if spectral:
        weight = enc.k2out[..., None]
        norm_radius = root(Q(12*enc.band**2))
        sizes = [Q(pc.weighted_norm(a.center, enc.k2out, 1)) for a in fields]
        radii = [norm_radius*Q(a.radius) for a in fields]
        denominator = 1
    else:
        weight, denominator = 1, enc.fft.volume
        sizes = [Q(a.size) for a in fields]
        radii = [Q(a.radius) for a in fields]
    for i, a in enumerate(fields):
        for j in range(i, n):
            lo, hi = signed_inner(a.center, fields[j].center, weight)
            lo, hi = lo/denominator, hi/denominator
            error = sizes[i]*radii[j]+sizes[j]*radii[i]+radii[i]*radii[j]
            if i == j:
                lo = max(Q(0), lo-error)
                hi += error
            else:
                lo -= error
                hi += error
            coefficients[i+j] = plus(coefficients[i+j], scale((lo, hi), Q(1 if i == j else 2)))
    return [compact(a) for a in coefficients]


def scalar_square(fields):
    result = []
    for k in range(2*len(fields)-1):
        pairs, weights = [], []
        for i in range(len(fields)):
            j = k-i
            if i <= j < len(fields):
                pairs.append(product(fields[i], fields[j], 'transport'))
                weights.append(Q(1 if i == j else 2))
        result.append(linear(pairs, weights))
    return result


def vector_square(fields):
    result = []
    for k in range(2*len(fields)-1):
        pairs, weights = [], []
        for i in range(len(fields)):
            j = k-i
            if i <= j < len(fields):
                # The fixed 'fourth' tensor map is 4 times the dot product.
                pairs.append(product(fields[i], fields[j], 'fourth'))
                weights.append(Q(1 if i == j else 2, 4))
        result.append(linear(pairs, weights))
    return result


def integrate(coefficients, h):
    result = (Q(0), Q(0))
    for i, a in enumerate(coefficients):
        if i % 2 == 0:
            result = plus(result, scale(a, h/Q(i+1)))
    return compact(result)


def evaluate(coefficients, point):
    result = (Q(0), Q(0))
    for i, a in enumerate(coefficients):
        result = plus(result, scale(a, point**i))
    return compact(result)


def reference_slab(raw, h, nu, beta, enc):
    velocity, endpoints = shared_velocity(raw)
    sizes = [enc.sizes(v, enc.band) for v in velocity]
    V0 = sum(Q(v['W0']) for v in sizes)
    V1 = sum(Q(v['W1']) for v in sizes)
    physical = [enc.physical(v) for v in velocity]
    full_squared = vector_square(physical)
    F = square_polynomial(full_squared, enc)
    spectral = [enc.spectral(v, quadratic=True) for v in full_squared]
    D = square_polynomial(spectral, enc, spectral=True)
    del spectral, full_squared
    mixed = [(Q(0), Q(0)) for _ in range(21)]
    receiver_caps = []
    for sign in (1, -1):
        fields = [linear([Ball(v.center[..., 0:1], v.radius, True),
                          Ball(v.center[..., 2:3], v.radius, True)], [Q(1), Q(sign)])
                  for v in physical]
        squared = scalar_square(fields)
        coefficients = square_polynomial(squared, enc)
        receiver_caps.append(polynomial_upper(coefficients))
        mixed = [plus(old, scale(new, Q(1, 2))) for old, new in zip(mixed, coefficients)]
        del fields, squared
    R = [plus(a, scale(b, beta)) for a, b in zip(F, mixed)]
    rate = [scale(R[i+1], Q(2*(i+1))/h) if i < 20 else (Q(0), Q(0)) for i in range(21)]
    payment = [compact(plus(a, scale(b, nu))) for a, b in zip(rate, D)]
    upper = polynomial_upper(payment, cells=8)
    require = pc.require
    require(4*enc.band < enc.fft.n, 'Whole quartic and diffusion zero modes have no aliasing')
    require(upper < 0, 'Continuous reference Rprime+nu D is strictly negative on the entire slab')
    require(polynomial_upper(F) < 4**4 and max(receiver_caps) < 4**4,
            'Full velocity and both shared receivers have original fixed L4 cap 4')
    require(integrate(D, h)[0] >= 0, 'Complete radial diffusion integral is nonnegative')
    return dict(reference_payment_upper=rational_upper(upper),
                F_lower=[str(evaluate(F, Q(-1))[0]), str(evaluate(F, Q(1))[0])],
                F_end=list(map(str, evaluate(F, Q(1)))),
                mixed_end=list(map(str, evaluate(mixed, Q(1)))),
                R_end=list(map(str, evaluate(R, Q(1)))),
                full_quartic_upper=rational_upper(polynomial_upper(F)),
                receiver_quartic_upper=rational_upper(max(receiver_caps)),
                diffusion_integral=list(map(str, integrate(D, h))),
                V0_upper=rational_upper(V0), V1_upper=rational_upper(V1)), V0, V1


def fourth_error(cap, error):
    return 4*cap**3*error+6*cap**2*error**2+4*cap*error**3+error**4


def scalar_checks():
    import sympy as s
    R, F, Rp, P, Pm, D, G, Dm, beta, nu, theta, weight = s.symbols(
        'R F Rp P Pm D G Dm beta nu theta weight')
    stock_rate = 4*(P+beta*Pm)-nu*(3*D+4*G+3*beta*Dm)
    sdiff = stock_rate+nu*D-(4*(P+beta*Pm)-nu*(2*D+4*G+3*beta*Dm))
    pc.require(s.expand(sdiff) == 0, 'DJP1: exact full joint-pressure sufficient inequality')
    Fp = 4*P-3*nu*D-4*nu*G
    cost = weight*(s.Rational(8, 5)*P-s.Rational(4, 5)*nu*D-s.Rational(8, 5)*nu*G)
    Jp = s.Rational(2, 5)*(theta*Rp-weight*Fp+Rp)
    pc.require(s.expand(Jp+cost-s.Rational(2, 5)*((1+theta)*Rp+nu*weight*D)) == 0,
               'DJP1: complete actual NS signed cost, including direction diffusion')
    z, c, d = s.symbols('z c d', nonnegative=True)
    pc.require(s.expand((c+d)**4-c**4-(4*c**3*d+6*c*c*d*d+4*c*d**3+d**4)) == 0,
               'DJP2: exact endpoint fourth-moment error polynomial')
    pc.arithmetic_check()
    # Independent scalar test: the exact whole-interval payment rate is -2,
    # including endpoints and negative intermediate coefficient cancellations.
    coeff = [(Q(8), Q(8)), (Q(-3), Q(-3)), (Q(2), Q(2))]
    pc.require(integrate(coeff, Q(3)) == (Q(26), Q(26)),
               'DJP2: centered clock integral and normalized moments')
    pc.require(polynomial_upper([(Q(-2), Q(-2))]*1) == -2,
               'DJP2: strict negative continuous polynomial bound')
    return dict(status='Exact actual-cost, endpoint, clock and scalar arithmetic identities passed',
                integrated_H2_error='nu*integral||Delta e||2^2 <= Y0^2+integral(4S Y^2+2D X Y+2kappa Y^6+2epsilon1 Y)',
                scope='Analytic PDE comparison with explicit arithmetic checks; not Lean-certified')


def run(a):
    receipt = json.loads(Path(a.velocity_result).read_text())
    pc.require(receipt['n'] == 64 and Q(receipt['nu_exact']) == Q(.0002)
               and Q(receipt['h_exact']) == Q(1, 64) and Q(receipt['T_exact']) == Q(45, 64)
               and len(receipt['records']) == 45, 'Entire original archived velocity enclosure')
    enc, h, nu, beta = OperatorEnclosure(64), Q(1, 64), Q(1, 5000), Q(1)
    lower_nu = float(pc.down(.0002))
    pc.require(0 < Q(lower_nu) <= nu, 'Exact physical viscosity enclosed from below')
    change = abs(nu-Q(.0002))
    X = Y = 0.; largest_Y = Q(0)
    h2_bill = linear_bill = ref_diffusion = Q(0)
    kappa = 27*(26*Q(22, 7))**2/(32*Q(lower_nu)**3)
    digest = hashlib.sha256(); previous = None; records = []
    destination = Path(a.out); started = time.monotonic()
    initial_F, initial_R = Q(397, 8), Q(437, 4)
    with destination.with_suffix('.jsonl').open('w') as journal:
        for index, nominal in enumerate(receipt['records'][:a.slabs]):
            raw = list(np.load(Path(a.directory)/('slab-'+str(index)+'.npz'))['raw'])
            fingerprint = hashlib.sha256(b''.join(v.tobytes() for v in raw)).hexdigest()
            pc.require(fingerprint == nominal['reference_sha256'] and nominal['index'] == index
                       and Q(nominal['start_exact']) == index*h and Q(nominal['end_exact']) == (index+1)*h,
                       'Same complete reference, ordering and original physical clock')
            pc.require(previous is None or np.array_equal(previous, raw[0]), 'Full inherited reference seams agree')
            if index == 0:
                original = np.zeros_like(raw[0])
                for k, j, v in [((0,1,0), 0, Q(3,2)), ((0,0,1), 0, Q(1,2)), ((1,0,0), 2, Q(1,2))]:
                    original[k+(j,)] = float(v)
                    original[tuple(-i % 64 for i in k)+(j,)] = float(v)
                pc.require(np.array_equal(raw[0], original), 'Exact original unforced 3:1:1 datum')
            previous = raw[-1].copy()
            for v in raw: digest.update(v.tobytes())
            row = dict(nominal)
            row['epsilon0'] = pc.add(row['epsilon0'], rational_upper(change*Q(row['D'])))
            row['epsilon1'] = pc.add(row['epsilon1'], rational_upper(37*change*Q(row['D'])))
            control = pc.control_step(X, Y, row, float(h), lower_nu)
            X, Y = control['X'], control['Y']
            x, y = Q(control['Xmax']), Q(control['Ymax'])
            h2_bill += h*(4*Q(row['S'])*y*y+2*Q(row['D'])*x*y
                          +2*kappa*y**6+2*Q(row['epsilon1'])*y)
            actual_h2 = h2_bill/nu
            reference, V0, V1 = reference_slab(raw, h, nu, beta, enc)
            linear_bill += h*(2*(V0*y+V1*x))**2
            largest_Y = max(largest_Y, y)
            elapsed = (index+1)*h
            nonlinear_square = 4*(26*Q(22,7))*largest_Y**3*root(elapsed*actual_h2)
            gradient_difference = root(linear_bill)+root(nonlinear_square)
            ref_diffusion += Q(reference['diffusion_integral'][1])
            diffusion_error = 2*root(ref_diffusion)*gradient_difference+gradient_difference**2
            endpoint_error = fourth_error(Q(4), 17*largest_Y)+beta*fourth_error(Q(4), 34*largest_Y)
            correction = Q(4,5)*endpoint_error+Q(2,5)*nu*diffusion_error
            result = dict(index=index, start_exact=str(index*h), end_exact=str(elapsed),
                          reference=reference, actual_X=X, actual_Y=Y,
                          gradient_error_dissipation_bill=str(h2_bill),
                          integrated_H2_error_upper=str(actual_h2),
                          integrated_radial_gradient_error_upper=str(gradient_difference**2),
                          integrated_radial_diffusion_error_upper=str(diffusion_error),
                          uniform_endpoint_stock_error=str(endpoint_error),
                          uniform_actual_payment_defect_upper=str(correction),
                          reference_sha256=fingerprint, elapsed_seconds=time.monotonic()-started)
            records.append(result)
            journal.write(json.dumps(result)+'\n'); journal.flush()
            print(json.dumps(dict(slab=index+1,total=a.slabs,reference_rate_upper=reference['reference_payment_upper'],
                                  correction=float(correction),H2_error=float(actual_h2),
                                  elapsed=result['elapsed_seconds'])),flush=True)
    complete = len(records) == 45
    if complete:
        pc.require(digest.hexdigest() == receipt['curve_sha256'], 'Complete original archived history hash')
    bound = max(Q(r['uniform_actual_payment_defect_upper']) for r in records)
    # This advertised rational allowance is selected before actual-flow observation.
    allowance = Q(1,1000)
    pc.require(bound < allowance, 'One original correction 1/1000 pays every enclosed actual prefix')
    output = dict(status='Complete actual prefix payment with one original correction' if complete else
                        'Partial certificate probe; full 45-slab acceptance pending',
                  scalar_checks=scalar_checks(),datum=receipt['datum'],nu_exact=str(nu),beta_exact=str(beta),
                  T_exact=str(len(records)*h),initial_full_quartic=str(initial_F),initial_joint_stock=str(initial_R),
                  original_correction=str(allowance),computed_correction_upper=str(bound),records=records,
                  source_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
                  curve_sha256=digest.hexdigest(),complete_original_prefix=complete,
                  scope='One full actual unforced history at viscosity 1/5000; analytic PDE transfer and computational enclosures, not Lean. General family amplitudes and original-transient closure remain open.')
    destination.write_text(json.dumps(output,indent=2)+'\n')
    print(json.dumps({k:v for k,v in output.items() if k not in ('records','scalar_checks')}),flush=True)


if __name__ == '__main__':
    p = argparse.ArgumentParser()
    p.add_argument('--directory',required=True)
    p.add_argument('--velocity-result',default='lean/navier-stokes/labs/finer_pressure_prefix_results.json')
    p.add_argument('--out',required=True)
    p.add_argument('--slabs',type=int,default=45)
    args = p.parse_args()
    pc.require(1 <= args.slabs <= 45, 'Bounded original prefix length')
    run(args)
