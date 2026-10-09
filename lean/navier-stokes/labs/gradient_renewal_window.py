#!/usr/bin/env python3
"""Complete gradient payment on a later original unforced NS visit.

Exact identities and enclosed arithmetic support an analytic actual-flow
transfer. The original comparison, signed radial term and integrated
derivative errors remain explicit. No complete family reserve or new Lean
PDE certificate is asserted. The default command replays the field receipt;
--slab recomputes its complete fields from the matched Bernstein input.
"""
import argparse
from fractions import Fraction as Q
import gc
import hashlib
import json
from pathlib import Path
import sys
import time

import sympy as sym
import bernoulli_window_enclosure as bw
import bernoulli_history_transfer as bh
import gradient_compatible_control as gcost
from pressure_operator_enclosure import Ball, resize, linear
from pressure_polynomial_enclosure import sqrt_upper
from pressure_gradient_certificate import root_lower

require = bw.pc.require


def root(x):
    return Q(sqrt_upper(x))


def lowerroot(x):
    return Q(root_lower(max(Q(0), x)))


def exact_checks():
    f, pc, r, br = gcost.f, gcost.pc, gcost.r, gcost.br
    cases = [(f.fixture(), Q(2, 7)),
             (r.original(1, 2, 3), Q(1, 500)),
             (gcost.add(f.fixture(), r.original(0, 2, 0)), Q(3, 7))]
    records = []
    for w, nu in cases:
        s, b, N, q, F, J = pc.rate_state(w)
        heat = [f.scale(nu, f.lap(row)) for row in w]
        _, db, _ = pc.stock_variation(w, heat, b, b, 0, N)
        rho = f.add(*(f.mul(a, a) for row in f.jac(w) for a in row))
        tensor = [[f.add(*(f.mul(f.diff(w[i], j), f.diff(w[k], j))
                            for j in range(3))) for k in range(3)] for i in range(3)]
        source = f.add(rho, f.scale(2, f.tensor_pressure(tensor)))
        f.equal(db, f.add(f.scale(nu, f.lap(b)), f.scale(-nu, source)),
                'GRW1: complete heat retains its nonlocal tensor source')
        _, _, D, Gdir = r.quartic(w)
        gradb = br.rational(br.inner(f.grad(b), f.grad(b)))
        diffusion = nu*((3*D+4*Gdir)/4+6*gradb)
        heat_bill = pc.stock_variation(w, heat, b, b, 0, N)[0]+diffusion
        require(heat_bill == -6*nu*pc.scalar_pair(b, source),
                'GRW1: complete heat and all positive gradients leave the signed physical source')
        sg = br.rational(pc.scalar_pair(s, rho))
        require(diffusion-nu*D == nu*(sg-D/2+6*gradb),
                'GRW2: the added diffusion retains its signed radial subtraction')
        require(pc.stock_variation(w, N, b, b, 0, N)[0]
                == pc.scalar_pair(s, f.dot(w, N))+6*pc.scalar_pair(b, q),
                'GRW1: incompressible transport cancels in the complete intrinsic bill')
        records.append(dict(nu=str(nu),complete_heat_bill=str(br.rational(heat_bill)),
                            added_gradient_bill=str(br.rational(diffusion-nu*D))))
    w, nu = cases[-1]
    _, _, _, _, _, _, L, Qrate, G, H = gcost.moments(w)
    eta, zeta, factor = Q(1), Q(1), Q(2, 3)
    alpha = gcost.control(L, Qrate, G, H, eta, zeta, factor)[0]
    for amplitude in (Q(2), Q(1, 3)):
        scaled = gcost.scale(amplitude, w)
        _, _, _, _, _, _, sl, sq, sg, sh = gcost.moments(scaled)
        require((sl, sq, sg, sh) == (amplitude**5*L, amplitude**6*Qrate,
                    amplitude**5*G, amplitude**6*H),
                'GRW5: all joint observations retain their exact amplitude degrees')
        choice = gcost.control(sl, sq, sg, sh, amplitude**6*eta,
                               amplitude**10*zeta, factor)[0]
        require(choice == alpha/amplitude,
                'GRW5: the original controller scales with the same history')
        earned = 12*nu*alpha*G-6*nu*alpha*alpha*H
        scaled_earned = 12*(amplitude*nu)*choice*sg-6*(amplitude*nu)*choice*choice*sh
        require(scaled_earned == amplitude**5*earned,
                'GRW5: earned cost and viscosity scale together')
        gcost.rc.equal_vectors(r.rhs(scaled, amplitude*nu),
            gcost.scale(amplitude**2, r.rhs(w, nu)),
            'GRW5: actual unforced NS, rather than a truncated model, transports the history')
    x, y, z = sym.symbols('x y z', real=True)
    require(sym.expand((x+y+z)**2-2*(x+y)**2-2*z*z+(x+y-z)**2) == 0,
            'GRW4: the integrated joint-gradient error has its full square price')
    return dict(complete_physical_fixtures=records,
                scaling_fixtures=['2', '1/3'],
                scope='Exact full fields and scalar identities; interval transfer is analytic')


def endpoint(slab):
    ops = bw.Ops()
    theta, report = bw.theta_endpoint()
    coeff, digest = bw.make_reference(ops, theta, slab)
    v = Ball(resize(coeff[0].center, bw.grid), coeff[0].radius)
    w = ops.physical(v)
    square = bw.dot(w, w)
    ph = ops.pressure_tensor(ops.outer(w, w), 42)
    b = linear([ops.physical(ph), square], [Q(1), Q(1, 2)])
    bs = ops.spectral(b, 42)
    D, sg, gb = (Q(0), Q(0)), (Q(0), Q(0)), (Q(0), Q(0))
    for j in range(3):
        dw = ops.physical(ops.derivative(v, j, 21))
        ds = linear([bw.dot(w, dw)], [Q(2)])
        D = bw.interval_sum(D, bw.inner(ds, ds))
        sg = bw.interval_sum(sg, bw.inner(square, bw.dot(dw, dw)))
        db = ops.physical(ops.derivative(bs, j, 42))
        gb = bw.interval_sum(gb, bw.inner(db, db))
        del dw, ds, db
        gc.collect()
    require(4*21 < bw.grid and 2*42 < bw.grid,
            'GRW3: every complete quartic zero mode and quadratic gradient is alias-free')
    return dict(reference_sha256=digest, radial_gradient_square=list(map(str, D)),
        tensor_gradient_square=list(map(str, sg)), bernoulli_gradient_square=list(map(str, gb)),
        theta=report, scope='Complete enclosed endpoint fields; actual transfer checked separately')


def transfer(field, old):
    accepted, prior = old['field_enclosure'], old['window_transfer']
    require(field['reference_sha256'] == accepted['reference_sha256']
            == old['comparison']['reference_sha256'],
            'GRW3: full pressure and NS errors use the same original history')
    require(accepted['window_exact'] == ['2047/1024', '2'] and accepted['nu_exact'] == '1/500'
            and old['comparison']['amplitudes_exact'] == ['1', '1', '1'],
            'GRW3: original datum, viscosity and physical clock are retained')
    c = {k: Q(v) for k, v in accepted['constants'].items()}
    coeff = [{k: Q(v) for k, v in row.items()} for row in accepted['time_coefficients']]
    duration, nu = Q(1, 1024), Q(1, 500)
    changes = lambda name: sum(row[name]*duration**k for k, row in enumerate(coeff) if k)
    X, Y, z = changes('L2'), changes('H1'), changes('W0')
    delta = c['U0']*Y+c['L0']*X+z*Y
    lowerD = lowerroot(Q(field['radial_gradient_square'][0]))
    upperD = root(Q(field['radial_gradient_square'][1]))
    upperS = root(Q(field['tensor_gradient_square'][1]))
    upperB = root(Q(field['bernoulli_gradient_square'][1]))
    Sref, Dref_lower = upperS+delta, max(Q(0), lowerD-2*delta)
    Dref_upper, Bref = upperD+2*delta, upperB+3*delta
    extra_ref = nu*duration*(Sref*Sref-Dref_lower*Dref_lower/2+6*Bref*Bref)
    xe, ye, ae = map(Q, [prior['original_X_cap'], prior['original_Y_cap'],
                         prior['original_integrated_H2_cap']])
    U, G = c['U0']+z, c['L0']+changes('W1')
    CA = 26*Q(22, 7)
    ez2 = CA*ye*root(duration*ae)
    fixed = U*ye+G*xe
    delta_integral = 2*duration*fixed*fixed+2*ye*ye*ez2
    d = root(delta_integral)
    err_S = 2*Sref*root(duration)*d+d*d
    err_D = (2*Dref_upper*root(duration)*(2*d)+(2*d)**2)/2
    err_B = 6*(2*Bref*root(duration)*(3*d)+(3*d)**2)
    extra_error = nu*(err_S+err_D+err_B)
    original = Q(prior['actual_integrated_paid_upper'])
    result = original+extra_ref+extra_error
    reference_rate = Q(prior['reference_paid_upper'])+extra_ref/duration
    prefix_error = Q(prior['intrinsic_transfer_error'])+Q(prior['heat_transfer_error'])+extra_error
    allowance = Q(1, 500000)
    require(reference_rate < 0 and prefix_error < allowance,
            'GRW4: one original finite allowance pays every compatible visit prefix')
    require(result < Q(-1, 2000000)
            and Q(prior['actual_integrated_intrinsic_lower']) > Q(9, 10**8),
            'GRW4: actual positive intrinsic renewal is paid even with the complete gradient bill')
    return dict(old_actual_paid_upper=str(original), extra_reference_upper=str(extra_ref),
        extra_actual_error_upper=str(extra_error), complete_actual_bill_upper=str(result),
        reference_joint_gradient_change=str(delta), integrated_joint_gradient_error_upper=str(delta_integral),
        reference_radial_gradient_lower=str(Dref_lower), reference_tensor_gradient_upper=str(Sref),
        reference_bernoulli_gradient_upper=str(Bref), window_exact=accepted['window_exact'],
        nu_exact=accepted['nu_exact'], reference_sha256=field['reference_sha256'],
        original_error_L2=str(xe), original_error_H1=str(ye), original_integrated_H2_error=str(ae),
        complete_reference_rate_upper=str(reference_rate), every_prefix_error_upper=str(prefix_error),
        original_every_prefix_allowance=str(allowance), strict_complete_window_upper='-1/2000000',
        actual_intrinsic_return_lower=str(prior['actual_integrated_intrinsic_lower']),
        scale_transport='lambda>0: signed amplitudes of magnitude lambda, nu=lambda/500, window/lambda, allowance=lambda^4/500000; independent ratios remain open',
        scope='Analytic actual later-visit payment; nonnegative E strengthens it; no payment through the intervening history or complete family transient')


def main(args):
    started = time.monotonic()
    rootdir = Path(__file__).resolve().parent
    prior_path = rootdir/'bernoulli_history_transfer_results.json'
    old = json.loads(prior_path.read_text())
    pins = dict(old['dependencies_sha256'])
    pins['bernoulli_history_transfer.py'] = old['source_sha256']
    pins.update(old['field_enclosure']['dependencies_sha256'])
    pins['bernoulli_window_enclosure.py'] = old['field_enclosure']['source_sha256']
    for name, expected in pins.items():
        require(Path(name).name == name and (rootdir/name).is_file()
                and hashlib.sha256((rootdir/name).read_bytes()).hexdigest() == expected,
                'GRW3: inherited complete field and actual-transfer sources match')
    require(bh.window_transfer(old['field_enclosure'], old['comparison']) == old['window_transfer'],
            'GRW3: the full inherited physical error bill replays exactly')
    checks = exact_checks()
    if args.slab:
        field = endpoint(args.slab)
    else:
        require(args.out.is_file(), 'GRW3: a recorded field receipt or explicit matched input is supplied')
        archive = json.loads(args.out.read_text())
        require(archive['source_sha256'] == hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
                and archive['inherited_receipt_sha256'] == hashlib.sha256(prior_path.read_bytes()).hexdigest(),
                'GRW3: the replayed receipt matches its complete arithmetic sources')
        field = archive['endpoint']
    row = transfer(field, old)
    report = dict(exact_checks=checks, endpoint=field, actual_payment=row,
        source_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        inherited_receipt_sha256=hashlib.sha256(prior_path.read_bytes()).hexdigest(),
        scope='Complete enclosed arithmetic and analytic actual NS transfer, not newly Lean-certified or an all-amplitude family reserve')
    report['dependencies_sha256'] = dict(sorted((p.name, hashlib.sha256(p.read_bytes()).hexdigest())
        for mod in tuple(sys.modules.values()) if (name := getattr(mod, '__file__', None))
        and (p := Path(name).resolve()).parent == rootdir and p != Path(__file__).resolve()))
    args.out.write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps(dict(status='Complete later gradient payment checks passed',
        physical_fixtures=len(checks['complete_physical_fixtures']),
        complete_bill_upper=float(Q(row['complete_actual_bill_upper'])),
        prefix_error_upper=float(Q(row['every_prefix_error_upper'])),
        original_prefix_allowance=row['original_every_prefix_allowance'],
        source_sha256=report['source_sha256'], seconds=time.monotonic()-started), indent=2), flush=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--slab', type=Path)
    parser.add_argument('--out', type=Path, default=Path(__file__).with_name('gradient_renewal_window_results.json'))
    main(parser.parse_args())
