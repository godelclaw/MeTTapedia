#!/usr/bin/env python3
"""Enclose a later positive higher-fluid return on one actual NS history.

The full continuous-time velocity residual and carried error controls reuse
pressure_prefix_certificate. An exact time-quadrature rule and a derivative
error balance enclose the signed higher-tail work, retaining every generated
parent and pressure output. The arithmetic model is IEEE binary64 with
explicit outward bounds. This is analytic/computational, not Lean-certified.
"""

import argparse
import hashlib
import json
from fractions import Fraction as Q
from math import comb
from pathlib import Path
import sys
import time

import numpy as np
import sympy as sy

import pressure_prefix_certificate as pc
from pressure_prefix_control import VelocityFlow, require


def sqrt_up(x):
    return float(pc.up(np.sqrt(x)))


def quadrature_weights():
    matrix = sy.Matrix([[sy.Rational(i, 15)**j for i in range(16)]
                        for j in range(16)])
    weights = matrix.inv()*sy.Matrix([sy.Rational(1, j+1) for j in range(16)])
    weights = [Q(str(w)) for w in weights]
    for j in range(16):
        require(sum(w*Q(i, 15)**j for i, w in enumerate(weights)) == Q(1, j+1),
                'Exact degree-fifteen quadrature moment')
    require(sum(weights) == 1, 'The exact signed quadrature weights sum to one')
    return weights


def derivative_fields(verifier, raw, raw_radius=0.):
    a, ar = pc.reconstruct(raw, verifier.K, verifier.k2)
    ar = pc.add(ar, raw_radius)  # Hermitian and Leray maps are l2 contractions.
    a = a*(verifier.k2 > 2)[..., None]
    gradients, errors = [], []
    for j in range(3):
        coeff = 1j*verifier.K[..., j, None]*a
        radius = pc.add(pc.mul(verifier.kmax, ar),
                        pc.mul(8*pc.U, pc.mul(verifier.kmax, pc.norm(a))))
        value, radius = verifier.fft.physical(verifier.enlarge(coeff), radius)
        gradients.append(value)
        errors.append(radius)
    B = np.stack(gradients, axis=-1)
    omega = np.stack((B[..., 2, 1]-B[..., 1, 2], B[..., 0, 2]-B[..., 2, 0],
                      B[..., 1, 0]-B[..., 0, 1]), axis=-1)
    gb = pc.mul(verifier.fft.sqrt_volume, pc.sum_upper(errors))
    gw = pc.add(pc.mul(2, gb), pc.mul(16*pc.U, pc.norm(B)))
    mb = pc.add(float(pc.vector_sizes(B.reshape(B.shape[:-2]+(9,))).max()), gb)
    mw = pc.add(float(pc.vector_sizes(omega).max()), gw)
    return B, omega, gb, gw, mb, mw


def physical_work(verifier, raw, raw_radius=0.):
    B, omega, gb, gw, mb, mw = derivative_fields(verifier, raw, raw_radius)
    value = float(np.mean(np.sum(omega*np.einsum('...ij,...j->...i', B, omega), axis=-1)))
    error = pc.add(pc.mul(gb, pc.mul(mw, mw)),
                   pc.mul(mb, pc.add(pc.mul(2, pc.mul(mw, gw)), pc.mul(gw, gw))))
    magnitude = pc.mul(mb, pc.mul(mw, mw))
    require(64*pc.U*verifier.fft.volume < .01, 'The cubic reduction has a finite error factor')
    error = pc.add(error, pc.mul(64*pc.U*verifier.fft.volume, max(1., magnitude)))
    return value, error


def bernstein_work(verifier, raw, h):
    fields = [derivative_fields(verifier, a) for a in raw]
    centres, radii, total_weights = [0.]*16, [0.]*16, [Q(0) for _ in range(16)]
    for i in range(6):
        for j in range(6):
            for ell in range(6):
                _, wi, _, ei, _, mi = fields[i]
                bj, _, ej, _, mj, _ = fields[j]
                _, wl, _, el, _, ml = fields[ell]
                value = float(np.mean(np.sum(wi*np.einsum('...ij,...j->...i', bj, wl), axis=-1)))
                error = pc.sum_upper([pc.mul(ej, pc.mul(mi, ml)),
                                      pc.mul(ei, pc.mul(mj, ml)), pc.mul(el, pc.mul(mj, mi))])
                magnitude = pc.mul(mj, pc.mul(mi, ml))
                error = pc.add(error, pc.mul(64*pc.U*verifier.fft.volume, max(1., magnitude)))
                k = i+j+ell
                weight = Q(comb(5, i)*comb(5, j)*comb(5, ell), comb(15, k))
                total_weights[k] += weight
                w = float(weight)
                term = w*value
                centres[k] += term
                radii[k] = pc.add(radii[k], pc.mul(float(pc.up(w)), error))
                radii[k] = pc.add(radii[k], pc.mul(16*pc.U, max(1., abs(term), abs(centres[k]))))
    require(all(w == 1 for w in total_weights), 'Exact cubic Bernstein weights form a partition of unity')
    lower = [float(pc.down(v-e)) for v, e in zip(centres, radii)]
    require(Q(min(lower)) > Q(9, 10000),
            'The entire reference higher-work polynomial is positive on the whole interval')
    integral = h*sum(centres)/16
    radius = pc.add(pc.mul(h/16, pc.sum_upper(radii)),
                    pc.mul(64*pc.U, max(1., abs(integral))))
    return dict(coefficients=centres, coefficient_radii=radii,
                all_time_reference_lower=min(lower), exact_reference_lower='9/10000',
                integral=integral, integral_radius=radius)


def work_integral(verifier, raw, h):
    # The cubic of a quintic Bernstein curve has time degree at most fifteen.
    # The doubled spatial grid resolves its exact zero Fourier coefficient.
    for a in raw:
        require(np.all(a[np.any(abs(verifier.K) >= verifier.n/3, axis=-1)] == 0),
                'Exact spatial support resolves every cubic mean without aliasing')
    value, error = 0., 0.
    for i, weight in enumerate(quadrature_weights()):
        tau = Q(i, 15)
        bern = [Q(comb(5, j))*tau**j*(1-tau)**(5-j) for j in range(6)]
        require(sum(bern) == 1 and all(b >= 0 for b in bern), 'Exact Bernstein evaluation')
        at, radius = pc.combine(raw, [0.]*6, bern)
        v, e = physical_work(verifier, at, radius)
        w = float(weight)
        term = w*v
        value += term
        error = pc.add(error, pc.mul(float(pc.up(abs(w))), e))
        error = pc.add(error, pc.mul(16*pc.U, max(1., abs(term), abs(value))))
    result = h*value
    error = pc.add(pc.mul(h, error), pc.mul(4*pc.U, max(1., abs(result))))
    return result, error


def error_integral(row, Ystart, h, nu, rhoM, rhoH):
    x, y = row['Xmax'], row['Ymax']
    cup = float(pc.up(26*float(pc.up(22/7))))
    kappa = float(pc.up(pc.mul(27, pc.mul(cup, cup))/
                         pc.down(32*pc.down(pc.down(nu*nu)*nu))))
    sixth = 1.
    for _ in range(6):
        sixth = pc.mul(sixth, y)
    rhs = pc.sum_upper([pc.mul(4, pc.mul(row['S'], pc.mul(y, y))),
                       pc.mul(2, pc.mul(row['D'], pc.mul(x, y))),
                       pc.mul(2, pc.mul(kappa, sixth)), pc.mul(2, pc.mul(row['epsilon1'], y))])
    dissipation = float(pc.up(pc.add(pc.mul(Ystart, Ystart), pc.mul(h, rhs))/pc.down(nu)))
    mixed = pc.mul(h, pc.add(pc.mul(4, pc.mul(rhoM, pc.mul(rhoH, y))),
                            pc.mul(4, pc.mul(rhoM, pc.mul(y, y)))))
    cubic = pc.mul(10, pc.mul(pc.mul(y, sqrt_up(y)),
                   pc.mul(sqrt_up(sqrt_up(h)),
                          pc.mul(sqrt_up(dissipation), sqrt_up(sqrt_up(dissipation))))))
    return pc.add(mixed, cubic), dissipation


def observe(verifier, raw, records, h, nu):
    require(records and records[-1]['end_time'] == 1.5 and h == 1/32 and nu == .25,
            'The observer consumes the stated continuous prefix')
    pairs = [pc.reconstruct(a, verifier.K, verifier.k2) for a in raw]
    sizes = [verifier.norms(a*(verifier.k2 > 2)[..., None], radius) for a, radius in pairs]
    rhoM, rhoH = max(s['C'] for s in sizes), max(s['H1'] for s in sizes)
    reference, arithmetic = work_integral(verifier, raw, h)
    polynomial = bernstein_work(verifier, raw, h)
    require(abs(reference-polynomial['integral']) <= pc.add(arithmetic, polynomial['integral_radius']),
            'Independent exact quadrature and cubic Bernstein integration agree')
    comparison, dissipation = error_integral(records[-1], records[-1]['Ystart'],
                                            h, nu, rhoM, rhoH)
    lower = float(pc.down(reference-pc.add(arithmetic, comparison)))
    require(Q(lower) > Q(1, 50000),
            'Actual signed higher-tail work is strictly positive over the final whole interval')
    weighted_lower = float(pc.down(h*polynomial['all_time_reference_lower']-
                                   pc.mul(1.5, comparison)))
    require(Q(weighted_lower) > Q(1, 50000),
            'The actual original-data history weight also has a positive later return')
    return dict(window=['47/32', '3/2'], reference_integral=reference,
                arithmetic_radius=arithmetic, continuum_comparison_radius=comparison,
                error_dissipation_upper=dissipation, rho_gradient_Wiener_upper=rhoM,
                rho_gradient_L2_upper=rhoH, actual_higher_work_integral_lower=lower,
                exact_positive_lower='1/50000',
                complete_reference_work_polynomial=polynomial,
                original_weight_ratio_upper='3/2',
                actual_weighted_work_lower='chi(3/2)/50000',
                normalized_weighted_work_lower=weighted_lower,
                conclusion='The SAME actual unforced higher tail depletes initially and has positive work on a later interval',
                restriction='Refutes permanent higher-tail depletion; does not refute a finite original-data reserve')


def replay(records, h=1/32, nu=.25):
    X = Y = 0.
    for index, row in enumerate(records):
        require(Q(row['end_time']) == (index+1)*Q(h) and row['Ystart'] == Y,
                'Every interval inherits the original carried state')
        controlled = pc.control_step(X, Y, row, h, nu)
        require(all(controlled[k] == row[k] for k in controlled),
                'Independent scalar replay agrees with every full-prefix endpoint')
        X, Y = controlled['X'], controlled['Y']
    require(len(records) == 48, 'All forty-eight physical intervals are retained')
    return dict(status='every carried scalar control replayed', endpoint_H1_error=Y,
                scope='Scalar replay alone does not regenerate the spatial residual premises')


def fixtures():
    import actual_generated_band as ag
    pc.arithmetic_check()
    weights = quadrature_weights()
    verifier = pc.SlabVerifier(32, .25)
    raw = np.zeros((32, 32, 32, 3), complex)
    field = [{}, {}, {}]
    for k, vector in (((1, 1, 1), (1, -1, 0)), ((1, -1, 2), (2, 0, -1)),
                       ((2, 0, 3), (3, 0, -2))):
        require(sum(x*y for x, y in zip(k, vector)) == 0, 'Exact transverse fixture')
        for j, value in enumerate(vector):
            if value:
                # Reverse all sine amplitudes so the exact cubic is +37.
                field[j][k] = ag.f.II*Q(value, 2)
                field[j][tuple(-x for x in k)] = -ag.f.II*Q(value, 2)
                raw[tuple(x % 32 for x in k)+(j,)] = value*.5j
                raw[tuple(-x % 32 for x in k)+(j,)] = -value*.5j
    exact = Q(str(ag.gp.literal_triple(field, field, field)))
    require(exact == Q(str(ag.cc.triple(field, field, field))) == 37,
            'Independent exact Gaussian-rational trigonometric cubic')
    value, radius = physical_work(verifier, raw)
    require(abs(Q(value)-exact) <= Q(radius),
            'The actual-size observer encloses the exact nonzero physical cubic')
    integral, error = work_integral(verifier, [raw]*6, 1/32)
    require(abs(Q(integral)-exact/32) <= Q(error),
            'Exact time quadrature encloses the independent constant-curve integral')
    require(Q(6, 64) < Q(1, 9),
            'The original weight ratio has log variation sqrt(6)/8<1/3')
    require(1/(1-Q(1, 3)) == Q(3, 2),
            'The exponential Taylor series is below the geometric ratio bound')
    return dict(status='exact quadrature, actual-size nonzero cubic and original-weight receipts passed',
                quadrature_weights=list(map(str, weights)), exact_spatial_cubic=str(exact),
                observed_spatial_cubic=value, spatial_radius=radius,
                exact_constant_integral=str(exact/32), observed_constant_integral=integral,
                constant_integral_radius=error,
                scope='Operator/arithmetic fixtures, not an actual NS reachability claim')


def generate():
    pc.arithmetic_check()
    amps,nu,n,dt,h,final=(2,1,1),.25,32,1/512,1/32,1.5
    flow,verifier=VelocityFlow(n,nu),pc.SlabVerifier(n,nu)
    state=np.zeros_like(flow.initial)
    for amplitude,k,j in zip(amps,((0,1,0),(0,0,1),(1,0,0)),(0,0,2)):
        state[tuple(x%n for x in k)+(j,)]=amplitude*n**3/2
        state[tuple(-x%n for x in k)+(j,)]=amplitude*n**3/2
    X=Y=0.; previous=None; records=[]; digest=hashlib.sha256(); start=time.time()
    last_raw=None
    for slab in range(round(final/h)):
        old=state.copy(); f0,j0=flow.jets(old)
        for _ in range(round(h/dt)): state,_=flow.step(state,dt)
        f1,j1=flow.jets(state)
        raw=[np.ascontiguousarray(a/n**3) for a in pc.bernstein(old,state,f0,f1,j0,j1,h)]
        require(previous is None or np.array_equal(raw[0],previous),'Exact inherited seam')
        previous=raw[-1].copy()
        for a in raw: digest.update(a.tobytes())
        row=verifier.slab(raw,h); Ystart=Y
        control=pc.control_step(X,Y,row,h,nu); X,Y=control['X'],control['Y']
        row.update(control); row['end_time']=(slab+1)*h; row['Ystart']=Ystart
        records.append(row); last_raw=raw
        print(json.dumps(dict(stage='accepted slab',slab=slab+1,Y=Y,elapsed=time.time()-start)),
              file=sys.stderr,flush=True)
    return dict(scope='Actual unforced NS prefix under the stated binary64 enclosure model; not Lean',
                datum='(2cos y+cos z,0,cos x)', amps=amps, nu=nu, n=n, dt=dt, h=h, final=final,
                curve_sha256=digest.hexdigest(), records=records, scalar_replay=replay(records),
                observation=observe(verifier,last_raw,records,h,nu),
                last_slab_sha256=hashlib.sha256(np.array(last_raw).tobytes()).hexdigest(),
                source_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--generate', action='store_true',
                        help='Generate all forty-eight spatial residual intervals and the later work enclosure')
    args = parser.parse_args()
    if args.generate:
        result = generate()
    else:
        archive = json.loads(Path(__file__).with_name('higher_tail_renewal_prefix_results.json').read_text())
        require(archive['source_sha256'] == hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
                'The archived prefix uses the current canonical source')
        result = dict(fixtures=fixtures(), scalar_replay=replay(archive['records']),
                      archived_observation=archive['observation'],
                      scope='Arithmetic fixtures and all carried scalar controls; spatial premises come from the full generating run')
    print(json.dumps(result, indent=2, sort_keys=True))
