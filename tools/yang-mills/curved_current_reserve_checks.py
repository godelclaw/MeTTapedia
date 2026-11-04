#!/usr/bin/env python3
"""Independent consistency checks for curved_current_reserve.py.

Coordinate derivatives are compared with high-precision differentiation.
The sampled partition function is differentiated independently of the
score-covariance estimator. A deterministic contact probe tests the
curvature-odd term at the coupled Gaussian mean; it is not a marginal
Hessian. None of these floating-point checks is a rigorous enclosure.
Requires the diagnostic's dependencies plus mpmath for coordinate checks.
"""
from pathlib import Path
import argparse
import hashlib
import importlib.util
import json
import time
import numpy as np
from scipy.special import logsumexp

SOURCE = Path(__file__).with_name('curved_current_reserve.py')
spec = importlib.util.spec_from_file_location('curved', SOURCE)
c = importlib.util.module_from_spec(spec)
spec.loader.exec_module(c)


def coordinates():
    import mpmath as mp
    mp.mp.dps = 65
    rows = []
    direction = [mp.mpf('.3'), mp.mpf('-.4'), mp.mpf('.2')]
    for scale in ['0', '.000001', '.003', '.07', '.2', '1']:
        v = [mp.mpf(scale)*a for a in [mp.mpf('.2'), mp.mpf('.3'), mp.mpf('-.1')]]
        vn = np.array([str(a) for a in v], dtype=c.DT)
        an = np.array([str(a) for a in direction], dtype=c.DT)
        def group(t):
            x = [a+t*b for a, b in zip(v, direction)]
            radius = mp.sqrt(sum(a*a for a in x))
            f = mp.sin(radius)/radius if radius else mp.mpf(1)
            return [mp.cos(radius)]+[f*a for a in x]
        def logdensity(t):
            radius = mp.sqrt(sum((a+t*b)**2 for a, b in zip(v, direction)))
            return -2*mp.log(mp.sin(radius)/radius) if radius else mp.mpf(0)
        actual = c.exp_coordinate_jet(vn, an)
        group_error = max(abs(mp.mpf(str(actual[k, i]))-mp.diff(lambda t: group(t)[i], 0, k))
            for k in range(3) for i in range(4))
        haar_error = abs(mp.mpf(str(c.haar_contact(vn, an)))-mp.diff(logdensity, 0, 2))
        rows.append(dict(scale=float(scale), group_jet_error=float(group_error),
                         haar_hessian_error=float(haar_error)))
    assert max(max(r['group_jet_error'], r['haar_hessian_error']) for r in rows) < 2e-15
    return dict(precision_digits=mp.mp.dps, comparisons=rows,
                scope='High-precision differentiation, not an interval enclosure.')


def partition():
    case = c.r.CurrentConditional(3, 1, 4, 'su2', 'two')
    coarse = c.background(3, 1, .37)
    means = [m+a for m, a in zip(c.response_mean(case, coarse), case.shifts)]
    beta = 1e4
    rng = np.random.default_rng(11202604)
    steps = [1e-4, 5e-5, 2.5e-5]
    grid_t = [0]+[a for t in steps for a in [t, -t]]
    rows, grid = [], []
    parent = c.exp_vector(coarse/np.sqrt(beta))
    centre = np.sqrt(beta)*case.leading
    charts = c.selected_chart(case, means, coarse, beta)
    def log_selected(t):
        return sum(2*np.log(np.sinc(float(np.linalg.norm(v+t*a))/np.pi))
                   for a, (v, base) in zip(case.sources, charts))
    for i in range(12):
        fields, energy, pin = case.draw(rng)
        sample = []
        for sign in [1, -1]:
            jets, jac, inside, contact = c.make_jets(case, fields, means, coarse, beta, sign)
            assert inside
            value, minimum = c.curved_cost(jets, coarse, beta, 4)
            direct0 = c.h.cost_of_fields(parent, [j[..., 0, :] for j in jets], beta, 4)[0]
            sample.append([float(-value[0]+energy+jac), float(value[1]-centre),
                           float(value[2]-beta*case.leading)])
            point = []
            for t in grid_t:
                groupfields = [c.r.qmul(c.exp_vector(t*a), j[..., 0, :])
                               for a, j in zip(case.shifts, jets)]
                for e, a, (v, base) in zip(case.selected, case.sources, charts):
                    groupfields[0][e] = c.r.qmul(c.exp_vector(v+t*a), base)
                direct = c.h.cost_of_fields(parent, groupfields, beta, 4)[0]
                point.append(float(-value[0]+energy+jac-(direct-direct0)+centre*t
                                   +log_selected(t)-log_selected(0)))
            grid.append(point)
        log0, log1 = sample[0][0], sample[1][0]
        w = np.exp(log0-np.logaddexp(log0, log1))
        rows.append([float(np.logaddexp(log0, log1)-np.log(2)),
            w*sample[0][1]+(1-w)*sample[1][1],
            w*sample[0][1]**2+(1-w)*sample[1][1]**2,
            w*sample[0][2]+(1-w)*sample[1][2], minimum])
    expected = c.estimate(rows, case.leading, beta, case.selected_mass, centre, contact)
    g = -logsumexp(np.array(grid), axis=0)
    details = []
    for k, dt in enumerate(steps):
        second = (g[1+2*k]+g[2+2*k]-2*g[0])/(dt*dt)
        details.append(dict(step=dt,
            direct_hessian_per_mass=float(second/(beta*case.selected_mass)),
            formula_hessian_per_mass=expected['normalized_hessian_per_mass'],
            difference=float(second/(beta*case.selected_mass)-expected['normalized_hessian_per_mass'])))
    assert max(abs(row['difference']) for row in details) < 2e-6
    # Subtracting a different known score is an exact variance identity.
    shifted = [[x[0], x[1]+17, x[2]+34*x[1]+17**2, x[3], x[4]] for x in rows]
    other = c.estimate(shifted, case.leading, beta, case.selected_mass, centre-17, contact)
    shift_residual = abs(expected['normalized_hessian_per_mass']-other['normalized_hessian_per_mass'])
    assert shift_residual < 1e-12
    # At zero background the two implementations have identical actual jets.
    zero = np.zeros_like(coarse)
    means0 = [np.zeros_like(m) for m in means]
    fields, energy, pin = case.draw(rng)
    jets, jac, inside, contact = c.make_jets(case, fields, means0, zero, beta, 1)
    old, oldjac, oldinside = c.r.group_jets(fields, case.shifts, beta)
    value, _ = c.curved_cost(jets, zero, beta, 4)
    oldvalue, _ = c.r.cost_jets(old, 3, beta, 4)
    identity = max(float(abs(jac-oldjac)), float(abs(value-oldvalue).max()),
                   max(float(abs(a-b).max()) for a, b in zip(jets, old)))
    assert identity < 1e-12
    return dict(scope='Finite-difference check of the sampled partition Hessian, retaining selected Haar density and complementary Haar translations. No claim of sampling convergence.',
        parameters=dict(side=3, depth=1, beta=beta, pairs=12, seed=11202604),
        checks=details, score_center_change_residual=shift_residual,
        identity_implementation_residual=identity, estimate=expected)


def contact_probe():
    rows = []
    for depth in [1, 2]:
        case = c.r.CurrentConditional(3, depth, 4, 'su2', 'two')
        for strength in [-1., 0., 1., 2.]:
            coarse = c.background(3, strength, .37)
            means = [a+b for a, b in zip(c.response_mean(case, coarse), case.shifts)]
            zeros = [np.zeros_like(a) for a in means]
            for beta in [1e4, 1e6, 1e8, 1e10]:
                jets, jac, inside, haar = c.make_jets(case, zeros, means, coarse, beta, 1)
                assert inside
                value, minimum = c.curved_cost(jets, coarse, beta, 4)
                delta = float(value[2]-c.DT(beta)*case.leading)
                rows.append(dict(depth=depth, strength=strength, beta=beta,
                    contact_error=delta, sqrt_beta_scaled=delta/np.sqrt(beta),
                    reference=case.leading, minimum_mean=minimum))
    return dict(scope='Zero-noise contact at the coupled Gaussian mean. Not an averaged Hessian or a proof of an asymptotic coefficient.', rows=rows)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--mode', choices=['all', 'coordinates', 'partition', 'contact'], default='all')
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    started = time.monotonic()
    result = dict(source_sha256=hashlib.sha256(SOURCE.read_bytes()).hexdigest(),
                  checker_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
    for key, check in [('coordinates', coordinates), ('partition', partition), ('contact', contact_probe)]:
        if args.mode in ['all', key]:
            result[key] = check()
            print(json.dumps(dict(event='passed', check=key, elapsed=time.monotonic()-started)), flush=True)
    result['elapsed_seconds'] = time.monotonic()-started
    args.output.write_text(json.dumps(result, indent=2)+'\n')


if __name__ == '__main__':
    main()
