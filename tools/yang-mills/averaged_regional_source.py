#!/usr/bin/env python3
"""A coupled full-Haar region of the actual four-dimensional averaged block.

On the side-eight fine torus retain the coarse field V=1. Freeze all fine
links except ((1,0,0,0),0) and ((1,1,0,0),0), denoted v,w. The frozen links
in direction zero are r at x1=1 mod 4, r^-1 at x1=3 mod 4, and 1 otherwise.
Here r is Cartan; v,w range over ALL SU(2), not a Cartan subgroup or chart cut.
Both integrated links are outside the coordinate-ordered cell gauge tree.

Exactly eleven Wilson plaquettes and one averaged-kernel factor vary. Their
action and full sixteen-path mean are
 E=4 psi(v)+psi(v*r)+psi(w)+4 psi(w*r^-1)+psi(v*w^-1),
 M=(6+6*r*r+2*v+r*w+w*r)/16.
The density includes rho_(4 beta)(M,1)/rho_(4 beta)(1,1), with its actual
field-dependent Haar normalizer. The selected source is F=psi(v*w^-1).
Unaffected exterior factors cancel in a conditional ratio. Comparing this
regional partition with the flat regional partition does NOT discard or
price the other exterior factors of the full joint law.

Independent scrambled Sobol importance integrals use the exact Haar volume
in exponential coordinates about the computed minimum. The proposal has
full support, up to a Haar-null point. Reported errors and effective sample
sizes are diagnostics, not interval bounds or control of unobserved tails.
This is a one-step conditional of the original Wilson input; it is NOT an
arbitrary-depth generated-prior theorem or the frozen kinetic reference.

Requires numpy, scipy, sympy and autograd (for the independent lattice check).
Run from the repository root:
  python3 tools/yang-mills/averaged_regional_source.py --output report.json
"""
from __future__ import annotations

import argparse
import hashlib
import importlib.util
import itertools
import json
from pathlib import Path
import time

import numpy as np
import scipy
from scipy.optimize import minimize
from scipy.special import ive, logsumexp
from scipy.stats import chi, qmc
import sympy as sp


ONE = np.array([1., 0., 0., 0.])


def mul(q, r):
    q, r = np.asarray(q), np.asarray(r)
    a, b = q[..., :1], r[..., :1]
    u, v = q[..., 1:], r[..., 1:]
    return np.concatenate((a*b-np.sum(u*v, axis=-1, keepdims=True),
                           a*v+b*u+np.cross(u, v)), axis=-1)


def star(q):
    return np.asarray(q)*np.array([1., -1., -1., -1.])


def exponential(a):
    radius = np.linalg.norm(a, axis=-1, keepdims=True)
    return np.concatenate((np.cos(radius), np.sinc(radius/np.pi)*a), axis=-1)


def cartan(angle):
    return np.array([np.cos(angle), np.sin(angle), 0., 0.])


def psi(q):
    # Unit quaternion identity; stable at small angles.
    return np.sum((q-ONE)**2, axis=-1)/2


def energy(v, w, r):
    return (4*psi(v)+psi(mul(v, r))+psi(w)
            +4*psi(mul(w, star(r)))+psi(mul(v, star(w))))


def mean(v, w, r):
    return (6*ONE+6*mul(r, r)+2*v+mul(r, w)+mul(w, r))/16


def log_radial(s):
    """log(exp(-s) Z(s,1)); exact continuous definition at s=0."""
    s = np.asarray(s)
    safe = np.maximum(s, 1e-8)
    raw = np.log(2*ive(1, safe)/safe)
    return np.where(s < 1e-5, -s+s*s/8-s**4/384, raw)


def cost(v, w, beta, r, t):
    m = mean(v, w, r)
    length = np.linalg.norm(m, axis=-1)
    # length - m.re, rationalized where m.re>0.
    defect = np.where(m[..., 0] > 0,
                      np.sum(m[..., 1:]**2, axis=-1)/(length+m[..., 0]),
                      length-m[..., 0])
    kernel = (4*beta*defect+log_radial(4*beta*length)-log_radial(4*beta))
    return beta*(energy(v, w, r)-t*psi(mul(v, star(w))))+kernel


def finite_hessian(fun, x, step=2e-4):
    dim = len(x)
    answer = np.zeros((dim, dim))
    origin = float(fun(x))
    for i in range(dim):
        ei = np.eye(dim)[i]*step
        answer[i, i] = (fun(x+ei)+fun(x-ei)-2*origin)/step**2
        for j in range(i):
            ej = np.eye(dim)[j]*step
            answer[i, j] = answer[j, i] = (
                fun(x+ei+ej)-fun(x+ei-ej)-fun(x-ei+ej)+fun(x-ei-ej))/(4*step**2)
    return answer


def minimum(beta, angle, t):
    r = cartan(angle)
    # Cartan reduction is used ONLY to find a proposal center. Sampling below
    # covers the full six-dimensional group. No global minimum is certified.
    f = lambda x: float(cost(cartan(x[0]), cartan(x[1]), beta, r, t)/beta)
    candidates = []
    for initial in ([0., angle], [-.15*angle, .56*angle], [.2, -.2]):
        result = minimize(f, initial, method='BFGS',
                          options=dict(gtol=2e-9, maxiter=300))
        candidates.append(result)
    best = min(candidates, key=lambda x: x.fun)
    center = np.array([cartan(best.x[0]), cartan(best.x[1])])
    local = lambda y: float(cost(*mul(exponential(y.reshape(2, 3)), center),
                                 beta, r, t)/beta)
    hessians = [finite_hessian(local, np.zeros(6), step)
                for step in (2e-4, 1e-4)]
    h = hessians[-1]
    precision = np.array([np.trace(h[:3, :3])/3, np.trace(h[3:, 3:])/3])*beta
    grad = [(local(np.eye(6)[i]*1e-5)-local(-np.eye(6)[i]*1e-5))/2e-5
            for i in range(6)]
    assert np.min(precision) > 0
    return center, beta*best.fun, precision, dict(
        center_angles=best.x.tolist(), stationary_residual=max(map(abs, grad)),
        hessian_min_eigenvalue=float(np.linalg.eigvalsh(h).min()),
        hessian_refinement_residual=float(abs(hessians[0]-hessians[1]).max()),
        optimizer_success=bool(best.success),
        optimizer_message=str(best.message))


def proposal(uniform, center, precision):
    """Independent truncated 3D normals, converted to Haar density exactly."""
    u = uniform.reshape(-1, 2, 3)
    cdf = chi.cdf(np.pi*np.sqrt(precision), 3)
    radius = chi.ppf(u[..., 0]*cdf, 3)/np.sqrt(precision)
    polar = 2*u[..., 1]-1
    azimuth = 2*np.pi*u[..., 2]
    sine = np.sqrt(np.maximum(0., 1-polar*polar))
    direction = np.stack((polar, sine*np.cos(azimuth), sine*np.sin(azimuth)), axis=-1)
    links = mul(exponential(radius[..., None]*direction), center)
    log_euclidean = (1.5*np.log(precision/(2*np.pi))
                     -.5*precision*radius**2-np.log(cdf))
    # Probability Haar is (sin |a|/|a|)^2 da/(2 pi^2).
    log_jacobian = 2*np.log(np.sinc(radius/np.pi))-np.log(2*np.pi*np.pi)
    log_density_haar = np.sum(log_euclidean-log_jacobian, axis=-1)
    return links[:, 0], links[:, 1], log_density_haar


def cutoff(t):
    x = np.clip(t, 0, 1)
    return (1-x)**5*(1+5*x+15*x*x+35*x**3+70*x**4)


def integrate(beta, angle, t, theta, power, seed):
    center, minimum_value, precision, checks = minimum(beta, angle, t)
    points = qmc.Sobol(6, scramble=True, seed=seed).random_base2(power)
    v, w, logq = proposal(points, center, precision)
    r = cartan(angle)
    logw = -(cost(v, w, beta, r, t)-minimum_value)-logq
    total = logsumexp(logw)
    centered_log_z = float(total-np.log(len(logw)))
    source = psi(mul(v, star(w)))
    bad = 1-cutoff((8*source-theta*theta)/(3*theta*theta))
    normalized = np.exp(logw-total)
    return dict(
        beta=beta, angle=angle, source_t=t, theta=theta,
        power=power, seed=seed, trial_minimum=minimum_value,
        centered_log_partition=centered_log_z,
        log_partition=centered_log_z-minimum_value,
        bad_cutoff_expectation=float(normalized@bad),
        source_expectation=float(normalized@source),
        effective_sample_fraction=float(np.exp(2*total-logsumexp(2*logw))/len(logw)),
        minimum_sampled_mean_norm=float(np.linalg.norm(mean(v, w, r), axis=-1).min()),
        **checks)


def lattice_check():
    spec = importlib.util.spec_from_file_location(
        'averaged_nonlinear_diagnostic', Path(__file__).with_name('averaged_nonlinear_diagnostic.py'))
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    module.anp = np
    side = 8
    r = cartan(.23)
    field = np.zeros((side,)*4+(4, 4)); field[..., 0] = 1
    for x in itertools.product(range(side), repeat=4):
        if x[1] % 4 == 1:
            field[x+(0,)] = r
        elif x[1] % 4 == 3:
            field[x+(0,)] = star(r)
    vindex, windex = (1, 0, 0, 0, 0), (1, 1, 0, 0, 0)
    baseline_action = float(module.quaternion_action(field, 4))
    baseline_means = module.quaternion_paths(field, 4)
    rng = np.random.default_rng(6112026)
    action_error = mean_error = other_means_error = 0.
    for _ in range(4):
        v, w = rng.normal(size=(2, 4)); v /= np.linalg.norm(v); w /= np.linalg.norm(w)
        updated = field.copy(); updated[vindex] = v; updated[windex] = w
        action_error = max(action_error, abs(float(module.quaternion_action(updated, 4))
                                             -baseline_action-energy(v, w, r)+energy(ONE, r, r)))
        actual = module.quaternion_paths(updated, 4)
        mean_error = max(mean_error, float(abs(actual[0, 0, 0, 0, 0]-mean(v, w, r)).max()))
        delta = actual-baseline_means; delta[0, 0, 0, 0, 0] = 0
        other_means_error = max(other_means_error, float(abs(delta).max()))
    assert max(action_error, mean_error, other_means_error) < 1e-9
    return dict(side=side, dimension=4, variable_links=[vindex, windex],
                varying_plaquettes=11, varying_kernel_factors=1, paths_per_mean=16,
                action_residual=action_error, mean_residual=mean_error,
                unchanged_means_residual=other_means_error)


def gaussian_check():
    v, w, r, t = sp.symbols('v w r t', real=True)
    quadratic = (4*v*v+(v+r)**2+w*w+4*(w-r)**2+(1-t)*(v-w)**2)/2
    quadratic += (v+w+7*r)**2/32
    h = sp.hessian(quadratic, (v, w))
    determinant = sp.factor(h.det())
    assert sp.simplify(determinant-(41*(7-2*t)/8)) == 0
    minimizer = sp.solve([sp.diff(quadratic, v), sp.diff(quadratic, w)], [v, w])
    return dict(precision=[[str(z) for z in row] for row in h.tolist()],
                determinant=str(determinant),
                minimum=sp.factor(quadratic.subs(minimizer)).__str__(),
                minimizer={str(k): str(sp.factor(z)) for k, z in minimizer.items()},
                centered_log_source_limit='(3/2)*log(7/(7-2*t))')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path, required=True)
    parser.add_argument('--powers', nargs='+', type=int, default=[14, 16])
    parser.add_argument('--seeds', nargs='+', type=int, default=[1701, 1702, 1703, 1704])
    parser.add_argument('--betas', nargs='+', type=float, default=[64, 1024, 65536, 1e8])
    parser.add_argument('--p', type=float, default=64.)
    args = parser.parse_args()
    started = time.monotonic()
    checks = lattice_check()
    symbolic = gaussian_check()
    rows = []
    for beta in args.betas:
        theta = min(.2, args.p/np.sqrt(beta))
        for angle, t, power, seed in itertools.product(
                [0., .875*theta], [0., .25], args.powers, args.seeds):
            rows.append(integrate(beta, angle, t, theta, power, seed))
        print(json.dumps(dict(beta=beta, completed_rows=len(rows))), flush=True)
    comparisons = []
    for beta in args.betas:
        for nonflat, power in itertools.product([False, True], args.powers):
            selected = [r for r in rows if r['beta'] == beta and r['power'] == power
                        and (r['angle'] != 0) == nonflat]
            zero = [r for r in selected if r['source_t'] == 0]
            tilted = [r for r in selected if r['source_t'] != 0]
            flat = [r for r in rows if r['beta'] == beta and r['power'] == power
                    and r['angle'] == 0 and r['source_t'] == 0]
            entropies = [a['centered_log_partition']-b['centered_log_partition']
                         for a, b in zip(tilted, zero)]
            payments = [(a['log_partition']+np.log(a['bad_cutoff_expectation'])
                         -b['log_partition']) if a['bad_cutoff_expectation'] > 0 else None
                        for a, b in zip(tilted, flat)]
            representative = zero[0]
            comparisons.append(dict(
                beta=beta, nonflat=nonflat, power=power,
                theta=representative['theta'], boundary_angle=representative['angle'],
                centered_log_source_mean=float(np.mean(entropies)),
                randomized_standard_error=(float(np.std(entropies, ddof=1)/np.sqrt(len(entropies)))
                                           if len(entropies) > 1 else None),
                minimum_shift=zero[0]['trial_minimum']-tilted[0]['trial_minimum'],
                conditional_bad_mean=float(np.mean([a['bad_cutoff_expectation'] for a in zero])),
                log_bad_source_over_flat_partition=payments,
                analytic_pair_bound=72-beta*representative['theta']**2/16
                    -.75*beta*float(psi(cartan(representative['angle']))),
                minimum_effective_sample_fraction=min(a['effective_sample_fraction'] for a in selected)))
    report = dict(
        status='Numerical calibration, not a proof or interval certificate',
        model='Full SU2 two-root-link conditional of the actual one-step averaged Wilson joint law',
        scope='Original Wilson prior, flat retained coarse field, frozen regular fine exterior; no generated-prior induction',
        normalization='All varying Wilson factors and normalized averaged kernels retained; comparison to flat regional partition only',
        limitations=['Trial minima are not certified global minima',
                     'Randomized QMC errors do not certify rare tails',
                     'A zero observed bad weight is not evidence of zero bad probability; its log is null',
                     'No spatial-volume or elimination-depth uniformity follows',
                     'Regional flat normalizer is not the frozen kinetic-reference normalizer'],
        source_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        numpy_version=np.__version__, scipy_version=scipy.__version__,
        lattice_check=checks, gaussian_check=symbolic, comparisons=comparisons, rows=rows,
        elapsed_seconds=time.monotonic()-started)
    args.output.write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps(dict(status=report['status'], elapsed_seconds=report['elapsed_seconds'])))


if __name__ == '__main__':
    main()
