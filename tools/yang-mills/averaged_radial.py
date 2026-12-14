"""One-cycle Wilson response. Run with OPENBLAS_NUM_THREADS=1.

The rational calculation concerns the completion. Fourier and quadrature
values concern the Maxwell limit with the harmonic shift omitted. The
optional importance trial uses full SU(2) histories and the limiting tag.
Neither calculation gives a rigorous bound on an unobserved supremum.
"""
import argparse
from fractions import Fraction
from itertools import product
import json
from pathlib import Path

import numpy as np
from scipy.integrate import quad_vec
import sympy as sy

import averaged_conditional_centers as cc
import averaged_haar_importance as haar


def exact():
    r = sy.Symbol("r")
    x = r**2/2
    jet = sy.diff(x**7/(1+x**6), r, 4)
    value = Fraction(jet.subs(r, sy.Rational(13, 10)))
    assert -795 < value < -794
    # Radial Taylor coefficients, taper and fourth cumulant identity.
    assert sy.series(x**7/(1+x**6), r, 0, 15).removeO() == x**7
    a, b, c, d, t = sy.symbols("a b c d t")
    mgf = 1 + a*t + b*t**2/2 + c*t**3/6 + d*t**4/24
    k = sy.diff(sy.log(mgf), t, 4).subs(t, 0)
    assert sy.expand(k - (d-4*a*c-3*b*b+12*a*a*b-6*a**4)) == 0
    return {"radial_fourth_at_13_over_10": str(value),
            "fourth_log_derivative": str(k)}


def tangent(h):
    """First marginal variance and second conditioned curvature rows."""
    shape = (h,)*4
    prior = cc.precision_grid(2*h, 1, 4.)
    v = np.zeros(96)
    b = np.empty(shape+(96,), complex)
    marginal = error = 0.
    for site in product(range(h), repeat=4):
        p = 2*np.pi*np.array(site)/h
        _, q = haar.cell_operators(p, [0.]*4)
        q = q[:, haar.free]
        modes = np.array(site) + h*haar.bits
        matrices = np.array([prior[tuple(u)] for u in modes])
        a = cc.alias_matrix(p, matrices)[np.ix_(haar.free, haar.free)]
        mat = a + 4*q.conj().T @ q
        for u in modes:
            if any(u):
                k = np.pi*u/h
                variances = cc.generated_variances(k, 1, 4.)
                marginal += abs(np.expm1(1j*k[0]))**2 * variances[1]
                marginal += abs(np.expm1(1j*k[1]))**2 * variances[0]
        rows = np.zeros((96, 64), complex)
        j = 0
        for i in range(4):
            for k in range(i+1, 4):
                for e, eps in enumerate(haar.bits):
                    rows[j, 4*e+i] += 1
                    rows[j, 4*e+k] -= 1
                    for mu, nu, sign in ((i,k,1), (k,i,-1)):
                        dst = eps.copy()
                        dst[mu] ^= 1
                        c = np.exp(1j*p[mu]) if eps[mu] else 1
                        rows[j, 4*haar.index[tuple(dst)]+nu] += sign*c
                    j += 1
        rows = rows[:, haar.free]
        assert np.allclose(rows[:16], [cc.fine_curl_row(p,i) for i in range(16)])
        cov = np.linalg.inv(mat)
        error = max(error, float(abs(mat @ cov - np.eye(49)).max()))
        v += ((rows @ cov)*rows.conj()).sum(axis=1).real
        b[site] = rows @ cov @ (4*q[0].conj())
    v /= h**4
    marginal /= (2*h)**4
    kernel = np.fft.ifftn(b, axes=(0,1,2,3))
    assert abs(kernel.imag).max() < 1e-12
    b = kernel.real
    assert min(v) > .79999 and max(v) < 1.563
    assert np.sum(b*b) < 20.001
    # At zero the log jet of the convolution is the fourth cumulant
    # of one projection divided by v^4. Split at x=2, the ball boundary.
    def density(r):
        x = r*r/2
        w = r*r*np.exp(-x/v - (4-1/marginal)*x**7/(1+x**6))
        return np.array([w, w*r**2/3, w*r**4/5])

    def integrate(eps):
        args = dict(epsrel=eps, epsabs=eps)
        a, ea = quad_vec(density, 0., 2., **args)
        c, ec = quad_vec(density, 2., np.inf, **args)
        z, m2, m4 = a+c
        k4 = m4/z - 3*(m2/z)**2
        return float(np.sum(abs(k4)*(b/v)**4)), float(max(c[0]/z)), float(ea+ec)

    row, tail, err = integrate(1e-11)
    check = integrate(1e-8)[0]
    return dict(h=h, zero_shift_prior_variance=float(marginal),
                posterior_variance_range=[float(min(v)), float(max(v))],
                max_solve_residual=error, max_abs_response=float(abs(b).max()),
                response_square_sum=float(np.sum(b*b)),
                unweighted_fourth_leverage_sum=float(np.sum((b*b/v)**2)),
                sum_abs_axial_fourth_at_zero=row, quadrature_error_estimate=err,
                quadrature_row_change=abs(row-check), max_tilted_fraction_x_gt_two=tail)


def nonlinear(h, variance, samples):
    """Independent importance histories at V=1. The tag is a proxy."""
    seed = 20261214+h
    rng = np.random.default_rng(seed)
    model = haar.Tangent(h, 2, np.zeros(4), 4.)
    betas = [2**22, 2**26]
    stats = {b: [] for b in betas}
    mul, inv = haar.qmul, haar.star

    def square(u, i, j):
        a, b = u[..., i, :], u[..., j, :]
        return mul(mul(a, np.roll(b, -1, axis=i)),
                   inv(mul(b, np.roll(a, -1, axis=j))))

    def x(q):
        return beta*.5*((q-np.array([1.,0.,0.,0.]))**2).sum(axis=-1)

    for _ in range(samples):
        draw, energy, _ = haar.gaussian_draw(model, model, rng)
        for beta in betas:
            v, fields, jac, inside = haar.group_fields(h, np.zeros(4), draw[0], beta**(-.5))
            assert inside
            cost, _ = haar.cost_of_fields(v, fields, beta, 4.)
            p, q = square(fields[0],0,1), square(fields[0],2,3)
            comm = beta*x(mul(mul(p,q),inv(mul(q,p))))
            y = x(p)
            mark = -(4-1/variance)*y**7/(1+y**6)
            stats[beta].append([jac+energy-cost, y.mean(), comm.mean(),
                                np.exp(.5*mark).mean(), np.exp(mark).mean(),
                                (np.exp(mark)*(y>2)).mean()])

    def report(rows):
        a = np.array(rows)
        weights = np.exp(a[:,0]-a[:,0].max())
        weights /= weights.sum()
        est = weights @ a[:,1:]
        jack = (est-weights[:,None]*a[:,1:])/(1-weights[:,None])
        return dict(ess=1/float(weights@weights), means=est.tolist(),
                    jackknife_se=(jack.std(axis=0)*np.sqrt(samples-1)).tolist())
    return dict(h=h, samples=samples, seed=seed, by_beta={b:report(stats[b]) for b in betas})


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--samples", type=int, default=0)
    parser.add_argument("--output", type=Path)
    opt = parser.parse_args()
    result = dict(symbolic=exact(), gaussian=[tangent(h) for h in (3,4,5)])
    if opt.samples:
        assert opt.samples >= 3
        result.update(
            trial_columns=["beta_y", "beta_squared_commutator_action",
                           "half_tilt", "full_tilt", "full_tilt_times_indicator_x_gt_two"],
            trial_scope="Exact group weights at identity. Maxwell zero-shift proxy tag. "
                        "Within-history average over all 01 faces. No volume guarantee.",
            trial=[nonlinear(g["h"], g["zero_shift_prior_variance"], opt.samples)
                   for g in result["gaussian"][:2]])
    text = json.dumps(result, indent=2, allow_nan=False)+"\n"
    if opt.output:
        opt.output.write_text(text)
    else:
        print(text, end="")
