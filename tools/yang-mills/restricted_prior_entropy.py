#!/usr/bin/env python3
"""Restricted Gaussian priors can release extensive source entropy.

This scalar calibration is not an SU(2) model. The hidden variables x_i
are integrated on [-1,1]; the current variables (u,y_0,...,y_{N-1}) are
unrestricted real variables. With a_i=2^(-i-2), p=2^(N+7), define

 H_t(u,y)=(1-t)u^2/2-(3p/4)u
          + sum_i [y_i^2/2-log I(a_i*(p-u)+y_i)],
 I(c)=integral_{-1}^1 exp(-x^2+c*x) dx.

The source is t*u^2/2 and t=1/4. Report
 log Z_t-log Z_0+min H_t-min H_0,
so the exact marginal minimum shift is removed. Gaussian completion
reduces each partition to one real integral. Minima are solved using the
actual marginal Hessian, retaining all restricted normalizers.

Analytically, (5/24)I <= Hess H_t <= I for 0<=t<=1/4, uniformly in N,p.
Hessian rows have exponential spatial sums <=2 at rate log(2)/2, with
u at site 0 and y_i at site i+1. The entropy is bounded below by
 N*log(J(0)/I(0)) + log(659/675) - log(3/4)/2,
where J(c)=integral_{-1}^1 exp(-x^2/2+c*x) dx and J(0)>I(0).
The manuscript gives the analytic argument; it is not a Lean theorem.

Requires Python 3, mpmath and SymPy. Example:
  python3 tools/yang-mills/restricted_prior_entropy.py
The default run checks 65/95-digit precision and cutoffs 32/28. Quadrature
and stationarity residuals are diagnostics, not verified interval bounds.
"""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import time

import mpmath as mp
import sympy as sp


def interval_gaussian(a, c):
    """Log integral, mean and variance of exp(-a*x*x+c*x) on [-1,1]."""
    root = mp.sqrt(a)
    center = c / (2 * a)
    lo, hi = root * (-1 - center), root * (1 - center)
    if hi <= 0:
        difference = mp.erfc(-hi) - mp.erfc(-lo)
    elif lo >= 0:
        difference = mp.erfc(lo) - mp.erfc(hi)
    else:
        difference = 2 - mp.erfc(hi) - mp.erfc(-lo)
    factor = mp.sqrt(mp.pi) * difference
    log_z = c * c / (4 * a) + mp.log(factor / (2 * root))
    shift = (mp.exp(-lo * lo) - mp.exp(-hi * hi)) / factor
    mean = center + shift / root
    variance = (
        mp.mpf('0.5')
        + (lo * mp.exp(-lo * lo) - hi * mp.exp(-hi * hi)) / factor
        - shift**2
    ) / a
    return log_z, mean, variance


def coefficients(n):
    return [mp.power(2, -i - 2) for i in range(n)]


def minimum(n, p, t):
    a, force, tau = coefficients(n), 3 * p / 4, 1 - t
    u, y = force / tau, [mp.mpf(0)] * n
    tolerance = mp.power(10, -mp.mp.dps + 12)
    for iteration in range(50):
        moments = [interval_gaussian(1, ai * (p - u) + yi) for ai, yi in zip(a, y)]
        gu = tau * u - force + sum(ai * z[1] for ai, z in zip(a, moments))
        gy = [yi - z[1] for yi, z in zip(y, moments)]
        cross = [ai * z[2] for ai, z in zip(a, moments)]
        diagonal = [1 - z[2] for z in moments]
        schur = tau - sum(ai * ai * z[2] for ai, z in zip(a, moments))
        schur -= sum(c * c / d for c, d in zip(cross, diagonal))
        du = (gu - sum(c * g / d for c, g, d in zip(cross, gy, diagonal))) / schur
        dy = [(g - c * du) / d for c, g, d in zip(cross, gy, diagonal)]
        u -= du
        y = [yi - step for yi, step in zip(y, dy)]
        if max([abs(du)] + [abs(step) for step in dy]) < tolerance:
            break
    else:
        raise ArithmeticError('Marginal minimum did not converge')
    value = tau * u * u / 2 - force * u + sum(
        yi * yi / 2 - interval_gaussian(1, ai * (p - u) + yi)[0]
        for ai, yi in zip(a, y)
    )
    residual = max(
        [abs(tau * u - force + sum(
            ai * interval_gaussian(1, ai * (p - u) + yi)[1]
            for ai, yi in zip(a, y)
        ))]
        + [abs(yi - interval_gaussian(1, ai * (p - u) + yi)[1]) for ai, yi in zip(a, y)]
    )
    assert residual < mp.power(10, -mp.mp.dps + 20)
    return u, y, value, residual


def log_partition(n, p, t, radius):
    a, force, tau = coefficients(n), 3 * p / 4, 1 - t
    u = force / tau
    tolerance = mp.power(10, -mp.mp.dps + 12)
    for _ in range(40):
        moments = [interval_gaussian(mp.mpf('0.5'), ai * (p - u)) for ai in a]
        gradient = tau * u - force + sum(ai * z[1] for ai, z in zip(a, moments))
        hessian = tau - sum(ai * ai * z[2] for ai, z in zip(a, moments))
        step = gradient / hessian
        u -= step
        if abs(step) < tolerance:
            break
    else:
        raise ArithmeticError('Partition integrand center did not converge')

    def log_weight(v):
        return -tau * v * v / 2 + force * v + sum(
            interval_gaussian(mp.mpf('0.5'), ai * (p - v))[0] for ai in a
        )

    peak = log_weight(u)
    integral, error = mp.quad(
        lambda v: mp.exp(log_weight(u + v) - peak),
        [-radius, -8, -2, 0, 2, 8, radius], error=True,
    )
    # Marginal precision >= tau-sum a_i^2 >=2/3. About its true mode,
    # the omitted, peak-relative raw tail is <=2 exp(-radius^2/3)/(2radius/3).
    tail = 2 * mp.exp(-mp.mpf(2) / 3 * radius**2 / 2) / (mp.mpf(2) / 3 * radius)
    return n * mp.log(2 * mp.pi) / 2 + peak + mp.log(integral), error, tail


def exact_algebra_checks():
    """SymPy checks of the centered joint polynomial, separate from quadrature."""
    checked = []
    for n in [1, 2, 4]:
        u, p = sp.symbols('u p', real=True)
        y, z = sp.symbols(f'y:{n}', real=True), sp.symbols(f'z:{n}', real=True)
        a = [sp.Rational(1, 2 ** (i + 2)) for i in range(n)]
        force, a_sum = 3 * p / 4, sum(a)
        u0 = force - a_sum

        def joint(uu, yy, xx):
            return uu**2 / 2 - force * uu + sum(
                yy[i]**2 / 2 + xx[i]**2 - (a[i] * (p - uu) + yy[i]) * xx[i]
                for i in range(n)
            )

        lhs = joint(u0 + u, [1 + yi for yi in y], [1 - zi for zi in z])
        lhs -= joint(u0, [1] * n, [1] * n)
        rhs = u**2 / 2 + sum(yi**2 / 2 for yi in y) + sum(
            (a[i] * (p - u0) - 1) * z[i] + z[i]**2 + z[i] * y[i] - a[i] * z[i] * u
            for i in range(n)
        )
        assert sp.expand(lhs - rhs) == 0
        checked.append(n)
    assert 1 - sp.Rational(16, 675) == sp.Rational(659, 675)
    return checked


def numerical_checks():
    discrepancies = []
    for a in [mp.mpf('0.5'), mp.mpf(1)]:
        for c in [0, 1, 4, 16, 64]:
            log_z, mean, variance = interval_gaussian(a, mp.mpf(c))
            direct = mp.quad(lambda x: mp.exp(-a*x*x+c*x), [-1, 0, 1])
            discrepancies.append(abs(log_z - mp.log(direct)))
            reverse = interval_gaussian(a, -mp.mpf(c))
            discrepancies.extend([abs(log_z-reverse[0]), abs(mean+reverse[1]), abs(variance-reverse[2])])
            assert variance >= -mp.mpf('1e-40')
            assert variance <= 1/(2*a)+mp.mpf('1e-40')
    return max(discrepancies)


def run(n_values, digits, radius):
    mp.mp.dps = digits
    discrepancy = numerical_checks()
    delta = interval_gaussian(mp.mpf('0.5'), 0)[0] - interval_gaussian(1, 0)[0]
    rows = []
    for n in n_values:
        p = mp.power(2, n + 7)
        centers = [minimum(n, p, t) for t in [mp.mpf(0), mp.mpf('0.25')]]
        partitions = [log_partition(n, p, t, radius) for t in [mp.mpf(0), mp.mpf('0.25')]]
        centered = [z[0] + center[2] - (n+1)*mp.log(2*mp.pi)/2 for z, center in zip(partitions, centers)]
        bound = n*delta + mp.log(mp.mpf(659)/675) - mp.log(mp.mpf('0.75'))/2
        entropy = centered[1] - centered[0]
        assert entropy >= bound
        row = {
            'N': n, 'p': int(p), 'entropy': str(entropy),
            'analytic_lower_bound': str(bound),
            'initial_normalized_entropy': str(centered[0]),
            'final_normalized_entropy': str(centered[1]),
            'max_stationarity_residual': str(max(center[3] for center in centers)),
            'quadrature_error_report': str(max(z[1] for z in partitions)),
            'peak_relative_raw_tail_bound': str(max(z[2] for z in partitions)),
        }
        rows.append(row)
        print(json.dumps({'digits': digits, 'N': n, 'entropy': float(entropy), 'lower_bound': float(bound)}), flush=True)
    return {'digits': digits, 'radius': radius, 'delta_log_J_over_I': str(delta),
            'direct_integral_and_symmetry_residual': str(discrepancy), 'rows': rows}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path, default=Path(__file__).with_name('restricted_prior_entropy_results.json'))
    parser.add_argument('--orders', type=int, nargs='+', default=[1, 2, 4, 8, 12])
    args = parser.parse_args()
    if not args.orders or any(n < 1 for n in args.orders):
        parser.error('orders must be positive')
    start = time.monotonic()
    algebra = exact_algebra_checks()
    low, high = run(args.orders, 65, 32), run(args.orders, 95, 28)
    errors = [abs(mp.mpf(a['entropy'])-mp.mpf(b['entropy'])) for a, b in zip(low['rows'], high['rows'])]
    assert max(errors) < mp.mpf('1e-40')
    report = {
        'model': 'Quadratic hidden interval integrations with one current source coordinate; not SU2',
        'status': 'Analytic calibration with exact polynomial checks and arbitrary-precision diagnostics; not Lean or interval certification',
        'source': 't*u^2/2, t=1/4',
        'entropy': 'logZ_t-logZ_0+minH_t-minH_0',
        'current_hessian_bounds': '(5/24)I <= Hess H_t <= I for 0<=t<=1/4',
        'hessian_spatial_row': 'rate log(2)/2; row bound 2; site 0=u, site i+1=y_i',
        'analytic_entropy_lower_bound': 'N*log(J(0)/I(0))+log(659/675)-log(3/4)/2',
        'exact_symbolic_dimensions_checked': algebra,
        'runs': [low, high], 'max_precision_comparison_error': str(max(errors)),
        'error_scope': 'Quadrature errors are heuristic; the analytic raw tail envelope does not certify floating arithmetic or the numerically located center.',
        'versions': {'mpmath': mp.__version__, 'sympy': sp.__version__},
        'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        'elapsed_seconds': time.monotonic()-start,
    }
    args.output.write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps({'output': args.output.name, 'max_precision_comparison_error': str(max(errors)), 'elapsed_seconds': report['elapsed_seconds']}))


if __name__ == '__main__':
    main()
