#!/usr/bin/env python3
"""Two adjacent Wilson links with all other links fixed to the identity.

On a four-dimensional torus of side at least three, two parallel links
bounding a plaquette have joint action
  E(v,w) = 5 psi(v) + 5 psi(w) + psi(v*w^{-1}), psi(u)=1-scalar(u).
The selected source is F=psi(v*w^{-1}). Integrating v with probability
SU(2) Haar measure reduces Z_beta(t)=integral exp(-beta*(E-t*F))
to one angular integral. No small-chart cutoff enters the definition.

The exact radial identity is r(s)=exp(-s)*2*I_1(s)/s, r(0)=1
(NIST DLMF 10.32.2, nu=1). Computation uses y=sqrt(beta)*theta
and beta^3*Z to resolve the concentration at large beta. This is a
finite-cell calibration, not a generated averaged-kernel estimate.

The Gaussian prediction log(Z(t)/Z(0)) -> (3/2)*log(7/(7-2*t))
comes from the per-colour precision with eigenvalues 5 and 7-2*t.
The program checks the symbolic determinant, compares 50/80-digit
quadrature and two cutoffs, and cross-checks an independent two-angle
quadrature. None of these numerical tests is an interval certificate.

Requires mpmath, numpy, scipy and sympy. Run from the repository root:
  python3 tools/yang-mills/wilson_two_link_source.py
"""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import time

import mpmath as mp
import numpy as np
from scipy.special import roots_legendre
import sympy as sp


def radial(s):
    return mp.mpf(1) if not s else 2 * mp.exp(-s) * mp.besseli(1, s) / s


def scaled_partition(beta, t, cutoff):
    """Return beta^3 Z, quadrature estimate, and analytic tail envelope.

    R<=6-t and 1-cos(theta)>=2 theta^2/pi^2 imply beta*(11-t-5*cos(theta)-R)>=
    10 y^2/pi^2 after the first Haar integral. Also sin(theta)^2<=
    y^2/beta and r<=1. Thus the omitted scaled integral is at most
    (2/pi)*beta^(3/2)*integral_cutoff^infty y^2 exp(-10 y^2/pi^2) dy.
    This envelope is derived analytically; its printed value is rounded.
    """
    beta, t = mp.mpf(beta), mp.mpf(t)
    assert beta > 0 and 0 <= t <= mp.mpf('0.25')
    end = min(mp.mpf(cutoff), mp.pi * mp.sqrt(beta))

    def f(y):
        theta = y / mp.sqrt(beta)
        x = mp.cos(theta)
        length = mp.sqrt(25 + (1-t)**2 + 10*(1-t)*x)
        cost = 11-t-5*x-length
        return (2/mp.pi)*beta**mp.mpf('2.5') * mp.sin(theta)**2 * mp.exp(-beta*cost) * radial(beta*length)

    breaks = sorted(set([mp.mpf(0), end] + [mp.mpf(x) for x in [1, 2, 4, 8, 12, 16] if x < end]))
    z, err = mp.quad(f, breaks, error=True)
    a = 10/mp.pi**2
    tail = mp.mpf(0) if end == mp.pi*mp.sqrt(beta) else (
        (2/mp.pi)*beta**mp.mpf('1.5') * (
            end*mp.exp(-a*end**2)/(2*a)
            + mp.sqrt(mp.pi)*mp.erfc(mp.sqrt(a)*end)/(4*a**mp.mpf('1.5'))))
    assert z > 0
    return z, err, tail


def direct_two_angle(beta, t, order):
    """Independent Haar-angle integral; relative S^2 angle integrated exactly."""
    nodes, weights = roots_legendre(order)
    theta, weight = (nodes+1)*np.pi/2, weights*np.pi/2
    x, sx = np.cos(theta), np.sin(theta)
    c = beta*(1-t)*sx[:, None]*sx[None, :]
    base = beta*(5*(1-x[:, None])+5*(1-x[None, :])+(1-t)*(1-x[:, None]*x[None, :]))
    angular = np.exp(-base+c)*(-np.expm1(-2*c))/(2*c)
    w = (2/np.pi)*weight*sx*sx
    return float(w @ angular @ w)


def run(digits, cutoff, betas):
    mp.mp.dps = digits
    t = mp.mpf(1)/4
    rows = []
    for beta in betas:
        z0, e0, tail0 = scaled_partition(beta, 0, cutoff)
        zt, et, tailt = scaled_partition(beta, t, cutoff)
        value = mp.log(zt/z0)
        prediction = mp.mpf('1.5')*mp.log(7/(7-2*t))
        rows.append({
            'beta': beta, 'source_t': '0.25',
            'log_partition_ratio': mp.nstr(value, digits-5),
            'gaussian_prediction': mp.nstr(prediction, digits-5),
            'difference_from_prediction': mp.nstr(value-prediction, digits-5),
            'scaled_partition_0': mp.nstr(z0, digits-5),
            'scaled_partition_t': mp.nstr(zt, digits-5),
            'relative_quadrature_estimate': mp.nstr(e0/z0+et/zt, 8),
            'relative_tail_envelope': mp.nstr(tail0/z0+tailt/zt, 8),
        })
    return {'digits': digits, 'cutoff': cutoff, 'rows': rows}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path, default=Path(__file__).with_name('wilson_two_link_source_results.json'))
    args = parser.parse_args()
    start = time.monotonic()
    t = sp.symbols('t', real=True)
    precision = sp.Matrix([[6-t, -(1-t)], [-(1-t), 6-t]])
    assert sp.expand(precision.det()-5*(7-2*t)) == 0
    runs = [run(50, 16, [1, 4, 16, 64, 256, 1024, 65536]),
            run(80, 20, [1, 4, 16, 64, 256, 1024, 65536])]
    discrepancies = [abs(mp.mpf(a['log_partition_ratio'])-mp.mpf(b['log_partition_ratio']))
                     for a, b in zip(runs[0]['rows'], runs[1]['rows'])]
    assert max(discrepancies) < mp.mpf('1e-40')
    checks = []
    for beta in [0.5, 2, 8]:
        z, _, _ = scaled_partition(beta, mp.mpf('0.25'), 20)
        z = float(z/mp.mpf(beta)**3)
        direct = [direct_two_angle(beta, 0.25, n) for n in [64, 96]]
        error = max(abs(d/z-1) for d in direct)
        assert error < 1e-11
        checks.append({'beta': beta, 'relative_discrepancy': error, 'orders': [64, 96]})
    result = {
        'model': 'Original 4D Wilson two-link conditional; identity retained links; probability Haar',
        'status': 'Numerical calibration, not a Lean theorem or interval certificate',
        'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        'precision_eigenvalues': ['5', '7-2*t'], 'runs': runs,
        'max_precision_cutoff_discrepancy': mp.nstr(max(discrepancies), 15),
        'independent_two_angle_checks': checks,
        'elapsed_seconds': time.monotonic()-start,
    }
    args.output.write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps({k: result[k] for k in ['status', 'max_precision_cutoff_discrepancy', 'elapsed_seconds']}))


if __name__ == '__main__':
    main()
