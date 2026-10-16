#!/usr/bin/env python3
"""Exact fixtures for the CIV weak time equation and partial diffusion.

Source: Constantin--Ignatova--Vicol, arXiv:2609.20803v2, Lemma 3.3.
The affine solution is a local, unbounded scalar fixture. The moving
step is a bounded distributional solution on finite time intervals.
Neither fixture is a Navier--Stokes evolution. The explicit compact C1
kernel is used for algebra; the Lean results use smooth compact kernels.
"""

import argparse
import hashlib
import json
from pathlib import Path

import sympy as s


def run():
    checks = []

    def zero(expr, name):
        residual = s.simplify(expr)
        if residual != 0:
            raise AssertionError((name, residual))
        checks.append(name)

    def nonzero(expr, name):
        residual = s.simplify(expr)
        if residual == 0 or residual.equals(0) is not False:
            raise AssertionError((name, residual))
        checks.append(name)

    x, z, t, c, w = s.symbols("x z t c w", real=True)
    a, eps = s.symbols("a epsilon", positive=True)
    rho = s.Rational(15, 16) * (1 - w**2)**2
    zero(s.integrate(rho, (w, -1, 1)) - 1, "kernel unit mass")
    zero(s.integrate(w * rho, (w, -1, 1)), "kernel first moment")
    zero(s.integrate(w**2 * rho, (w, -1, 1)) - s.Rational(1, 7),
         "kernel second moment")

    # Actual solution of q_t + a*x*q_x = q_xx; a > 0.
    q = s.exp(-2*a*t) * x**2 + (1 - s.exp(-2*a*t)) / a
    zero(s.diff(q, t) + a*x*s.diff(q, x) - s.diff(q, x, 2),
         "affine actual scalar PDE")
    shifted = q.subs(x, x - eps*w)
    qe = s.integrate(shifted * rho, (w, -1, 1))
    transport = s.integrate(
        (a*x*s.diff(q, x)).subs(x, x - eps*w) * rho, (w, -1, 1))
    weak_raw = s.integrate(
        shifted * a*(x - eps*w) * s.diff(rho, w) / eps, (w, -1, 1))
    weak_complete = weak_raw - a*qe
    zero(weak_complete - transport, "complete weak transport equals actual transport")
    zero(weak_raw - transport - a*qe, "omitting divergence adds a*q_epsilon")
    nonzero(weak_raw - transport, "omitted divergence is a nonzero error")
    commutator = a*x*s.diff(qe, x) - weak_complete
    zero(commutator + 2*a*s.exp(-2*a*t)*eps**2/7,
         "complete affine commutator")
    zero(s.diff(qe, t) - s.diff(qe, x, 2) + weak_complete,
         "smoothed weak time equation sign")
    zero(s.diff(qe, t) + a*x*s.diff(qe, x) - s.diff(qe, x, 2) - commutator,
         "smoothed commutator equation sign")

    # A compact C1 product test also checks the adjoint divergence sign.
    # Endpoint values and first derivatives vanish, so integration by parts
    # through second order has no boundary term.
    temporal = t**2 * (1-t)**2
    spatial = (1-x**2)**2
    phi = temporal * spatial
    adjoint = s.diff(phi, t) + x*s.diff(phi, x) + phi + s.diff(phi, x, 2)
    product_pairing = s.integrate(
        s.integrate(s.expand(q.subs(a, 1)*adjoint), (x, -1, 1)), (t, 0, 1))
    zero(product_pairing, "compact product test has zero weak PDE pairing")

    # q=exp(-t)*cos(x)*H(z-c*t), with diffusion only in x. Smoothing
    # in z replaces H by this primitive inside the strip, and by 0/1
    # outside. Full product convolution adds a constant cosine multiplier.
    primitive = s.integrate(rho, (w, -1, w))
    zero(primitive.subs(w, -1), "moving step left value")
    zero(primitive.subs(w, 1) - 1, "moving step right value")
    for side in (-1, 1):
        zero(s.diff(primitive, w).subs(w, side),
             f"moving step first derivative at {side}")
        zero(s.diff(primitive, w, 2).subs(w, side),
             f"moving step second derivative at {side}")
    qs = s.exp(-t) * s.cos(x) * primitive.subs(w, (z-c*t)/eps)
    zero(s.diff(qs, t) + c*s.diff(qs, z) - s.diff(qs, x, 2),
         "moving step solves the partially diffusive equation")
    zero(s.diff(qs, x, 2) + qs, "partial diffusion retains only x derivatives")
    nonzero(s.diff(qs, z, 2), "adding z diffusion would change the equation")

    return {
        "source": "https://arxiv.org/abs/2609.20803v2",
        "checks": checks,
        "passed": len(checks),
        "kernel": "rho(w)=15/16*(1-w^2)^2 on [-1,1], zero elsewhere; C1",
        "affine_solution": "q(t,x)=exp(-2*a*t)*x^2+(1-exp(-2*a*t))/a; a>0",
        "affine_commutator": str(s.simplify(commutator)),
        "moving_step": "q(t,x,z)=exp(-t)*cos(x)*H(z-c*t); diffusion in x only",
        "scope": "exact scalar PDE fixtures; not Lean certification, NS histories or weak comparison",
        "source_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    payload = json.dumps(run(), indent=2) + "\n"
    if args.output:
        args.output.write_text(payload)
    print(payload, end="")
