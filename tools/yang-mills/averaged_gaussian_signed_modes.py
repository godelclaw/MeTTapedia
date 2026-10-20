#!/usr/bin/env python3
"""Verified sign brackets for a continued averaged Gaussian gauge factor.

The exact finite-depth diagonal recursion is formalized in
SU2WilsonAveragedPropagatorChain and SU2WilsonAveragedGaussianNoise. Here time
aliases are summed by the finite Chebyshev resolvent identity; every spatial
alias is retained. Angles are exact rational radians. Arb verifies opposite
signs at rational negative cos(time) endpoints at two precisions.

The Chebyshev continuation dictionary is an analytic argument outside Lean.
A separate floating calculation compares its unit-circle values with the
full four-dimensional alias sum. That numerical agreement is a diagnostic,
not an error certificate or a proof of the continuation identity.

The sign brackets establish zeros of the explicitly defined continued factor.
Under that dictionary they obstruct an all-positive-transfer-pole argument.
They do not establish negativity of the complete finite-torus determinant
ratio, a nonlinear counterexample, or rejection of the averaged kernel.

Requires python-flint and numpy. Run with --output to save the evidence.
"""

from pathlib import Path
import argparse
import hashlib
import itertools
import json
import platform
import time

import flint
from flint import arb, ctx, fmpq
import numpy as np

DEPTH = 3
ALPHA = 4
ANGLES = ((71, 100), (-42, 100), (119, 100))
BRACKETS = ((-7500, -6500), (-12000, -10500), (-80000, -65000))


def chebyshev_pair(x, side):
    """T_side(x), U_(side-1)(x), using integer polynomial recurrences."""
    t0, t1, u0, u1 = arb(1), x, arb(1), 2*x
    if side == 1:
        return x, arb(1)
    for _ in range(2, side + 1):
        t0, t1 = t1, 2*x*t1 - t0
    for _ in range(2, side):
        u0, u1 = u1, 2*x*u1 - u0
    return t1, u1


def certified_brackets(precision):
    ctx.prec = precision
    side = 2**DEPTH
    alpha = arb(ALPHA)
    angles = [arb(fmpq(a, b)) for a, b in ANGLES]
    coarse = [2 - 2*x.cos() for x in angles]
    terms = []
    weight_sum = arb(0)
    aliases = range(-side//2, side//2)
    for shifts in itertools.product(aliases, repeat=3):
        fine = [2 - 2*((k + 2*arb.pi()*r)/side).cos()
                for k, r in zip(angles, shifts)]
        assert all(x > 0 for x in fine)
        mass = sum(fine, arb(0))
        weights = [v/(side**2*f) for v, f in zip(coarse, fine)]
        weight = weights[0]*weights[1]*weights[2]
        cheb_t, cheb_u = chebyshev_pair(1 + mass/2, side)
        assert cheb_t > 1 and cheb_u > 0
        terms.append((weight, weights, mass, cheb_t, cheb_u))
        weight_sum += weight
    assert weight_sum.contains(1), str(weight_sum)

    def factor(cosine):
        cosine = arb(cosine)
        lam = 2 - 2*cosine
        bare = [arb(0) for _ in range(4)]
        for weight, weights, mass, cheb_t, cheb_u in terms:
            resolvent = side*cheb_u/(2*(cheb_t - cosine))
            bare[0] += weight*(
                1/mass - lam*((side**2-1)/(6*mass*side**2)
                              + 1/(mass**2*side**2))
                + lam**2*resolvent/(mass**2*side**4))/side**2
            other = weight*(1/mass - lam*resolvent/(mass*side**2))/side**2
            for mu in range(3):
                bare[mu+1] += other*weights[mu]
        cosines = [cosine] + [k.cos() for k in angles]
        noise = [(4*(2+x)/9*(1-arb(4)**(-DEPTH))
                  + 16*(1-x)/45*(1-arb(16)**(-DEPTH)))/alpha
                 for x in cosines]
        diagonal = [v+n for v, n in zip(bare, noise)]
        gradient_squared = [lam] + coarse
        total = arb(0)
        for mu in range(4):
            term = gradient_squared[mu]
            for nu in range(4):
                if mu != nu:
                    term *= diagonal[nu]
            total += term
        return total

    rows = []
    for lower, upper in BRACKETS:
        left, right = factor(lower), factor(upper)
        assert ((left > 0 and right < 0) or (left < 0 and right > 0)), (
            lower, upper, str(left), str(right))
        rows.append({
            "precision_bits": precision,
            "cos_time_bracket": [lower, upper],
            "factor_at_lower": left.str(70),
            "factor_at_upper": right.str(70),
            "spatial_weight_sum": weight_sum.str(70),
        })
    return rows


def direct_alias_comparison():
    """Floating cross-check only; no rigorous error bound is inferred."""
    side = 2**DEPTH
    angles = np.array([a/b for a, b in ANGLES])
    aliases = range(-side//2, side//2)
    shifts = np.array(list(itertools.product(aliases, repeat=3)), dtype=float)
    shifted = angles + 2*np.pi*shifts
    weights = (np.sinc(shifted/(2*np.pi)) /
               np.sinc(shifted/(2*np.pi*side)))**2
    weight = weights.prod(axis=1)
    mass = (2 - 2*np.cos(shifted/side)).sum(axis=1)
    fine_shifts = np.array(list(itertools.product(aliases, repeat=4)), dtype=float)
    rows = []
    for time_angle in (0.179, 1.234):
        cosine = np.cos(time_angle)
        lam = 2 - 2*cosine
        hyperbolic_mass = np.arccosh(1 + mass/2)
        v = side*hyperbolic_mass
        resolvent = (side*np.tanh(v)/(2*np.sinh(hyperbolic_mass)) /
                     (1 - cosine/np.cosh(v)))
        continued = np.empty(4)
        continued[0] = (weight*(
            1/mass - lam*((side**2-1)/(6*mass*side**2)
                          + 1/(mass**2*side**2))
            + lam**2*resolvent/(mass**2*side**4))).sum()/side**2
        continued[1:] = (weight[:, None]*weights*(
            1/mass-lam*resolvent/(mass*side**2))[:, None]).sum(axis=0)/side**2
        momentum = np.r_[time_angle, angles]
        full_shifted = momentum + 2*np.pi*fine_shifts
        full_weights = (np.sinc(full_shifted/(2*np.pi)) /
                        np.sinc(full_shifted/(2*np.pi*side)))**2
        laplacian = (2 - 2*np.cos(full_shifted/side)).sum(axis=1)
        direct = ((full_weights.prod(axis=1)/laplacian)[:, None] *
                  full_weights).sum(axis=0)/side**2
        # The identical, exactly known added noise cancels in this comparison.
        error = float(np.max(abs(continued-direct)))
        assert error < 1e-11, error
        rows.append({"time_angle_radians": time_angle,
                     "maximum_absolute_bare_diagonal_difference": error})
    return rows


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    start = time.monotonic()
    comparison = direct_alias_comparison()
    rows = [row for bits in (128, 192) for row in certified_brackets(bits)]
    result = {
        "scope": __doc__,
        "depth": DEPTH,
        "alpha": ALPHA,
        "transverse_angles_radians": [f"{a}/{b}" for a, b in ANGLES],
        "spatial_alias_count": (2**DEPTH)**3,
        "factor_definition": "sum_mu lambda_mu * product_(nu != mu) D_nu",
        "direct_alias_comparison_scope": "floating diagnostic, not a certified error bound",
        "direct_alias_comparison": comparison,
        "certified_endpoint_signs": rows,
        "source_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        "python": platform.python_version(),
        "python_flint": flint.__version__,
        "numpy": np.__version__,
        "elapsed_seconds": time.monotonic()-start,
    }
    payload = json.dumps(result, indent=2) + "\n"
    if args.output:
        args.output.write_text(payload)
    print(payload, end="")


if __name__ == "__main__":
    main()
