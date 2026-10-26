#!/usr/bin/env python3
"""Interval check of flat-holonomy dependence of a local Gaussian source.

The retained torus has side three. Its direction-zero links are exp(i*pi/6),
the other links are one, and every plaquette is flat. The comparison field
is identity. The conditional Gaussian is the actual one-step alpha=4 tangent
of the sixteen-path SU(2) kernel, with all forty-nine rooted free variables.

The source is 1/144 times the quadratic Wilson action on the specified local
plaquette set. The neutral colour cancels in the comparison. The two charged
real colours contribute one complex determinant, without an extra half.
Every phase has an exact rational multiple of pi as input. Arb/Acb enclosures
certify nonsingularity of the Gram conditional matrices, positivity of the
source tilt and a nonzero log-factor difference. No physical modes are deleted.

This checks a finite Gaussian coefficient outside Lean. It does not prove a
nonlinear Haar source limit or a volume/depth-uniform estimate. In particular,
it tests a proposed normalization, not stability of the nonlinear block.

Requires python-flint. Reproduce both precision checks with:
  python3 averaged_gaussian_source.py --output averaged_gaussian_source_results.json
"""

from fractions import Fraction
from pathlib import Path
import argparse
import hashlib
import importlib.util
import itertools
import json
import platform
import time

import flint
from flint import acb_mat, arb, ctx


BASE = Path(__file__).parent
INPUT = BASE / "averaged_gaussian_diagnostic.py"
SPEC = importlib.util.spec_from_file_location("averaged_source_reference", INPUT)
REFERENCE = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(REFERENCE)


def plaquettes():
    """Enumerate a finite direction-zero source patch, without multiplicity."""
    result = set()
    for bit in REFERENCE.bits:
        for extra in (0, 1):
            point = list(bit)
            point[0] += extra
            root = [2 * (x // 2) for x in point]
            parity = [x % 2 for x in point]
            for nu in (1, 2, 3):
                if parity[nu]:
                    origin = [root[i] + (parity[i] if i < nu else 0)
                              for i in range(4)]
                    result.add((tuple(origin), 0, nu))
    return sorted(result)


PATCH = plaquettes()
assert len(PATCH) == 21


def edge_row(site, direction, momentum):
    edge = 4 * REFERENCE.index[tuple(x % 2 for x in site)] + direction
    row = acb_mat(1, 49)
    if edge in REFERENCE.fi:
        row[0, REFERENCE.fi[edge]] = REFERENCE.phase(
            sum(p * (x // 2) for p, x in zip(momentum, site)))
    return row


def source_rows(momentum, angle):
    phases = [REFERENCE.phase(2 * x) for x in angle]
    result = acb_mat(len(PATCH), 49)
    for k, (site, mu, nu) in enumerate(PATCH):
        shifted_mu, shifted_nu = list(site), list(site)
        shifted_mu[mu] += 1
        shifted_nu[nu] += 1
        row = (edge_row(site, mu, momentum)
               + phases[mu] * edge_row(shifted_mu, nu, momentum)
               - phases[nu] * edge_row(shifted_nu, mu, momentum)
               - edge_row(site, nu, momentum))
        for j in range(49):
            result[k, j] = row[0, j]
    return result


def charged_log_factor(theta):
    side = 3
    covariance = acb_mat(len(PATCH), len(PATCH))
    conditional_count = 0
    for indices in itertools.product(range(side), repeat=4):
        momentum = tuple(Fraction(2 * i, side) for i in indices)
        angle = (theta / (2 * side), Fraction(0), Fraction(0), Fraction(0))
        kinetic, block = REFERENCE.cell_operators(momentum, angle)
        # Both terms are Gram forms. A nonzero determinant therefore gives
        # positive definiteness of the exact Hermitian conditional precision.
        precision = kinetic + 4 * (REFERENCE.adj(block) * block)
        determinant = precision.det()
        assert determinant.real > 1 and determinant.imag.contains(0)
        conditional_count += 1
        rows = source_rows(momentum, angle)
        covariance += (rows * precision.solve(REFERENCE.adj(rows),
                                               algorithm="precond")) / side**4
    tilt = REFERENCE.eye(len(PATCH)) - covariance / 144
    for k in range(1, len(PATCH) + 1):
        leading = acb_mat([[tilt[i, j] for j in range(k)] for i in range(k)])
        determinant = leading.det()
        assert (determinant.real > arb(REFERENCE.exact(Fraction(9, 10)))
                and determinant.imag.contains(0))
    return -tilt.det().real.log(), {
        "conditional_matrices_checked": conditional_count,
        "every_conditional_determinant_gt": "1",
        "source_tilt_leading_minors_checked": len(PATCH),
        "every_source_tilt_leading_minor_gt": "9/10",
    }


def check_precision(bits):
    ctx.prec = bits
    start = time.monotonic()
    identity, check0 = charged_log_factor(Fraction(0))
    noncentral, checkh = charged_log_factor(Fraction(1, 2))
    difference = noncentral - identity
    lower, upper = Fraction(11, 10**6), Fraction(12, 10**6)
    assert arb(REFERENCE.exact(lower)) < difference < arb(REFERENCE.exact(upper))
    return {
        "precision_bits": bits,
        "identity_charged_log_factor": str(identity),
        "noncentral_charged_log_factor": str(noncentral),
        "difference": str(difference),
        "checked_rational_bracket": [str(lower), str(upper)],
        "identity_positivity_checks": check0,
        "noncentral_positivity_checks": checkh,
        "seconds": time.monotonic() - start,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bits", type=int, nargs="+", default=[192, 256])
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    records = []
    for bits in args.bits:
        assert bits >= 128
        record = check_precision(bits)
        records.append(record)
        print(json.dumps(record), flush=True)
    data = {
        "scope": "Finite Gaussian source-normalization interval calculation; outside Lean.",
        "side": 3,
        "depth": 1,
        "alpha": "4",
        "source_strength": "1/144",
        "global_holonomy_angle_over_pi": "1/2",
        "coarse_direction_zero_link_angle_over_pi": "1/6",
        "source_plaquettes": PATCH,
        "colours": "Neutral cancels; two charged real colours give one complex logdet.",
        "versions": {"python": platform.python_version(),
                     "python_flint": flint.__version__},
        "script_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        "reference_script_sha256": hashlib.sha256(INPUT.read_bytes()).hexdigest(),
        "checks": records,
        "interpretation": "Identity-only normalization leaves a nonzero beta-independent Gaussian source term. Retain the holonomy-dependent normalization/reference interaction.",
        "limitations": "No nonlinear Haar-integral limit, uniform volume/depth theorem, generated-law reserve or running coupling is certified.",
    }
    args.output.write_text(json.dumps(data, indent=2) + "\n")


if __name__ == "__main__":
    main()
