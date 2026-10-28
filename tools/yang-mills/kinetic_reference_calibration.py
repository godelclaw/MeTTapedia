"""Finite-torus kinetic-reference and regional-cutoff calibrations.

This is exact symbolic algebra and Arb interval arithmetic, outside Lean.
The Fourier/Cartan interpretation is analytic. No nonlinear Haar limit,
normalized-law source bound, or instability of the averaged block follows.

Run with Python, SymPy and python-flint. The output records the source hash
and strict scalar enclosures at two precisions.
"""

import argparse
import hashlib
import json
from pathlib import Path

import sympy as sp
from flint import arb, ctx


def reference_calibration():
    s = sp.symbols("s", positive=True)
    # One-axis transverse covariance after one soft elimination, alpha=4.
    # Here s=sin(k/4)^2; the coarse Maxwell eigenvalue is 16s(1-s).
    covariance = sp.Rational(1, 4) + ((1 - s) / s + s / (1 - s)) / 16
    coefficient = sp.factor(1 / (16 * s * (1 - s) * covariance))
    assert sp.simplify(coefficient - 1 / (1 + 2 * s * (1 - s))) == 0
    for grid_sine in (sp.Rational(1, 4), sp.Rational(3, 4)):
        assert coefficient.subs(s, grid_sine) == sp.Rational(8, 11)
    shifted_sine = (2 - sp.sqrt(3)) / 4
    assert sp.simplify(coefficient.subs(s, shifted_sine) - sp.Rational(8, 9)) == 0

    reserve = sp.Rational(1, 557568)
    a = sp.sqrt(1 - reserve)
    b = sp.sqrt(sp.Rational(8, 11) - reserve)
    # At side 3, shortest coordinate displacements are 0,+1,-1.
    # Summing the other coordinates selects zero momentum there.
    kernel_zero, kernel_one = (a + 2 * b) / 3, (a - b) / 3
    # Charged adjoint phase pi/3: 2cos(pi/3)=1.
    interpolated = sp.simplify(kernel_zero + kernel_one)
    assert sp.simplify(interpolated - (2 * a + b) / 3) == 0

    intervals = []
    for bits in (192, 256):
        ctx.prec = bits
        lam = arb(1) / 557568
        reference = lam + ((2 * (1 - lam).sqrt() + (arb(8) / 11 - lam).sqrt()) / 3) ** 2
        matched = arb(8) / 9
        difference = reference - matched
        assert difference > arb(1) / 100
        intervals.append({
            "bits": bits,
            "reference_coefficient": str(reference),
            "matched_coefficient": str(matched),
            "difference": str(difference),
            "certified_difference_gt": "1/100",
        })
    return {
        "lattice_side": 3,
        "eliminations": 1,
        "alpha": 4,
        "plane": [0, 1],
        "coarse_flat_link_angle": "pi/6 in direction0; other links1",
        "charged_phase": "pi/3",
        "probe": "constant direction1 charged color; zero momentum",
        "one_axis_coefficient": str(coefficient),
        "one_axis_momentum_form": "4/(5-cos(k))",
        "identity_grid_coefficients": ["1", "8/11", "8/11"],
        "factor_interpolation": str(interpolated),
        "exact_shifted_coefficient": "8/9",
        "interval_checks": intervals,
        "interpretation": (
            "The finite identity-sampled factor with shortest transports has a "
            "leading quadratic winding mismatch. Retain its kinetic correction; "
            "do not give its whole Hessian a beta-small remainder budget. "
            "The torus/Cartan dictionary used here is analytic, not a new Lean theorem."
        ),
    }


def cutoff_calibration():
    x = sp.symbols("x", real=True)
    polynomial = 1 - 126 * x**5 + 420 * x**6 - 540 * x**7 + 315 * x**8 - 70 * x**9
    derivative = sp.factor(sp.diff(polynomial, x))
    assert derivative == -630 * x**4 * (x - 1) ** 4
    assert polynomial.subs(x, 0) == 1 and polynomial.subs(x, 1) == 0
    bounds = []
    for order in range(5):
        response = sp.Poly(sp.diff(polynomial, x, order), x)
        if order:
            assert response.eval(0) == 0 and response.eval(1) == 0
        bounds.append({
            "order": order,
            "coefficient_l1_bound": int(sum(abs(v) for v in response.all_coeffs())),
        })
    return {
        "transition_polynomial": str(polynomial),
        "derivative": str(derivative),
        "endpoint_jets_through4_zero": True,
        "bounds_on_unit_interval": bounds,
        "status": "Exact symbolic identities; no formal C4 gluing theorem asserted.",
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path,
                        default=Path(__file__).with_name("kinetic_reference_calibration_results.json"))
    args = parser.parse_args()
    result = {
        "scope": "Exact symbolic and interval calculations, outside Lean; see module documentation.",
        "reference": reference_calibration(),
        "c4_cutoff": cutoff_calibration(),
        "source_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
    }
    args.output.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({"intervals": result["reference"]["interval_checks"],
                      "cutoff_bounds": result["c4_cutoff"]["bounds_on_unit_interval"],
                      "status": "All exact symbolic and Arb checks passed; outside Lean."}, indent=2))


if __name__ == "__main__":
    main()
