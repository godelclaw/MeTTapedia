#!/usr/bin/env python3
"""One-link Wilson boundary calibration with its regional partition price.

This is the side-eight four-dimensional SU(2) Wilson law, without an
averaged-kernel factor. All links except (0,0) are frozen in a period-four
Cartan profile. The exact conditional law and bounds are proved separately
in WilsonActivityBoundary.lean. Floating-point quadrature here is a
diagnostic, not an interval certificate or a generated-law theorem.

Requires numpy and scipy. Run with --output to save the reproducible report.
"""

import argparse
import hashlib
import importlib.util
import itertools
import json
from pathlib import Path

import numpy as np
import scipy
from numpy.polynomial.legendre import leggauss
from scipy.integrate import quad


BASE = Path(__file__).resolve().parent


def load_quaternions():
    spec = importlib.util.spec_from_file_location(
        "averaged_nonlinear_diagnostic", BASE / "averaged_nonlinear_diagnostic.py")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    module.anp = np
    return module


def cutoff(t):
    """Stable factored form of the actual degree-nine C4 cutoff."""
    t = np.clip(t, 0, 1)
    return (1-t)**5 * (1+5*t+15*t*t+35*t**3+70*t**4)


def radial_integral(kappa, zmax):
    """Haar radial integral after chi=z/sqrt(kappa), omitting common factors."""
    def integrand(z):
        chi = z / np.sqrt(kappa)
        return np.exp(-2*kappa*np.sin(chi/2)**2) * kappa*np.sin(chi)**2
    return quad(integrand, 0, min(zmax, np.pi*np.sqrt(kappa)),
                epsabs=1e-12, epsrel=1e-12, limit=300)


def bad_moment(kappa, center_angle, boundary_angle, theta, nodes, zmax):
    """Exact radial/angular reduction, numerically integrated about the kernel center."""
    u, w = leggauss(nodes)
    delta = boundary_angle-center_angle

    def integrand(z):
        chi = z / np.sqrt(kappa)
        # Both chord formulas avoid subtracting nearly equal unit scalars.
        chord_selected_sq = 2*(2*np.sin(delta/2)**2
                              + np.cos(delta)*2*np.sin(chi/2)**2
                              - np.sin(chi)*np.sin(delta)*u)
        chord_identity_sq = 2*(2*np.sin(center_angle/2)**2
                              + np.cos(center_angle)*2*np.sin(chi/2)**2
                              + np.sin(chi)*np.sin(center_angle)*u)
        good_selected = cutoff((4*chord_selected_sq-theta**2)/(3*theta**2))
        good_identity = cutoff((4*chord_identity_sq-theta**2)/(3*theta**2))
        radial = np.exp(-2*kappa*np.sin(chi/2)**2) * kappa*np.sin(chi)**2
        return radial * float(w @ (1-good_selected*good_identity**2)/2)

    denominator, e0 = radial_integral(kappa, zmax)
    numerator, e1 = quad(integrand, 0, min(zmax, np.pi*np.sqrt(kappa)),
                         epsabs=1e-12, epsrel=1e-12, limit=300)
    value = numerator/denominator
    return value, (e1+abs(value)*e0)/denominator


def run(beta, p, module, source_rate=0.25):
    theta = p/np.sqrt(beta)
    assert 0 < theta <= 1
    defect = 49*theta*theta/128
    cr, sr = 1-defect, np.sqrt(defect*(2-defect))
    r = np.array([cr, sr, 0, 0])
    angle = np.arctan2(sr, cr)
    side = 8
    field = np.zeros((side,)*4+(4, 4))
    field[..., 0] = 1
    for x in itertools.product(range(side), repeat=4):
        if x[1] % 4 == 1:
            field[x+(0,)] = r
        if x[1] % 4 == 3:
            field[x+(0,)] = module.quaternion_star(r)
    baseline = float(module.quaternion_action(field, 4))
    stiffness = 4+2*cr
    residuals = []
    rng = np.random.default_rng(468319)
    for _ in range(12):
        v = rng.normal(size=4)
        v /= np.linalg.norm(v)
        updated = field.copy()
        updated[0, 0, 0, 0, 0] = v
        residuals.append(abs(float(module.quaternion_action(updated, 4))
                             - baseline-stiffness*(1-v[0])))

    kappa = beta*stiffness
    coarse = bad_moment(kappa, 0, angle, theta, 64, 28)
    fine = bad_moment(kappa, 0, angle, theta, 128, 28)
    short = bad_moment(kappa, 0, angle, theta, 128, 24)
    radial, _ = radial_integral(kappa, 28)
    reference_radial, _ = radial_integral(6*beta, 28)
    log_reference_ratio = (-2*beta*defect-1.5*np.log(stiffness/6)
                           + np.log(radial/reference_radial))

    # The source changes a linear quaternion weight to another such weight.
    # A rotation gives its exact partition ratio. The rationalized difference
    # avoids cancellation between terms of size beta when theta is tiny.
    t_beta = source_rate*beta
    shifted_kappa = np.hypot(kappa-t_beta*cr, t_beta*sr)
    shifted_radial, _ = radial_integral(shifted_kappa, 28)
    delta = 2*kappa*t_beta*defect/(shifted_kappa+kappa-t_beta)
    log_source = (delta-1.5*np.log(shifted_kappa/kappa)
                  + np.log(shifted_radial/radial))
    shifted_angle = np.arctan2(-t_beta*sr, kappa-t_beta*cr)
    tilted_bad, tilted_error = bad_moment(
        shifted_kappa, shifted_angle, angle, theta, 128, 28)
    tilted_coarse, _ = bad_moment(
        shifted_kappa, shifted_angle, angle, theta, 64, 28)
    tilted_short, _ = bad_moment(
        shifted_kappa, shifted_angle, angle, theta, 128, 24)
    log_paid = log_reference_ratio+log_source+np.log(tilted_bad)
    assert max(residuals) < 1e-9
    assert log_paid <= 2-49*p*p/256+1e-8
    if p >= 64:
        assert fine[0] >= 0.25
        assert log_source >= source_rate*p*p/4-np.log(2)

    return dict(
        beta=beta, p=p, theta=theta, side=side, source_rate=source_rate,
        boundary_max_chord=7*theta/8, kernel_precision=kappa,
        conditional_bad_cell=fine[0],
        conditional_center_bad=1-float(cutoff(11/16)),
        quadrature_absolute_error_estimate=fine[1],
        angular_refinement_difference=abs(fine[0]-coarse[0]),
        radial_cutoff_24_to_28_difference=abs(fine[0]-short[0]),
        tilted_quadrature_absolute_error_estimate=tilted_error,
        tilted_angular_refinement_difference=abs(tilted_bad-tilted_coarse),
        tilted_radial_cutoff_24_to_28_difference=abs(tilted_bad-tilted_short),
        Wilson_total_action_residual=max(residuals),
        log_reference_partition_ratio=log_reference_ratio,
        log_conditional_source=log_source,
        log_paid_source_bad=log_paid,
        proved_bad_lower_applies=bool(p >= 64),
        proved_bad_lower=0.25 if p >= 64 else None,
        proved_log_source_lower=source_rate*p*p/4-np.log(2) if p >= 64 else None,
        proved_log_paid_source_bad_upper=2-49*p*p/256,
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    module = load_quaternions()
    rows = [run(1e8, p, module) for p in (16, 32, 64, 128)]
    rows += [run(beta, 128*(1+np.log(beta))**2, module)
             for beta in (1e12, 1e16, 1e20)]
    result = dict(
        scope="Original side-eight 4D SU2 Wilson one-link regional conditional; no averaged kernel, generated-law estimate or connected-activity counterexample.",
        normalization="The exact incident six-plaquette partition divided by its identity-background partition is retained; exterior Wilson factors are explicit in the Lean identity.",
        method="Deterministic SU2 radial/angular quadrature with refinement. Error estimates and truncation differences are floating-point diagnostics, not certified bounds.",
        source_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        quaternion_dependency_sha256=hashlib.sha256(
            (BASE / "averaged_nonlinear_diagnostic.py").read_bytes()).hexdigest(),
        versions=dict(numpy=np.__version__, scipy=scipy.__version__),
        rows=rows,
    )
    output = json.dumps(result, indent=2)+"\n"
    if args.output:
        args.output.write_text(output)
    else:
        print(output, end="")


if __name__ == "__main__":
    main()
