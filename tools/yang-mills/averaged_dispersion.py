"""Noncommuting searches for single and shared antipodal costs.

Run python3 averaged_dispersion.py --output averaged_dispersion_results.json.
Requires NumPy, SciPy and autograd. All rows are open-box trials. The four
middle targets have ordered product -1. Penalties bias the search, and the
reported costs exclude these penalties. Near a zero mean the norm is
nonsmooth. Neither convergence nor a small residual certifies a lower bound.
"""

import argparse
import json
from pathlib import Path

import autograd.numpy as an
import numpy as np
from autograd import value_and_grad
from scipy.optimize import minimize

from averaged_bulk import inv, lattice, m, pairs


def commutator(paths):
    """Use only the fine paths. The translation-zero tree fixes a common root."""
    a, b, c, d = paths
    z = np.array([1., 0., 0., 0.])
    op = m(a[:1], b[:1])[0]

    def based(x, left, right):
        return m(m(np.tile(left, (16, 1)), x), inv(np.tile(right, (16, 1))))

    loops = np.vstack((
        based(a, z, a[0]), based(b, a[0], op),
        based(c, d[0], op), based(d, z, d[0]),
    ))
    u = loops[:, 1:]
    return float(np.max(np.linalg.norm(2 * np.cross(u[:, None, :], u[None, :, :]), axis=2)))


def scan(side, plane, degree, seed, targets):
    _, terms = lattice(side, False, plane)
    factor = 4 / np.asarray(degree)
    x = np.random.default_rng(seed).standard_normal(side**4 * 12) * .10
    for request in targets:
        def cost(y):
            s, penalty, lengths = terms(y)
            value = s + an.sum(penalty * factor)
            if request is not None:
                value += 60 * (4 - an.sum(lengths) - request)**2
            return value

        if request is not None:
            x += np.random.default_rng(seed+1).standard_normal(x.shape) * .005
        result = minimize(
            value_and_grad(cost), x, jac=True, method="L-BFGS-B",
            options={"maxiter": 450, "ftol": 1.e-14, "gtol": 3.e-7},
        )
        x = result.x
        s, penalty, lengths, paths = terms(x, with_paths=True)
        assert np.max(abs(np.linalg.norm(paths, axis=2)-1)) < 1.e-11
        yield {
            "side": side, "plane": list(plane), "seed": seed,
            "degrees": list(degree), "requested_loss": request,
            "loss": float(4 - np.sum(lengths)),
            "min_length": float(np.min(lengths)),
            "path_commutator": commutator(paths),
            "fine": float(s), "cost": float(s + np.sum(penalty * factor)),
            "steps": result.nit, "optimizer_success": bool(result.success),
            "objective_gradient": float(np.linalg.norm(result.jac)),
        }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path)
    opt = parser.parse_args()
    unit = (4, 4, 4, 4)
    rows = []
    for side in (6, 8):
        for plane in pairs:
            rows.extend(scan(side, plane, unit, 33, (None,)))
        for plane in ((0, 1), (2, 3)):
            for degree in (unit, (1, 1, 1, 4)):
                rows.extend(scan(side, plane, degree, 33, (.08, .32, .6, .92, 1.3, 1.9, None)))
    out = json.dumps(rows, sort_keys=True, indent=2, allow_nan=False) + "\n"
    if opt.output:
        opt.output.write_text(out)
    print(out, end="")


if __name__ == "__main__":
    main()
