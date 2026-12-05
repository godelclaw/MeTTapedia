"""Certify a negative classical trial for the second Wilson marginal.

The current, intermediate and finest field periods are 2, 4 and 8. The
outgoing field is fixed at identity. The two older kernels use the erased
current field as their target, while the outgoing kernel reads the unmodified
current field. All computations use rational arithmetic and outward dyadic
bounds for the path-mean norms. The four-dimensional Fourier interpretation
and transfer to Haar partitions are analytic.
"""

import argparse
from functools import lru_cache, reduce
from itertools import product
import json
from pathlib import Path

from matched_collar_reverse_trial import (
    CORNERS, DIR, F, ONE, PLANES, SCALE, ZERO,
    add, bound, cell_root_support, erase, field, make_cell_flat,
    normsq, plaquette, soft_cost_bounds,
)


def surd_mul(x, y):
    """Multiply in Q(sqrt(2))."""
    a, b = x
    c, d = y
    return a * c + 2 * b * d, a * d + b * c


def surd_inv(x):
    a, b = x
    square_difference = a * a - 2 * b * b
    return F(a, square_difference), F(-b, square_difference)


@lru_cache(maxsize=None)
def variance(frequency, direction):
    """Two width-four steps, on a nonzero sign character."""
    active = tuple(axis for axis in DIR if frequency[axis])
    count = len(active)
    assert count > 0
    total = ZERO
    for signs in product((-1, 1), repeat=count):
        # Each active component has fine Laplacian value 2 ± sqrt(2),
        # with two aliases for each sign. Inactive components use only zero.
        weights = [surd_inv((8, 4 * sign)) for sign in signs]
        product_weight = reduce(surd_mul, weights, ONE)
        if direction in active:
            product_weight = surd_mul(product_weight, weights[active.index(direction)])
        denominator = (2 * count, sum(signs))
        total = add(total, surd_mul(product_weight, surd_inv(denominator)))
    rational, irrational = total
    assert irrational == 0
    bare = rational * F(2**count, 16)
    noise = F(9, 32) if frequency[direction] else F(5, 16)
    return bare + noise


def coefficient(frequency, d, e):
    if not any(frequency):
        return F(1)
    inverse = [1 / variance(frequency, direction) for direction in DIR]
    return inverse[d] * inverse[e] / sum(4 * inverse[axis] * frequency[axis] for axis in DIR)


def reference_energy(u):
    lower = upper = 0
    for d, e in PLANES:
        chords = [add(plaquette(u, x, d, e, 2), (-F(1), F(0))) for x in CORNERS]
        for frequency in CORNERS:
            transform = ZERO
            for x, chord in zip(CORNERS, chords):
                sign = (-1) ** sum(a * b for a, b in zip(frequency, x))
                transform = add(transform, (sign * chord[0], sign * chord[1]))
            lo, hi = bound(coefficient(frequency, d, e) * normsq(transform) / 32)
            lower += lo
            upper += hi
    return lower, upper


def certify(data):
    radius = data["denominator"]
    assert isinstance(radius, int) and radius > 0
    seed, good = tuple(data["seed"]), tuple(data["good_cell"])
    assert seed == (1, 0, 0, 0) and good == (0, 0, 1, 1)
    assert cell_root_support(seed).isdisjoint(cell_root_support(good))
    u = field(2, data["current_roots"], radius)
    y = field(4, data["intermediate_roots"], radius)
    x = field(8, data["finest_roots"], radius)
    make_cell_flat(u, good)
    seed_chord_sq = max(2 - 2 * plaquette(u, seed, d, e, 2)[0] for d, e in PLANES)
    assert seed_chord_sq > F(1, 4)
    erased = erase(u, seed)
    vacuum = {((0, 0, 0, 0), d): ONE for d in DIR}

    wilson_lower = wilson_upper = 0
    for site in product(range(8), repeat=4):
        for d, e in PLANES:
            lo, hi = bound(1 - plaquette(x, site, d, e, 8)[0])
            wilson_lower += lo
            wilson_upper += hi
    costs = {
        "finest_wilson": (wilson_lower, wilson_upper),
        "first_kernel": soft_cost_bounds(x, y, 8),
        "second_kernel_at_erased_field": soft_cost_bounds(y, erased, 4),
        "outgoing_kernel_at_physical_field": soft_cost_bounds(u, vacuum, 2),
        "reference": reference_energy(u),
    }
    erased_lo, erased_hi = reference_energy(erased)
    costs["minus_erased_reference"] = (-erased_hi, -erased_lo)
    lower = sum(lo for lo, _ in costs.values())
    upper = sum(hi for _, hi in costs.values())
    assert F(upper, SCALE) < -F(13, 10)
    return {
        "retained_field": "identity",
        "seed": seed,
        "flat_good_cell": good,
        "seed_chord_sq_strict_lower": "1/4",
        "dyadic_denominator": SCALE,
        "components": costs,
        "trial_per_retained_cell": (lower, upper),
        "decimal_enclosure": (float(F(lower, SCALE)), float(F(upper, SCALE))),
        "strict_upper_bound": "-13/10",
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("trial", type=Path, nargs="?", default=Path(__file__).with_suffix(".json"))
    args = parser.parse_args()
    print(json.dumps(certify(json.loads(args.trial.read_text())), indent=2))
