"""Check the thermal curvature witness with both ordered connector stencils.

The profiles on the sides 4, 8 and 16 repeat on the indicated periods.
Translation covariance lets the full stationarity equations be checked
once per period. All entries and residuals are exact rationals.
"""

from collections import defaultdict
from fractions import Fraction
from itertools import combinations, product
import json

DIRECTIONS = range(4)
BITS = tuple(product((0, 1), repeat=4))
RETAINED_PERIOD = (2, 1, 1, 1)
CURRENT_PERIOD = (4, 2, 2, 2)
OLDER_PERIOD = (8, 4, 4, 4)
SCALE = 104


def sites(period):
    return product(*(range(length) for length in period))


def advance(point, axis, period):
    return tuple((value + (i == axis)) % period[i] for i, value in enumerate(point))


def add_entry(row, link, value):
    row[link] += value


def connector(row, start, corner, period, sign):
    point = start
    for axis in DIRECTIONS:
        if corner[axis]:
            add_entry(row, (point, axis), sign)
            point = advance(point, axis, period)
    return point


def block_row(parent, axis, coarse_period, fine_period):
    """Integer coefficients of sixteen times the ordered path derivative."""
    row = defaultdict(int)
    start = tuple(2 * value for value in parent)
    end = tuple(2 * value for value in advance(parent, axis, coarse_period))
    for corner in BITS:
        at = connector(row, start, corner, fine_period, 1)
        add_entry(row, (at, axis), 1)
        add_entry(row, (advance(at, axis, fine_period), axis), 1)
        connector(row, end, corner, fine_period, -1)
    return row


def curl_row(point, mu, nu, period):
    row = defaultdict(int)
    add_entry(row, (point, mu), 1)
    add_entry(row, (advance(point, mu, period), nu), 1)
    add_entry(row, (advance(point, nu, period), mu), -1)
    add_entry(row, (point, nu), -1)
    return row


def row_value(row, field):
    return sum(coefficient * field[link] for link, coefficient in row.items())


def field(period, longitudinal, transverse):
    zeros = [0] * period[0]
    profiles = (longitudinal, transverse, zeros, zeros)
    return {
        (x, axis): profiles[axis][x[0]]
        for x, axis in product(sites(period), DIRECTIONS)
    }


def accumulate(gradient, row, scale):
    for link, coefficient in row.items():
        gradient[link] += scale * coefficient


def check_mismatch(child, parent, first_period, second_period, d_child, d_parent=None):
    values = {}
    for point, axis in parent:
        row = block_row(point, axis, first_period, second_period)
        mismatch = Fraction(row_value(row, child), 16) - parent[point, axis]
        values[point, axis] = mismatch
        # Gradients are of one half of curl mass plus twice each mismatch mass.
        accumulate(d_child, row, 4 * mismatch / 16)
        if d_parent is not None:
            d_parent[point, axis] -= 4 * mismatch
    return values


def certify():
    retained = field(RETAINED_PERIOD, [0, 0], [104, -104])
    current = field(CURRENT_PERIOD, [0, -20, 0, 20], [20, 20, -20, -20])
    older = field(
        OLDER_PERIOD,
        [0, 0, 0, -26, 0, 0, 0, 26],
        [4, 8, 8, 4, -4, -8, -8, -4],
    )
    d_older = defaultdict(Fraction, {link: Fraction(0) for link in older})
    d_current = defaultdict(Fraction, {link: Fraction(0) for link in current})
    for point in sites(OLDER_PERIOD):
        for mu, nu in combinations(DIRECTIONS, 2):
            row = curl_row(point, mu, nu, OLDER_PERIOD)
            accumulate(d_older, row, row_value(row, older))
    incoming = check_mismatch(older, current, CURRENT_PERIOD, OLDER_PERIOD, d_older, d_current)
    outgoing = check_mismatch(current, retained, RETAINED_PERIOD, CURRENT_PERIOD, d_current)
    assert all(residual == 0 for residual in d_older.values())
    assert all(residual == 0 for residual in d_current.values())
    marked_base = (0, 2, 0, 0)
    incoming_row_base = (0, 1, 0, 0)
    marked = curl_row(marked_base, 0, 1, OLDER_PERIOD)
    assert marked[(tuple(2 * x for x in incoming_row_base), 1)] == -1
    assert Fraction(row_value(marked, older), SCALE) == Fraction(1, 26)
    return {
        "admissible_sides": [4, 8, 16],
        "periods_of_coefficients": [RETAINED_PERIOD, CURRENT_PERIOD, OLDER_PERIOD],
        "scaled_profile_denominator": SCALE,
        "checked_older_gradient_equations": len(d_older),
        "checked_current_gradient_equations": len(d_current),
        "max_abs_gradient": "0",
        "incoming_mismatch_scaled": sorted(set(str(v) for v in incoming.values())),
        "outgoing_mismatch_scaled": sorted(set(str(v) for v in outgoing.values())),
        "marked_plane": [0, 1],
        "marked_base": marked_base,
        "marked_curl": "1/26",
    }


if __name__ == "__main__":
    print(json.dumps(certify(), indent=2))
