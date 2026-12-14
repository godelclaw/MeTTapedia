"""Finite certificates for the commuting fine-field antipodal bound.

Run python3 averaged_antipode.py. The projections below concern the infinite
lattice. No estimate here identifies the global SU(2) minimum with a commuting
one. The only arrays imported from averaged_bulk are the ordered geometric
stencils, whose entries are dyadic.
"""

from fractions import Fraction as Q
from functools import lru_cache
from math import ceil, comb, factorial, floor

import numpy as np

from averaged_bulk import data, pairs

if not __debug__:
    raise RuntimeError("The certificates require Python assertions")


def binom(n, twice_m):
    if twice_m % 2 or not 0 <= twice_m <= 2 * n:
        return 0
    return comb(n, twice_m // 2)


@lru_cache(None)
def walk2(n, x, y):
    """The two diagonal coordinates each make independent signed steps."""
    return binom(n, n + x + y) * binom(n, n + x - y)


@lru_cache(None)
def walk4(n, displacement):
    x, y, z, t = displacement
    return sum(
        comb(n, m) * walk2(m, x, y) * walk2(n - m, z, t)
        for m in range(x + y, n - z - t + 1, 2)
    )


@lru_cache(None)
def green(k, displacement):
    """8^k times the first k terms of the scalar lattice Green function."""
    return sum(
        walk4(n, displacement) << (3 * (k - n - 1))
        for n in range(sum(displacement), k, 2)
    )


@lru_cache(None)
def boundary(cell):
    i, j = pairs[cell[0]]
    out = []
    for a, b, sign in ((i, j, 1), (j, i, -1)):
        for t in (0, 1):
            w = list(cell[1:])
            w[a] += t
            out.append((b, tuple(w), sign * (1 - 2 * t)))
    return out


def projection(u, v, k):
    value = 0
    for i, a, t in boundary(u):
        for j, b, s in boundary(v):
            if i == j:
                p = tuple(sorted((abs(x - y) for x, y in zip(a, b)), reverse=True))
                value += t * s * green(k, p)
    return value


def gram(plane, k=256):
    """Upper bound on the Gram matrix of the projected rows F and D/4."""
    assert k > 0 and k % 2 == 0
    flux, strips = data(4, plane)
    rows = 64 * np.vstack((flux, strips.reshape(64, -1) / 4))
    assert np.all(rows == rows.astype(int))
    active = np.flatnonzero(rows.any(axis=0))
    cells = [
        tuple(map(int, t))
        for t in np.array(np.unravel_index(active, (6, 4, 4, 4, 4))).T
    ]
    kernel = np.array(
        [[projection(u, v, k) for v in cells] for u in cells], dtype=object
    )
    m = rows[:, active].astype(int).astype(object)
    mass = np.sum(abs(m), axis=1)
    # P times the kth walk power is positive with diagonal return/2.
    # Bound its form on these rows by weighted Cauchy-Schwarz.
    error = mass * mass.sum() * walk4(k, (0, 0, 0, 0))
    assert all(x % 2 == 0 for x in error)
    return m @ kernel @ m.T + np.diag(error // 2), 8**k * 64**2


def check_positive(matrix, denominator):
    """Rounded Schur complements, subtracting a row bound at each step."""
    assert np.array_equal(matrix, matrix.T) and denominator > 0
    v = matrix * 10**14 // denominator
    v -= len(v) * np.eye(len(v), dtype=object)
    while len(v):
        pivot = v[0, 0]
        assert pivot > 0
        negative_outer = -np.outer(v[1:, 0], v[0, 1:])
        v = v[1:, 1:] + negative_outer // pivot
        v -= len(v) * np.eye(len(v), dtype=object)


def check_projection(plane):
    u, q = gram(plane)
    p, v = u[0, 0], u[1:, 0]
    c = u[1:, 1:] * p - np.outer(v, v)
    assert 0 < p * 1000**2 < 487**2 * q
    assert (v @ v) * 10000 <= 166 * q * p
    assert 4 * (v @ c @ v) * 1000**2 <= 91**2 * (p * q)**2
    check_positive(316 * p * q * np.eye(64, dtype=object) - 1000 * c, p * q)
    for i in (1, 17, 33, 49):
        d = u[i:i + 16, i:i + 16]
        check_positive(183 * q * np.eye(16, dtype=object) - 1000 * d, q)


# Columns give the upper squared norm times ten, the linear price,
# variance price and intercept times 1000, and fine slope times 10000.
ROWS = [
    (11, 2425, 1032, 762, 5967),
    (16, 2325, 1002, 699, 4911),
    (21, 2275, 1001, 668, 4537),
    (26, 2225, 1002, 638, 4349),
    (33, 2150, 1000, 595, 4048),
    (40, 1975, 936, 500, 3605),
    (50, 1750, 859, 391, 3198),
    (60, 1500, 768, 286, 2778),
    (70, 1225, 652, 191, 2316),
    (75, 1100, 600, 154, 2107),
    (80, 950, 531, 115, 1854),
    (85, 800, 461, 82, 1601),
    (90, 650, 387, 54, 1337),
    (98, 400, 254, 22, 871),
]

SCALE = 10**8
PI_LOWER = Q(314159265, SCALE)


def cos_upper(t):
    """Upper Taylor polynomial for cos(sqrt(t)), 0 <= t <= 10."""
    assert 0 <= t <= 10
    return sum((-t)**k / factorial(2 * k) for k in range(13))


def sinc_upper(t):
    assert abs(t) < 2
    return sum((-t * t)**k / factorial(2 * k + 1) for k in range(11))


def fine(x):
    return 5 - cos_upper(x / 2) - 4 * cos_upper(x / 8)


def angle_lines():
    # At b=j/100 and c=i/100 these lines minorize the kernel cost.
    assert Q(10**13, factorial(26)) < Q(1, SCALE)
    cosines = [floor(cos_upper(Q(j, 100)**2) * SCALE) for j in range(316)]
    sines = [Q(j, 200) * sinc_upper(Q(j, 200)) for j in range(316)]
    sinc = [
        sinc_upper(PI_LOWER / 2 - Q(j, 200)) + Q(1, SCALE)
        for j in range(631)
    ]
    return [
        [
            (
                4 * (cosines[i] - cosines[j] - 2),
                ceil(4 * sines[j - i] * sinc[j + i] * SCALE),
            )
            for i in range(j + 1)
        ]
        for j in range(316)
    ]


def covered(left, right, slope, goal, step, end):
    """Cover 0 <= v <= end/10000 using one c per angle interval and v."""
    intervals = []
    limit = Q(end, 10000)
    for (h, s), (h1, s1) in zip(left, right):
        lower, upper = Q(0), limit
        for n, d in ((h - goal, s - slope), (h1 - goal - step, s1 - slope)):
            if d > 0:
                upper = min(upper, Q(n, d))
            elif d < 0:
                lower = max(lower, Q(n, d))
            elif n < 0:
                upper = -1
        if lower <= upper:
            if lower == 0 and upper == limit:
                return True
            intervals.append((lower, upper))
    reach = Q(0)
    for lower, upper in sorted(intervals):
        if lower > reach:
            return False
        reach = max(reach, upper)
    return reach == limit


def check_rows():
    lines = angle_lines()
    lo = Q(0)
    for r, t, k, h, g in ROWS:
        hi = Q(r, 10)
        assert lo < hi
        for j, choices in enumerate(lines[:-1]):
            # Leave 12*(.01)^2/8 for interpolation in b.
            step = t * (SCALE // 10**5)
            goal = j * step - h * (SCALE // 1000) + 3 * SCALE // 20000
            assert covered(choices, lines[j+1], SCALE * k // 1000, goal, step, 183 * r), (j, r)
        price, variance, loss, slope = Q(t, 1000), Q(k, 1000), Q(h, 1000), Q(g, 10000)
        fine_intercept = min(fine(x) - slope * x for x in (lo, hi))
        diagonal = slope - Q(316, 1000) * variance
        cross = Q(455, 10000) * variance
        assert diagonal > 0
        schur = slope - Q(166, 10000) * variance - cross**2 / diagonal
        assert schur > 0
        bound = fine_intercept + price * PI_LOWER - 4 * loss
        bound -= (Q(487, 1000) * price)**2 / (4 * schur)
        assert bound > Q(378, 100)
        lo = hi
    assert fine(lo) > Q(378, 100)


if __name__ == "__main__":
    for pair in pairs:
        check_projection(pair)
        print(f"Plane {pair}, infinite curl projection verified")
    check_rows()
    print(f"{len(ROWS)} angular and energy intervals verified, lower bound 3.78")
