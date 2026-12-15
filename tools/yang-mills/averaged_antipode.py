"""Finite certificates for the SU(2) antipodal and four-face estimates.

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


def stencil(plane):
    flux, strips = data(4, plane)
    rows = 64 * np.vstack((flux, strips.reshape(64, -1) / 4))
    assert np.all(rows == rows.astype(int))
    active = np.flatnonzero(rows.any(axis=0))
    cells = [
        tuple(map(int, t))
        for t in np.array(np.unravel_index(active, (6, 4, 4, 4, 4))).T
    ]
    m = rows[:, active].astype(int).astype(object)
    return cells, m


def gram(plane, k=256):
    """Upper bound on the Gram matrix of the projected rows F and D/4."""
    assert k > 0 and k % 2 == 0
    cells, m = stencil(plane)
    kernel = np.array(
        [[projection(u, v, k) for v in cells] for u in cells], dtype=object
    )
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



# The five rows (A, B, H) certify
# sum v_i + A v_max + B phi^2 <= H min(l,1.1 l - .64 max f^2).
# Parameters are in thousandths. Each position can be the maximizer.
JOINT = (
    (0, 1100, 315),
    (500, 1325, 382),
    (1000, 1550, 467),
    (2000, 2000, 645),
    (0, 1325, 341),
)


def columns(plane, k=256):
    """Truncated point columns at every possible source of dd* M^t."""
    cells, m = stencil(plane)
    sites = set()
    for u in cells:
        for i, a, _ in boundary(u):
            for j, pair in enumerate(pairs):
                if i not in pair:
                    continue
                for shift in (0, 1):
                    y = list(a)
                    y[sum(pair) - i] -= shift
                    sites.add((j, *y))
    kernel = np.array(
        [[projection(u, v, k) for v in cells] for u in sorted(sites)], dtype=object
    )
    den = 8**k * 64
    error = np.sum(abs(m), axis=1) * walk4(k, (0, 0, 0, 0))
    assert 10**8 * (error @ error) <= 4 * den**2
    return ((kernel @ m.T * 10**7) // den).astype(np.int64)


def check_compression(u, q, w, weights, h):
    """Bound the operator and its resolvent on all point columns."""
    d = np.array(weights, dtype=object)
    common = 1
    for x in d:
        common *= x
    # diag(h/d) - U, where h and d are both in thousandths
    base = q * np.diag(h * common // d)
    check_positive(base - common * u, common * q)
    den = 10 * common * q
    resolvent = 11 * base - 10 * common * u
    assert (resolvent >= -den).all()
    assert (resolvent <= den).all()
    n = (10**7 * resolvent // den).astype(np.int64)
    # Floating point only proposes test columns. The bounds on every
    # residual and dual value are checked again with integer operations.
    y = np.rint(np.linalg.solve(n, w.T).T * 10**6)
    assert np.max(abs(y)) <= 11 * 10**6
    y = y.astype(np.int64)
    assert len(d) <= 65 and np.max(abs(w)) <= 10**7
    # Every product below is bounded by 65 * 11 * 10^13 before addition
    # of the scaled right hand side. Squared norms also fit in int64.
    assert (np.sum(w*w, axis=1) <= 10**14).all()
    assert (np.sum(y*y, axis=1) <= 121 * 10**12).all()
    assert np.max(abs(w * 10**6 - y @ n)) <= 10**8
    assert np.max(np.sum(w*y, axis=1)) <= 119 * 10**11


def check_joint(plane):
    u, q = gram(plane)
    w = columns(plane)
    for i in range(1, 65, 16):
        ix = slice(i, i + 16)
        check_compression(u[ix, ix], q, w[:, ix], [1000]*16, 183)
        for a, b, h in JOINT:
            if i > 1 and not a:
                continue
            weights = [b] + [1000]*64
            weights[ix] = [1000 + a]*16
            assert 100 * h >= 18 * max(weights)
            check_compression(u, q, w, weights, h)

def fine_floor(s):
    """Lower bound on the action at effective squared radius s."""
    prices = []
    for p in (Q(5, 32), Q(1, 6), Q(1, 5), Q(7, 32), Q(1, 4), Q(5, 16), Q(1, 2)):
        factors = [min(1, p*j, Q(3+j, 8)) for j in range(8)]
        l = s / min(1, Q(11, 10) - Q(16, 25)*p)
        prices.append(sum(1 - cos_upper(l*(r-t)) for r, t in zip(factors[1:], factors)))
    return min(prices)


MICRO = 10**6


def cosine_lower(t):
    """Lower bound in millionths for cos(sqrt(t/10^6))."""
    assert 0 <= t.min() and t.max() <= 5 * MICRO
    y = np.zeros_like(t)
    for k in range(7, -1, -1):
        assert np.max(abs(y)) <= 2 * 10**11
        y = y*t // MICRO + ((-1)**k * 10**11) // factorial(2*k)
    return y // 10**5


def angular_grid():
    """Lower planes for 4m using one witness per angle-variance rectangle."""
    b, v = np.indices((315, 242), dtype=np.int64)
    best = np.zeros_like(b, dtype=float)
    c = b.copy()
    for i in range(315):
        y = 8 * np.sin((b + .5 - i)/200) * np.cos(
            np.sqrt(((314.15926 - b - .5 - i)/200)**2 + (v + .5)/100)
        )
        better = (y > best) & (i <= b)
        c[better] = i
        best[better] = y[better]
    assert (0 <= c).all() and (c <= b).all()
    # Only the choice of c uses floating point. Sine lower bounds are
    # within two millionths by the next term and integer rounding.
    assert Q(315, 200)**17 * MICRO < factorial(17)
    sn = np.array([
        floor(MICRO * Q(i, 200) * sum(
            (-Q(i, 200)**2)**k / factorial(2*k+1) for k in range(8)
        )) for i in range(316)
    ], dtype=np.int64)
    assert 0 <= sn.min() and sn.max() <= MICRO
    result = []
    for vb in [0, 1]:
        out = []
        for bb in [0, 1]:
            j = b + bb
            t = np.maximum(abs(314159265 - MICRO*(j+c)), abs(314159266 - MICRO*(j+c)))
            assert np.max(t) <= 320 * MICRO
            z = -(-(t*t) // (4*10**10)) + (v+vb)*10000
            h = cosine_lower(z)
            assert np.max(abs(h)) <= MICRO
            # Pay 160 millionths for bilinear interpolation.
            out.append((8 * (sn[j-c] + 2*(h < 0)) * h) // MICRO - 160)
        result.append(out)
    return result


def fourth_rates():
    """Upper bound h+k v for lambda b - 16m/d on each variance prefix."""
    grid = angular_grid()
    val = {}
    for d in [1, 2, 3, 4]:
        prices = []
        for t in range(1, 55):
            endpoints = []
            for row in grid:
                margins = [t * 500 * (np.arange(315)[:, None] + j) - 4*x // d
                           for j, x in enumerate(row)]
                endpoints.append(np.maximum.reduce(margins).max(axis=0))
            h = int(endpoints[0][0] + 550)
            # At a shared variance boundary use the worse of the two rectangles.
            excess = np.maximum(endpoints[0][1:], endpoints[1][:-1]) - h
            k = -(-100 * excess // np.arange(1, 242))
            prices.append([h, *np.maximum.accumulate(np.maximum(100, k))])
        val[d] = np.array(prices, dtype=np.int64)
        assert np.max(abs(val[d])) <= 20 * MICRO
    return val


def check_fourth():
    rates = fourth_rates()
    t = np.arange(1, 55, dtype=np.int64)
    assert fine_floor(Q(131, 10)) > Q(533, 100)
    for s in range(1, 132):
        fine_price = floor(MICRO * fine_floor(Q(s-1, 10)))
        # Maximum variance lies in [j,j+1]/100. Every other variance
        # satisfies both the same upper bound and the remaining sum cap.
        j = np.arange((183*s)//100 + 1)
        high = np.maximum(1, np.minimum((315*s+99)//100 - j, j+1))
        assert np.max(j+1) <= 241
        for d in [(4, 1, 1, 1), (3, 2, 1, 1), (2, 2, 2, 1)]:
            fixed = fine_price + t * 314159265 // 2000 - sum(rates[w][:, 0] for w in d)
            for i in set(d):
                k1 = rates[i][:, j+1].T
                k2 = np.maximum.reduce([
                    rates[w][:, high].T for u, w in enumerate(d) if u != d.index(i)
                ])
                assert k2.min() > 0
                choices = []
                for a, b, h in JOINT:
                    slope = 1000*k1 - (1000+a)*k2
                    # Floor all three terms. The largest numerator is
                    # 54^2 * 10^15, within signed int64.
                    value = fixed + (-k2*h*s // 10000)
                    value += (-slope*j[:, None] - np.maximum(slope, 0)) // 100000
                    value += (-t*t * 10**15) // (1600*b*k2)
                    choices.append(value)
                assert np.maximum.reduce(choices).max(axis=1).min() > 5330000


def check_trial():
    """Trial envelope and the fourth-order cutoff angle."""
    for j in range(31416):
        lo, hi = Q(j, 10000), Q(j+1, 10000)
        y = 1 - cos_upper(lo**2)
        p = y * (809810 + y * (129820 + y * (34174 + y * 10877))) / 10**6
        u = (405156000*hi**2 - 1284800*lo**4 + 1983*hi**6) / 10**9
        # Joint payment for arbitrary angles from the cube comparison.
        # Below .4 use y >= .493*theta^2 and U <= .405156*theta^2.
        if 4000 <= j < 18700:
            assert 10681*(u-p) < 12900*y/50
        if j >= 18700:
            gap = Q(314159266, 10**8) - lo
            assert 10680*(u-p) < 12900*(Q(10680, 10000) - Q(82, 100)*gap)
        if j < 15500:
            assert u-p < Q(7, 1000)
        else:
            # Turn a middle loop to the antipode in four equal steps.
            gap = Q(314159266, 10**8) - lo
            b = Q(58, 10) if j < 20000 else Q(4)
            local = 4*Q(174,100)/b - Q(215,100)*gap**2/(2*(b-Q(215,100)))
            assert local > Q(44,100) + max(0,u-p)
        if j < 18700:
            continue
        if j >= 29300:
            assert 3*p-2*u > Q(73, 10000)
        gap = Q(314159266, 10**8) - lo
        assert 4*(u-p) + Q(29, 10)*gap < Q(5158, 1000)
        # Shared cost of the clipped score and 1/21 of the excess.
        assert Q(3, 4)*(Q(4, 5) + u-p) < Q(159, 100) - Q(724, 1000)*gap
        if j < 26200:
            assert u-p < Q(403, 1000)
        else:
            assert max(
                4*Q(265,100)/b - Q(379,100)*gap**2/(2*(b-Q(379,100)))
                for b in (Q(4), Q(435,100), Q(485,100))
            ) > u-p+Q(1295,1000)
        if j < 27900:
            assert u-p < Q(62,100)
        else:
            assert u-p + Q(18,10)*gap < Q(12895,10000)
            if j < 29300:
                # The last two faces share the cost of turning the third.
                assert 2*max(Q(62,100), u-p) + Q(361,52)*gap**2 < Q(2135,1000)
        if j < 24900:
            assert u-p < Q(282, 1000)
        else:
            assert 2*p-u > Q(129, 100)
            assert Q(27, 10)*lo-Q(256, 100) > Q(387, 100)+u-p
        if j < 29900:
            assert u-p < Q(96, 100)
        if j >= 29300:
            assert p > Q(254, 100)
        if j < 29300:
            assert u-p < Q(845, 1000)
            assert u-p < Q(62,100)*lo - Q(84,100)
            assert 4*p - 3*u > Q(5, 1000)
        else:
            assert 4*(u-p) + Q(402, 100)*gap < Q(5158, 1000)
            assert u-p + Q(201, 100)*gap < Q(12895, 10000)
# Four nested planar patches. Each string gives the successive patches
# pushed in the negative third (lower case) or fourth (upper case) direction.
# A dash keeps the original two by two disk in place.
SURFACES = """
363 - 204 a 58 aa 36 aA 27 aAa 12 aaa
10 bB 7 bBbA 7 bbb 6 ba 6 ccA 5 bbaa
4 bbBb 4 bbAa 3 ddDdd 3 bcC 3 ddd 3 cCcB
3 dDdd 2 dDdDa 2 bbaAa 2 cCba 2 bdddd 2 cdcc
2 dDdCc 2 bCcc 2 cCccc 2 dddd 1 aaAa 1 bccba
1 bCcCb 1 ddddb 1 cccCb 1 bbbb 1 cdDDd 1 bbAaA
1 dddDD 1 dDdAa 1 cccBB 1 dDdDd 1 bcccc 1 bBb
1 ccCcC 1 cDdaA 1 bbB 1 ddcA
"""


def disk(string):
    """Face centers doubled relative to (3/2,3/2,1/2,1/2)."""
    shapes = dict(a=(2, 2), b=(3, 3, 2), c=(3, 3, 3), d=(4, 4, 4, 4))

    def patch(k):
        return {(1-i, 1-j) for i, row in enumerate(shapes[k]) for j in range(row)}

    p, z = patch("a"), [-1, -1]
    for ch in "" if string == "-" else string:
        u = int(ch.isupper())
        q = patch(ch.lower())
        assert p <= q or q <= p
        for x, y in p ^ q:
            yield (2*x-2, 2*y-2, *z)
        edges = set()
        for x, y in q:
            edges ^= {(2*x-2, 2*y-3), (2*x-2, 2*y-1), (2*x-3, 2*y-2), (2*x-1, 2*y-2)}
        z[u] -= 1
        for x, y in edges:
            yield (x, y, *z)
        z[u] -= 1
        p = q
    for x, y in p:
        yield (2*x-2, 2*y-2, *z)


def surface_weights():
    from collections import Counter
    from itertools import product
    count = Counter()
    total = 0
    data = SURFACES.split()
    assert len(data) % 2 == 0
    for mass, word in zip(data[::2], data[1::2]):
        assert int(mass) > 0
        total += int(mass)
        for x, y, z, t in disk(word):
            for i, j in [(x, y), (y, x)]:
                for k, l in [(z, t), (t, z)]:
                    for a, b, c, d in product((-1, 1), repeat=4):
                        count[i*a, j*b, k*c, l*d] += int(mass)
    assert total == 800
    return Counter(Q(u, 64*total) for u in count.values())


@lru_cache(None)
def half_dual(r, terms):
    """Upper bound for the conjugate on the first quadrant."""
    assert 0 <= r < 1 and terms > 0
    t = r*r
    interior = sum(
        Q(comb(2*k, k), 4**k * (2*k+1) * (2*k+2)) * t**(k+1)
        for k in range(terms)
    )
    return interior + t**(terms+1)/(1-t)


def dual(r):
    """Majorize max_{0<=x<=pi} r*x - (1-cos x)."""
    assert 0 <= r <= Q(3, 4)
    return max(half_dual(r, 32), Q(314159266, 10**8)*r - 2)


def check_slab():
    # The outgoing chord forces an angular defect below 1.73.
    assert cos_upper(Q(173, 200)**2) < Q(651, 1000)
    # For angles below 1.87 the small-angle estimate applies.
    assert 1 - Q(187, 100)**2/2 + Q(187, 100)**4/24 - Q(187, 100)**6/720 > -Q(3,10)
    p = Q(62, 100)
    for q, price in [(Q(0), Q(83, 100)), (Q(3, 10), Q(1078, 1000))]:
        linear = Q(4, 3) * sum(half_dual(Q(3, 2)*t, 112) for t in (p, q))
        fine = (p*p + q*q + (p*p + q*q + (p+q)**2)/4)/(4*Q(186, 100))
        mismatch = (p*p + q*q + (p+q)**2)/(4*Q(17, 10))
        assert linear + fine + mismatch < price


def check_surfaces():
    w = surface_weights()
    assert sum(m*x*x for x, m in w.items()) < Q(254, 1000)
    # (angular price times 100, four edge prices, floor times 10000).
    # In each row the edge prices are no larger than their incidence caps.
    for num, edges, value in [
        (237, (4, 4, 4, 4), 38301),
        (290, (4, 16, 16, 16), 61380),
        (290, (Q(16, 3), 8, 16, 16), 61380),
        (290, (8, 8, 8, 16), 61380),
        (290, (4, 14, 14, 14), 60249),
        (386, (Q(16, 3), 8, 12, 12), 65515),
        (402, (8, 8, 8, 8), 64340),
    ]:
        price = Q(num, 100)
        floor0 = price*PI_LOWER - sum(m*dual(price*x) for x, m in w.items())
        assert floor0 - sum(k*dual(price/k) for k in edges) > Q(value, 10000)


def check_lower_boundary():
    """Boundary Euler test with the last connector bit normal to the layer."""
    from itertools import product

    # Four central links, eight external neighbors and four internal adjacencies.
    # A comparison uses one top square and the two normal side squares.
    inside = set(product((0, 1), repeat=2))
    pairs_in = set()
    pairs_out = set()
    used = set()
    for x in inside:
        for i, t in product(range(2), (-1, 1)):
            y = tuple(v+t*(i == k) for k, v in enumerate(x))
            if y in inside and x > y:
                continue
            edge = (x, y)
            (pairs_in if y in inside else pairs_out).add(edge)
            base = min(x, y)
            for pos in (-1, 0, 1):
                key = pos, base, i
                assert key not in used
                used.add(key)
    assert len(pairs_out) == len({y for x, y in pairs_out}) == 8
    for bad in inside:
        assert sum(bad in p for p in pairs_in) == 2

    # At least two negative real parts give at least 4 on the central
    # square array, and eight outward prices at a common slope.
    price = Q(382, 1000)
    assert 4+4*PI_LOWER*price-32*dual(price) > Q(643, 100)
    # One negative. The remaining central angle is in [0, pi/2].
    p, q, t = Q(22, 100), Q(54, 100), Q(445, 1000)
    r = q+2*t-3*p
    assert r == Q(77, 100)
    cost = sum(Q(comb(2*k, k), 4**k*(2*k+1)*(2*k+2))*r**(2*k+2)
               for k in range(32)) + r**66/(1-r*r)
    floor0 = 2+2*(q*PI_LOWER-4*dual(q))+2*(t*PI_LOWER-3*dual(t))
    assert floor0-24*dual(p)-2*cost > Q(5174, 1000)

    # 4(1-cos x) + sin^2 x is increasing on [0,pi].
    for j in range(3142):
        c = cos_upper(Q(j, 1000)**2)
        assert Q(27, 10)*Q(j+1, 1000) - (1-c)*(5+c) < Q(64, 100)


def check_ridge():
    """Four remaining words after two flat half spaces and their central crossings."""
    from itertools import combinations, product
    for i, j in combinations(range(4), 2):
        for direction in set(range(4)) - {i, j}:
            for inside in (0, 1):
                keys = {}
                rows = []
                for mu, nu in product((0, 1), repeat=2):
                    other = 6 - i - j - direction
                    bits = {i: inside, j: 1, direction: mu, other: nu}
                    x = [bits[t] if t <= j else 0 for t in range(4)]
                    tail = "".join("abcd"[t] for t in range(j+1, 4) if bits[t])
                    path = reduce_path(tail + "abcd"[direction]*2 + inverse_path(tail))
                    row = []
                    crossings = []
                    for letter in path:
                        t = "abcd".index(letter.lower())
                        if letter.isupper():
                            x[t] -= 1
                        if x[t] == 1:
                            crossings.append((t, letter.islower()))
                        else:
                            row.append(keys.setdefault((tuple(x), t), len(keys)))
                        if letter.islower():
                            x[t] += 1
                    assert crossings == [(direction, True)]
                    rows.append(row)
                matrix = np.zeros((4, len(keys)), dtype=object)
                for k, row in enumerate(rows):
                    for e in row:
                        matrix[k, e] += 1
                check_positive(32*np.eye(4, dtype=object)-5*matrix@matrix.T, 5)
    assert cos_upper(Q(34, 100)**2)**2 < Q(8, 9)


def check_strips(plane):
    """Simultaneous extrinsic variance for four noncommuting path families."""
    from collections import Counter
    from itertools import product
    i, j = plane
    dirs = np.eye(4, dtype=int)
    bits = list(product(range(2), repeat=4))
    uses = Counter()
    families = []
    for z, mu in [(0*dirs[i], i), (2*dirs[i], j), (2*dirs[j], i), (0*dirs[j], j)]:
        shifts = []
        for t in range(4):
            if t == mu:
                continue
            for prefix in product(range(2), repeat=t):
                a = z + np.array(prefix + (0,)*(4-t))
                faces = [(min(mu, t), max(mu, t), *(a + u*dirs[mu])) for u in range(2)]
                uses.update(faces)
                selector = np.array([int(x[:t] == prefix and x[t] == 1) for x in bits])
                shifts.append((faces, 16*selector - selector.sum()))
        families.append(shifts)
    for shifts in families:
        total = [sum(uses[f] for f in faces) for faces, _ in shifts]
        assert all(1 <= u <= 4 for u in total)
        x = np.array([s for _, s in shifts], dtype=object)
        # Covariance equals x x^t / 4096. Compare with (4/3) diag(1/total).
        check_positive(np.diag([16*4096//u for u in total]) - 12*(x @ x.T), 12*4096)



# Four graphs. Letters a,b,c,d are positive steps and capitals their
# inverses. Each edge record is (vertex, vertex, weight in 1/100000).
# The order and choice of auxiliary words do not enter the checker.
PATH_GRAPHS = [
    ("""
aa daaD caaC cdaaDC baaB bdaaDB bcaaCB bcdaaDCB adaaDA acaaCA acdaaDCA abaaBA abdaaDBA
abcaaCBA abcdaaDCBA abaB acaC adaD daabDB cadaDC caabCB bacaCB badaDB dbaaDB cbaaCB bcadaDCB
abdBaaDA acdCaaDA adbaBaDA adcaCaDA abcBaaCA acbaBaCA acdaDaCA acabaBCA acadaDCA acdaaCDA
abcaCaBA abdaDaBA abdaaBDA abcaaBCA abcdaDaCBA abcaCB dbaBabDB dabaDB cbaBabCB cabaCB bacdaDCB
abdaBaDA acdaCaDA abcaBaCA acbaaBCA abcdaDCaBA abcdaDCB
""", """
5,23,3225 9,33,4059 23,43,9250 9,34,13419 21,46,5116 25,46,23002 2,16,15233 36,41,6418
11,15,11619 7,25,43228 0,17,100000 3,19,31837 14,40,43083 10,34,22864 39,50,2224 18,42,9250
13,40,12882 1,17,7184 21,41,6314 33,50,14232 23,42,21173 40,51,23035 11,36,7665 13,39,3606
10,32,13419 6,24,4082 18,43,21173 8,26,2063 4,15,12038 30,49,17375 20,45,27079 12,38,4119
8,28,28826 29,48,2239 39,49,4948 11,37,48614 15,41,87303 28,47,2063 27,48,50000 5,22,25845
8,29,49999 2,20,4082 12,37,24490 20,44,7650 9,30,1369 8,27,2239 0,15,100000 4,21,5031
35,48,24160 8,17,8763 13,36,17166 41,52,60763 2,19,54271 26,47,28826 31,50,4059 36,51,6869
24,44,27079 0,16,100000 4,22,51385 24,45,7650 9,31,14232 6,25,14368 9,32,22864 10,35,4480
38,47,24443 1,18,3225 6,21,16794 46,52,8637 9,16,13812 51,52,8609
"""),
    ("""
bb dbbD cbbC cdbbDC bdbbDB bcbbCB bcdbbDCB abbA adbbDA acbbCA acdbbDCA abdbbDBA abcbbCBA
abcdbbDCBA abAb babA bcbC bdbD adAbbD dcbCbD dbcbCD dbbaDA acAbbC cbdbDC cbbaCA acAdbbDC
cadAbbDC cdCbcbDC cdabAbDC cdbCbcDC cdbabADC cdbbaDAC cdbbDaCA bcdbDbCB bcbdbDCB adbDbA abcbCA
abdbDA dabbDA adcbCbDA adbcbCDA adbbAD cabbCA acbdbDCA acbbAC cadbbDCA adcbbDCA acdbbCDA
acdbbDAC abbdbDBA abcbdbDCBA abcdbDbCBA bcdbDC bdcbCD adbAbD adAbabAD cdCbbcDC dabAbaDA dcbbCD
dbabDA acbAbC acAbabAC cabAbaCA cbabCA acdAbbDC cadbAbDC cdabbADC cdbabDAC cdbbaDCA bdbcbCBD
bcbdbDBC adcbbCDA cdabbDCA cadbbDAC acdbbADC bdcbbCBD acdbAbDC cadbbADC cdabbDAC cdbabDCA
""", """
40,71,50000 10,46,3166 29,56,10000 6,33,17935 72,79,19182 12,50,39704 8,38,2778 48,74,3963
18,55,25000 34,70,3942 18,54,14264 42,62,25000 4,17,15758 3,31,3183 30,66,15408 69,75,16666
41,55,14264 27,56,16666 7,14,50000 9,36,8873 24,63,24999 47,71,3166 45,73,1658 33,52,4909
22,61,25000 7,49,8245 12,36,35577 11,49,39849 10,48,2687 11,37,8245 66,78,3183 28,66,15408
20,58,10000 26,65,15408 7,36,100000 9,43,20591 17,69,10000 31,67,15408 19,58,16666 1,18,2778
17,53,16666 3,28,15408 3,25,1028 13,50,39704 73,78,6369 7,37,39849 10,43,20591 66,77,3183
5,34,37704 2,16,10035 65,77,15408 64,76,19182 46,71,3166 38,59,14264 1,20,16666 8,35,20300
68,79,19182 10,47,3166 13,51,39704 7,35,4267 1,21,2778 32,68,3963 12,51,39704 8,41,2778
0,15,49999 39,71,50000 2,23,29915 67,78,15408 3,32,1028 3,29,16666 8,39,49999 2,24,4315
42,63,13282 24,62,13282 9,44,4315 0,16,100000 22,60,13282 6,34,52149 3,23,29935 25,64,3963
21,59,24999 10,45,2687 8,40,49999 0,17,100000 7,15,13189 1,17,4773 16,52,17935 2,22,4315
1,19,10000 0,14,13189 48,73,1658 9,42,4315 3,27,10000 73,77,6369 3,30,15408 16,70,14425
38,57,24999 45,72,3963 21,57,14264 74,76,19182 41,54,25000 44,60,25000 5,16,26069 3,26,3183
44,61,13282 53,75,10000
"""),
    ("""
cc dccD cdccDC bccB bdccDB bcdccDCB accA adccDA acdccDCA abccBA abdccDBA abcdccDCBA acAc bcBc
dcDc cacA cdcD adAccD dbcBcD dcbcBD dccaDA bdcDcB badAccDB bdBcbcDB bdacAcDB bdcBcbDB bdcacADB
bdccaDAB bccdcDCB abcBcA adcDcA acbcBA daccDA adccAD accdcDCA abcdcDBA abccBCAc badccDBA
abdccDAB abcBAc abAcBc adcAcD adAcacAD bdBccbDB dacAcaDA dbccBD dcacDA badcAcDB bdaccADB
bdcacDAB abAcaBcA dacbcBDA badccDAB abAcaBAc abAcBacA dcabcBDA badccADB bdaccDAB
""", """
10,38,3105 3,13,100000 7,30,26373 0,12,21471 32,44,23996 4,26,23836 4,27,5758 17,41,18523
4,23,10000 23,43,25000 9,35,100000 17,42,24413 24,48,18945 47,56,34022 4,24,33298 19,45,10000
9,31,48349 52,56,13598 0,13,46878 6,15,21471 33,41,24413 24,47,3562 22,47,19670 3,28,34038
9,29,6253 29,39,1584 6,34,22738 51,55,5170 48,56,5143 9,36,2227 4,22,4883 7,32,2147 48,57,5477
25,43,10000 7,33,2071 2,16,28765 37,52,3105 50,54,7565 38,52,3105 5,28,82411 10,35,7402
20,44,18236 4,21,17588 33,42,18523 1,19,25000 6,12,46793 0,14,1714 0,16,95248 6,30,8155
0,15,46793 27,49,23194 4,25,25000 26,48,23836 49,57,23194 1,16,8046 1,14,4751 32,46,15385
18,45,25000 8,34,73626 29,50,2157 52,57,11240 6,31,90401 13,40,1987 10,37,3105 46,55,50000
3,21,7290 40,53,10934 1,17,2071 36,39,3345 39,53,3132 32,51,49999 40,54,2601 1,18,10000
1,20,2147 20,46,27176 11,35,33646
"""),
    ("""
dd cddC bddB bcddCB addA acddCA abddBA abcddCBA adAd bdBd cdCd dadA dbdB dcdC bdcdCB bcadAdCB
bcdadACB bcddaCAB adbdBA adcdCA abcdCdBA bacddCBA abcddCAB bcaddACB bcdadCAB bacddCAB bacddACB
bcaddCAB
""", """
25,27,4817 6,20,58951 4,19,100000 16,24,1293 3,16,43926 1,13,30736 7,22,1393 0,9,36507
17,24,24200 0,10,30736 4,11,32249 3,17,1784 2,9,50000 6,18,70995 16,23,3601 23,27,1733
0,11,50000 1,10,49999 21,25,1393 25,26,2541 2,14,100000 7,21,1393 24,27,5721 7,20,100000
4,8,49999 3,14,58671 22,25,1393 4,18,100000 0,12,49999 3,15,4364 5,19,47480 0,8,32249
23,26,2541 2,12,36507 0,13,50000 15,23,31872
"""),
]


# Single-link version. Weights can now be reused at distinct squares
# in the same parity class; the comparison is on the incident cells.
EDGE_GRAPHS = [
    ("""
aa daaD caaC cdaaDC baaB bdaaDB bcaaCB bcdaaDCB adaaDA acaaCA acdaaDCA abaaBA abdaaDBA
abcaaCBA abcdaaDCBA abaB acaC adaD dabaBD cdaDaC cabaBC cadaDC cbdBaaDC cdbaBaDC cdabaBDC
cdaabDBC bacaCB dbaaDB bdBabaDB bdaaBD bdaacDCB cbaaCB bcadaDCB bcaaBC cbdaaDCB bdcaaDCB
bcdaaDBC adbaBaDA adcaCaDA adacaCDA adaacDCA acbaBaCA acdaDaCA adcaaDCA abcaCaBA abdaDaBA
abadaDBA adbaaDBA abdaaBDA acbaaCBA abcaaBCA abcdaDaCBA abcdaaCDBA abcaCB adbaBD bdBabaBD
dabaDB bcBabaBC cabaCB cbdaBaDC cdbaaBDC cdabaDBC bacdaDCB bdacaDCB cbdaaDBC abdaBaDA adbaaBDA
adcaaCDA adacaDCA abcaBaCA acbaaBCA abcdaDCaBA abcdaCaDBA abcdaDCB cbdaaBDC cdbaaDBC badcaDCB
abcdaCDaBA
""", """
43,67,37316 41,70,64515 71,77,43363 5,27,31307 14,51,100000 7,32,100000 12,48,62879 2,19,49999
72,77,37799 3,25,26255 8,37,42494 50,70,25691 47,66,37120 26,53,25896 48,66,26560 41,69,37154
12,46,50000 32,62,48230 30,63,100000 63,76,100000 62,76,100000 2,21,35128 12,47,36719
9,41,57470 3,21,50000 11,44,23947 49,70,35484 14,52,100000 4,15,35002 71,73,54578 13,44,34779
18,55,37384 11,45,49999 10,42,100000 2,20,42529 50,69,35484 8,17,41779 35,63,100000
33,57,50000 15,53,76052 23,60,25000 27,56,31307 13,50,64515 8,40,31341 28,56,31307 6,31,26917
2,16,100000 59,74,24999 6,33,26917 18,54,64231 64,74,47488 9,42,29743 3,23,25000 3,24,25000
48,65,37120 3,19,35128 51,71,65220 53,73,49583 18,56,62568 44,71,50416 0,15,100000 20,58,26917
7,34,23082 12,45,31100 7,36,23082 7,35,100000 1,18,57505 37,54,58220 20,57,26917 13,49,37154
37,66,62879 9,16,100000 0,16,100000 5,30,56636 25,61,25000 3,22,26255 0,17,100000 60,75,26255
1,17,35768 61,75,25000 64,75,47488 62,73,39101 5,28,31307 6,26,51769 43,68,62064 11,46,31100
8,38,37935 40,68,31341 34,64,23082 5,29,37431 31,58,49999 22,59,24999 24,60,25000 36,64,23082
38,67,37316 29,55,37384 39,68,31341 11,15,45421 52,72,100000 60,74,26255 10,43,100000
8,39,31341 37,65,36719
"""),
    ("""
bb dbbD cbbC cdbbDC bdbbDB bcbbCB bcdbbDCB abbA adbbDA acbbCA acdbbDCA abdbbDBA abcbbCBA
abcdbbDCBA abAb bcbC bdbD adAbbD dbabAD cbabAC cbdbDC cbbaCA cadAbbDC cdabAbDC cdbabADC
bcdCbbDB bdbcbCDB bdbbcDCB bdbbDaBA bcdbDbCB bcbabACB bcbbaCAB bdcbbDCB bcdbbCDB bcdbbDBC
abcbCA abdbDA dabbDA adbAbaDA adbbbDBA cabbCA acAbabCA acdbbCDA acdbbDAC bacbbCBA abcbdbDCBA
abcdbDbCBA abcdbbCDBA bcdbDC adbAbD adAbbaDA dbabDA dbbabDBA dbbbDaBA cbabCA cadbAbDC cdabbADC
bcdbCbDB bdcbbCDB bdbcbDCB bdbbaDBA bcbabCAB abcdCbDA abdcbCDA dabbbDBA acbdbCDA acdbbCAD
acdbbADC bacbbCAB abcdbCbDBA abcdbbCBDA bdbabDBA dbabbDBA dbbbaDBA cadbbADC bcabbCAB abcdbCDA
acdbbACD
""", """
31,61,50000 32,58,24470 17,50,20632 3,24,37540 56,74,37563 42,65,100000 68,75,100000
5,30,50000 4,27,24470 39,64,41312 6,32,66714 2,15,48963 9,40,23829 12,44,24635 0,16,100000
28,53,35673 52,71,35673 1,16,28652 4,25,33285 2,19,26523 3,22,31218 69,76,31385 13,47,100000
4,28,42069 27,59,24609 8,38,35152 7,14,100000 22,55,31218 6,29,49999 13,45,49999 3,23,31218
67,74,52340 33,57,33247 3,20,100000 43,67,100000 38,50,17580 0,15,100000 40,54,50000
55,74,62459 41,54,23829 7,36,100000 26,58,24609 20,48,51036 44,68,57930 10,42,100000
11,39,63659 12,46,50000 9,35,50620 52,73,49999 25,57,33247 66,77,100000 30,61,50000
29,48,41669 32,59,42143 21,54,26523 5,15,16660 2,21,29666 24,56,37563 23,55,31218 62,76,50000
7,35,100000 17,49,17580 61,75,46952 13,46,49999 64,72,41309 19,54,29666 53,73,49999
34,48,50000 42,66,31110 1,18,23535 8,36,36340 38,49,20632 18,51,27624 36,62,50000 47,69,49999
60,71,50000 67,77,100000 8,37,23535 37,51,23529 52,72,41312 0,14,75364 6,34,41669 26,59,17730
5,31,49999 12,45,50000 10,43,40667 4,16,100000 47,70,31385 9,41,49999 65,76,49379 6,33,33329
63,76,50000 12,35,100000 36,63,50000 11,36,37228 4,26,42143 70,76,50000 1,17,35152
15,48,100000 28,60,50000
"""),
    ("""
cc dccD cdccDC bccB bdccDB bcdccDCB accA adccDA acdccDCA abccBA abdccDBA abcdccDCBA acAc bcBc
cbcB cdcD adAccD bdBccD ccdcDC cdcacADC abAccB bcdcDB bccaBA badAccDB bdacAcDB bdcacADB bdccBD
bcdccDBC abcBcA acbcBA acdcDA adbcBcDA adcbcBDA adccAD adcccDCA cadccDCA baccBA abAcacBA
abcAcaBA abcdcDBA adbccDBA abdccBDA abccdcDCBA adcAcD bdcBcD bdBcbcBD cdaccADC abAccaBA
bacAcaBA bcacBA badcAcDB bdaccADB bdcacDAB bdcccBCD bdcccDBC adbccBDA cadccDAC bdaccDBA
dabccDBA abdccBAD abdccADB cdaccDAC badccADB bdaccDAB bdcccBDC dbaccDBA abdccABD
""", """
27,54,44788 10,41,100000 3,13,50000 8,34,100000 4,25,60814 9,36,37145 7,33,58012 7,34,4108
37,47,25000 3,21,100000 9,37,25000 60,62,25709 3,22,37724 22,48,24999 58,65,100000 23,50,19591
10,40,61117 2,19,100000 0,14,50000 56,61,100000 11,42,57285 25,52,54770 3,20,37145
54,64,100000 35,56,100000 17,45,50000 33,43,66352 5,27,100000 2,15,29543 9,42,38417
16,43,100000 57,65,72400 6,29,50000 1,16,59510 26,45,49999 52,63,26452 50,62,39185 31,55,49999
10,39,100000 9,28,49999 6,12,100000 6,30,100000 0,18,28028 11,39,61582 2,18,51037 19,46,33647
8,35,17027 9,39,42714 17,44,50000 46,61,100000 26,53,100000 0,12,82972 9,38,25000 1,17,27599
7,32,50000 3,14,50000 36,48,24999 20,47,37725 36,49,24999 25,51,34364 0,15,48962 4,21,55211
1,15,100000 51,62,23928 26,44,49999 40,58,40489 0,13,50000 32,55,49999 41,59,41987 5,21,100000
38,47,25000 60,66,100000 22,49,24999 4,23,38035 53,64,42427 7,31,50000 6,28,49999 57,63,24549
59,66,100000 8,30,95891 24,50,38035 9,29,50000 51,63,45229 4,24,19591 41,55,38882
"""),
    ("""
dd cddC bddB bcddCB addA acddCA abddBA abcddCBA adAd bdBd cdCd dadA cddaCA cddbCB abAddB
bcdCdB bdcdCB bdddBD bacAddCB bcdBdbCB bcddaCAB abdBdA acdCdA adbdBA adcdCA caddCA abcBddCA
acddAC acdddCDA abcdCdBA abdcdCBA abddAB bacddCBA abcddBCA bcBddbCB cadAdaCA abdAdB abAdadAB
bddcdCBD bdddcBCD bacdAdCB bcdadCAB abcdBdCA acdddADC acddAdCD acdddCAD bacddCAB bddcdBCD
bacddACB bcaddCAB acdddACD
""", """
4,21,49999 45,50,100000 6,21,50000 3,18,50000 2,17,100000 6,30,50000 12,35,100000 3,15,50000
27,43,50000 3,19,100000 14,36,50000 17,38,50000 5,25,100000 4,22,50000 0,9,100000 0,10,100000
5,26,100000 46,49,50000 2,16,50000 2,15,50000 1,12,100000 4,11,50000 4,23,49999 31,37,50000
5,24,50000 20,41,50000 2,14,53728 2,9,100000 41,49,49999 0,11,50000 3,16,50000 6,31,53728
7,30,50000 7,29,50000 32,46,46271 1,10,100000 25,35,100000 1,13,100000 46,48,50000
13,34,100000 7,32,46271 4,24,50000 38,47,50000 39,47,50000 5,22,50000 7,33,100000 19,34,100000
6,29,50000 4,8,50000 33,42,100000 44,50,50000 17,39,50000 27,44,50000 0,8,50000 40,48,50000
6,23,50000 5,28,100000 18,40,50000 31,36,50000 28,45,100000 3,20,50000 43,50,50000
26,42,100000 14,37,50000
"""),
]


def inverse_path(word):
    return word[::-1].swapcase()


def reduce_path(word):
    path = []
    for c in word:
        if path and path[-1] == c.swapcase():
            path.pop()
        else:
            path.append(c)
    return "".join(path)


def displacement(word):
    return tuple(word.count(a)-word.count(a.upper()) for a in "abcd")


def elementary_step(u, v):
    """Check that the two paths differ by one conjugated square."""
    word = reduce_path(u + inverse_path(v))
    prefix = ""
    while word and word[0] == word[-1].swapcase():
        prefix += word[0]
        word = word[1:-1]
    assert len(word) == 4 and word[2:] == word[:2].swapcase()
    axes = tuple(sorted(c.lower() for c in word[:2]))
    assert axes[0] != axes[1]
    corners = [displacement(prefix + word[:i]) for i in range(4)]
    return axes, tuple(min(x) for x in zip(*corners))


def verify_graphs(graphs, bound, local):
    """Variance of an ordered path mean. No abelianization or field cut."""
    from collections import Counter
    from itertools import product
    charges = Counter()
    assert len(graphs) == 4
    for direction, (names, edges) in zip("abcd", graphs):
        words = names.split()
        assert len(set(words)) == len(words)
        for word in words:
            assert set(word.lower()) <= set("abcd")
            assert displacement(word) == displacement(direction*2)
        n = len(words)
        # 256 times the form (sum |Z|^2)/16 - |(sum Z)/16|^2.
        count = np.zeros(n, dtype=object)
        for bits in product(range(2), repeat=4):
            path = "".join(c for c, t in zip("abcd", bits) if t)
            count[words.index(reduce_path(path + direction*2 + inverse_path(path)))] += 1
        variance = 16*np.diag(count) - np.outer(count, count)
        energy = np.zeros((n, n), dtype=object)
        for token in edges.split():
            i, j, weight = map(int, token.split(","))
            assert 0 <= i < j < n and weight >= 0
            axes, base = elementary_step(words[i], words[j])
            if local:
                for c, t in zip("abcd", base):
                    assert 0 <= t <= 1 + 2*(c == direction) - (c in axes)
                key = direction, axes, base
            else:
                key = axes, tuple(t % 2 for t in base)
            charges[key] += weight
            energy[i, i] += weight
            energy[j, j] += weight
            energy[i, j] -= weight
            energy[j, i] -= weight
        matrix = bound*256*energy - 100*100000*variance
        assert np.all(matrix.sum(axis=0) == 0)
        check_positive(matrix[1:, 1:], 256*100*100000)
    assert max(charges.values()) <= 100000


def check_sparse_positive(rows):
    """Integer lower Schur complements in order of increasing row length."""
    from heapq import heapify, heappop, heappush
    queue = [(len(row), i) for i, row in enumerate(rows)]
    heapify(queue)
    while queue:
        size, i = heappop(queue)
        if len(rows[i]) != size:
            continue
        pivot = rows[i].pop(i)
        assert pivot > 0
        for j, a in rows[i].items():
            row = rows[j]
            assert row.pop(i) == a
            for k, b in rows[i].items():
                row[k] = row.get(k, 0) + (-a*b)//pivot
            # The rounding error has row sums in absolute value at most size-1.
            row[j] -= size-1
            heappush(queue, (len(row), j))
        rows[i].clear()


def check_unit_paths():
    """Lower bound on S + 10 |M|^2 by a stress on unit quaternions."""
    from collections import Counter
    from itertools import product
    from pathlib import Path
    lines = iter(Path(__file__).with_name("averaged_unit_paths.txt").read_text().splitlines())
    scale = 10**8
    for direction in "abcd":
        axis, price, n, edges = next(lines).split()
        assert axis == direction and int(price) == 20
        words, diagonal = [], []
        for _ in range(int(n)):
            word, weight = next(lines).split()
            assert set(word.lower()) <= set("abcd")
            assert displacement(word) == displacement(direction*2)
            words.append(word)
            diagonal.append(int(weight))
        assert len(set(words)) == len(words)
        assert 100*sum(diagonal) > 2*402*scale
        count = Counter()
        for bits in product(range(2), repeat=4):
            path = "".join(c for c, t in zip("abcd", bits) if t)
            count[words.index(reduce_path(path + direction*2 + inverse_path(path)))] += 1
        matrix = [{i: -b} for i, b in enumerate(diagonal)]
        for i, a in count.items():
            for j, b in count.items():
                matrix[i][j] = matrix[i].get(j, 0) + 20*(scale//256)*a*b
        charges = Counter()
        for _ in range(int(edges)):
            i, j, weight = map(int, next(lines).split())
            assert 0 <= i < j < len(words) and weight >= 0
            key = elementary_step(words[i], words[j])
            charges[key] += weight
            for u, v in ((i, j), (j, i)):
                matrix[u][u] += weight
                matrix[u][v] = matrix[u].get(v, 0) - weight
        assert max(charges.values()) <= scale
        check_sparse_positive([{j: x*10**10 for j, x in row.items()} for row in matrix])
    assert next(lines, None) is None


def check_path_graphs():
    verify_graphs(PATH_GRAPHS, 114, local=False)
    verify_graphs(EDGE_GRAPHS, 29, local=True)
    rate, tile = Q(724, 1000), Q(8, 5)
    lower = rate*PI_LOWER - 2*dual(rate) - tile*dual(rate/tile)
    assert lower > Q(15558, 10000)
    assert Q(83, 100)*lower > Q(5158, 4000)
    assert Q(83, 100)*rate < Q(29, 40)
    assert Q(83, 100)*(tile+12*Q(114, 100)) < Q(127, 10)
    assert rate*PI_LOWER - 2*dual(rate) - 2*dual(rate/2) > Q(159, 100)


def check_circle_projection():
    """Chord errors on fine links versus ordered path errors on four means."""
    from itertools import product

    axes = np.eye(4, dtype=int)
    for i, j in pairs:
        edges = {}
        z = np.zeros(4, dtype=int)
        rows = []
        for u, k in [(z, i), (2*axes[i], j), (2*axes[j], i), (z, j)]:
            for t in product(range(2), repeat=4):
                connector = [a+1 for a in range(4) if t[a]]
                word = connector + [k+1]*2 + [-v for v in reversed(connector)]
                reduced = []
                for x in word:
                    if reduced and reduced[-1] == -x:
                        reduced.pop()
                    else:
                        reduced.append(x)
                pos = u.copy()
                row = []
                for x in reduced:
                    a = abs(x)-1
                    if x < 0:
                        pos -= axes[a]
                    row.append(edges.setdefault((tuple(pos), a), len(edges)))
                    if x > 0:
                        pos += axes[a]
                assert np.array_equal(pos, u+2*axes[k])
                rows.append(row)
        m = np.zeros((64, len(edges)), dtype=object)
        for t, row in enumerate(rows):
            for e in row:
                m[t, e] += 1
        check_positive(321*16*np.eye(64, dtype=object) - 100*(m @ m.T), 1600)


@lru_cache(None)
def walk3(n, shift):
    """Integer nearest-neighbor walk counts on Z^3."""
    x, y, z = shift
    return sum(
        comb(n, m)*walk2(m, x, y)*binom(n-m, n-m+z)
        for m in range(x+y, n-z+1, 2)
    )


@lru_cache(None)
def green3(k, shift):
    return sum(
        walk3(n, shift)*6**(k-n-1)
        for n in range(sum(shift), k, 2)
    )


def check_sheet(k=256):
    """Dirichlet comparisons for all positions of a transverse sheet bit."""
    from itertools import combinations, product

    assert k == 256
    den = 6**k
    ret = walk3(k, (0, 0, 0))
    a, b, c = (green3(k, d) for d in [(0, 0, 0), (2, 0, 0), (2, 2, 0)])
    assert 100*(a+2*b+c) <= 38*den
    assert 1000*(3*(a-c)+8*ret) <= 226*3*den
    assert 10000*(3*(a-2*b+c)+4*ret) <= 1955*3*den

    def test(rows, weights, cost):
        def entry(e, f):
            return sum(
                s*t*green3(k, tuple(sorted(map(abs, u-v), reverse=True)))
                for s, u in zip([1,-1], e) for t, v in zip([1,-1], f)
            )

        g = np.array([[entry(e, f) for e in rows] for f in rows], dtype=object)
        # All rows are one or two steps in one coordinate.
        assert all(sorted(map(abs, u-v)) in ([0,0,1], [0,0,2]) for u, v in rows)
        # Bound G <= cost/2 W^(-1), allowing for the positive tail.
        cap = np.array([cost*den/(w*2) for w in weights])
        u = 3*g + 4*ret*len(rows)*np.eye(len(rows), dtype=object)
        check_positive(np.diag(np.array([int(t*3) for t in cap],dtype=object))-u,3*den)

    for m in (1, 2, 3):
        q = 2**m
        for i,j in combinations(range(3),2):
            t, u = 2*np.eye(3,dtype=int)[[i,j]]
            x = np.array([t*0, t, t+u, u])[:,None] + np.array(
                list(product(*[[0,1] if t < m else [0] for t in range(3)]))
            )
            e = list(zip(x.reshape(-1,3), np.roll(x,-1,axis=0).reshape(-1,3)))
            w = [Q(1,4*q)]*len(e)
            if m == 1:
                test(e[:q],w[:q],Q(131,1000))
                h = Q(1,4) if i == 0 else Q(1,2)
                test(e+list(x),w+[h/4]*4,Q(225 if i==0 else 237,1000))
            else:
                test(e,w,Q(14,100))
    lam = Q(289,100)
    low = lam*PI_LOWER-4*dual(lam/4)-3*Q(465,100)*dual(lam/Q(465,100))
    assert low > Q(518,100)

if __name__ == "__main__":
    check_circle_projection()
    check_sheet()
    check_lower_boundary()
    check_ridge()
    print("Circle projection and three-dimensional sheet comparisons verified")
    check_unit_paths()
    check_path_graphs()
    print("All four ordered path graphs and the high-angle calibration verified")
    for pair in pairs:
        check_projection(pair)
        check_joint(pair)
        check_strips(pair)
        print(f"Plane {pair}, infinite curl projection, point columns and strip estimate verified")
    check_rows()
    print(f"{len(ROWS)} angular and energy intervals verified, lower bound 3.78")
    check_slab()
    check_fourth()
    check_trial()
    check_surfaces()
    print("All three incidence patterns, trial gap and averaged surfaces verified")
