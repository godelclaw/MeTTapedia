"""Exact controls for rank partitions. Python 3.10+ with assertions enabled."""

from collections import Counter
from itertools import combinations, permutations, product


def coefficients(terms):
    total = Counter()
    for degree, coeff in terms:
        total[degree] += coeff
    return tuple(sorted((d, v) for d, v in total.items() if v))


def determinant(rows, cols):
    """Leibniz formula over integer Laurent polynomials, with exponent entries."""
    terms = []
    for p in permutations(cols):
        inversions = sum(a > b for i, a in enumerate(p) for b in p[i + 1 :])
        terms.append((sum(row[j] for row, j in zip(rows, p)), (-1) ** inversions))
    return coefficients(terms)


def ratio_cover(rows):
    # For each possible pivot triple, collect all four signed cofactors.
    cols = range(4)
    for pivot in combinations(rows, 3):
        leading = []
        for j in cols:
            poly = determinant(pivot, [i for i in cols if i != j])
            d, b = poly[0]
            leading.append((d, (-1) ** j * b))
        pairs = set()
        for row in rows:
            weights = [x + a for x, (a, _) in zip(row, leading)]
            first = {j: leading[j][1] for j in cols if weights[j] == min(weights)}
            assert sum(first.values()) == 0
            j = min(i for i, b in first.items() if b > 0)
            k = min(i for i, b in first.items() if b < 0)
            assert row[j] - row[k] == leading[k][0] - leading[j][0]
            assert any(r[j] - r[k] != row[j] - row[k] for r in rows)
            pairs.add((j, k))
        assert 3 <= len(pairs) <= 4


def sharp(rows):
    assert all(r[0] == 0 for r in rows) and len(set(rows)) == len(rows)
    columns = range(4)
    freq = max(
        max(Counter(r[i] - r[j] for r in rows).values())
        for i, j in combinations(columns, 2)
    )
    assert freq == 2
    count = 0
    for triple in combinations(rows, 3):
        minors = [determinant(triple, cols) for cols in combinations(columns, 3)]
        assert any(minors)
        count += sum(map(bool, minors))
    assert all(not determinant(quad, columns) for quad in combinations(rows, 4))
    # Every class has at most two rows and arbitrary pairs suffice.
    assert (len(rows) + 1) // 2 == 3
    print(len(rows), "rows, nonzero minors of order three", count)
    assert cover_number(rows) == 3
    ratio_cover(rows)
    return count


def translate(p, u, q, v):
    return coefficients(
        (i + s, a) for poly, s in ((p, u), (q, v)) for i, a in enumerate(poly)
    )


def signs():
    # Allow negative powers, unequal leading magnitudes and cancellations
    # between later coefficients and the other leading term.
    polys = list(product((1, 2), (-1, 0, 1), (-1, 0, 1)))
    shifts = range(-4, 5)
    n = 0
    for p, r in product(polys, repeat=2):
        q = tuple(-a for a in r)
        seen = set()
        for u, v in permutations(shifts, 2):
            out = translate(p, u, q, v)
            assert out[0] == (min(u, v), p[0] if u < v else q[0])
            assert out not in seen
            seen.add(out)
            n += 1
    print("Distinct-shift pairs checked", n)
    assert translate([1], 0, [1], 1) == translate([1], 1, [1], 0)
    assert translate([1], 0, [-1], 0) == translate([1], 1, [-1], 1)
    # Arbitrary scalar factors defeat the partition theorem even in rank two.
    rows = [(1, t, t + 1) for t in range(1, 8)]
    assert all(x + y == z for x, y, z in rows)
    for a, b in combinations(rows, 2):
        for i, j in combinations(range(3), 2):
            assert a[i] * b[j] != a[j] * b[i]


def rank_two_controls():
    # Normalize row zero and column zero to ones by Laurent monomial scaling.
    cases = 0
    for a, b, c, d in product(range(-4, 5), repeat=4):
        rows = [(0, 0, 0), (0, a, b), (0, c, d)]
        terms = determinant(rows, range(3))
        singular = len(set(rows)) < 3 or len(set(zip(*rows))) < 3
        assert (not terms) == singular
        for characteristic in (2, 3, 5):
            assert all(v % characteristic == 0 for _, v in terms) == singular
        cases += singular
    assert cases == 409
    print("Normalized triples in four characteristics, singular", cases)

    border = [(0, 0, 0, 0), (0, 0, 1, 1), (0, 1, 0, 1), (0, 1, 1, 0)]
    assert determinant(border, range(4)) == ((0, -2), (1, 6), (2, -6), (3, 2))
    assert determinant(border[:3], range(3)) == ((0, -1), (1, 2), (2, -1))


def cover_number(rows):
    # A test may use any distinct pair of globally nonparallel columns.
    tests = set()
    for j, k in combinations(range(4), 2):
        groups = {}
        for i, row in enumerate(rows):
            ratio = row[j] - row[k]
            groups[ratio] = groups.get(ratio, 0) | (1 << i)
        if len(groups) > 1:
            tests.update(groups.values())
    full = (1 << len(rows)) - 1
    seen = {0}
    for size in range(1, len(rows) + 1):
        seen = {u | t for u in seen for t in tests}
        if full in seen:
            return size
    return None


def cycle_controls():
    # The first four and last four variables are ordered cyclically.
    # These are exponent sums from the two lists in the cycle proof.
    tested = same_support = singular = 0
    for a, b, c, d, w, x, y, z in product(range(1, 5), repeat=8):
        rows = [(0, 0, a, w), (x, 0, 0, b), (c, y, 0, 0), (0, d, z, 0)]
        plus = [a, b, c, d, w + y, x + z, a + x + y, b + y + z, c + w + z, d + w + x, a + b + c + d]
        minus = [w, x, y, z, a + c, b + d, a + b + y, a + d + x, b + c + z, c + d + w, w + x + y + z]
        out = coefficients([(q, 1) for q in plus] + [(q, -1) for q in minus])
        assert out == determinant(rows, range(4))
        tested += 1
        singular += not out
        if set(plus) != set(minus):
            continue
        if not (a != w and b != x and c != y and d != z):
            continue
        same_support += 1
        assert any(
            len({s - t for s, t in zip(row, rows[(i + 1) % 4])}) < 4 for i, row in enumerate(rows)
        )
        if not out:
            assert cover_number(rows) <= 3
    assert (tested, singular, same_support) == (65536, 1292, 316)
    print("Cyclic arrays, singular, equal supports with distinct pairs",
          tested, singular, same_support)

    # A tie for minimum weight alone cannot certify singularity.
    rows = [(0, 0, 1, 2), (3, 0, 0, 4), (5, 6, 0, 0), (0, 7, 8, 0)]
    assert determinant(rows, range(4))
    # Permuting rows or translating individual rows and columns preserves ranks.
    for sign in (-1, 1):
        shifted = [[sign * r[j] + i - j**2 for j in range(4)]
                   for i, r in enumerate(reversed(rows))]
        assert determinant(shifted, range(4))


if __name__ == "__main__":
    five = [(0, 3, 1, 4), (0, 1, 3, 4), (0, 2, 4, 8), (0, 4, 2, 8), (0, 3, 2, 6)]
    assert sharp(five) == 40
    sharp([(0, *p) for p in permutations(range(3))])
    signs()
    rank_two_controls()
    cycle_controls()
