"""Independently test all partitions and all degree-at-most-two trials on two trits."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product


GRID = tuple(product(range(3), repeat=2))


def scores():
    # The unit of account is 1/216. The extra factor six clears share denominators.
    for a, b, c, d, e, f in product(range(3), repeat=6):
        if not any((a, b, c, d, e, f)):
            continue
        degree = 2 if d or e or f else int(bool(b or c))
        row = []
        for x, y in GRID:
            val = (a + b*x + c*y + d*x*x + e*x*y + f*y*y) % 3
            dx = (b + 2*d*x + e*y) % 3
            dy = (c + e*x + 2*f*y) % 3
            order = 0 if val else 1 if dx or dy else 2
            row.append(6 * 3**(2-order) * 3**degree * 2**(2-degree))
        yield row


def profiles():
    for t in combinations(range(9), 3):
        collinear = all(sum(GRID[i][j] for i in t) % 3 == 0 for j in (0, 1))
        yield "line" if collinear else "triangle", (t,)
    for a, b, c, d in combinations(range(9), 4):
        for j, k, l in ((b, c, d), (c, b, d), (d, b, c)):
            yield "two pairs", ((a, j), (k, l))


def main():
    if not __debug__:
        raise RuntimeError("Enable Python assertions for this verifier")
    rows = list(scores())
    assert len(rows) == 728
    counts = Counter()
    for kind, blocks in profiles():
        singles = set(range(9)).difference(*blocks)
        low = high = 7*216
        for row in rows:
            single = sum(row[i] for i in singles)
            low = min(low, single + sum(sum(row[i] for i in b)//len(b) for b in blocks))
            high = min(high, single + sum(max(row[i] for i in b) for b in blocks))
        assert low == high == (1458 if kind == "line" else 1512)
        counts[kind] += 1
    assert counts == {"line": 12, "triangle": 72, "two pairs": 378}
    ratio = Fraction(28, 27)
    assert ratio**38 < 4 < ratio**39
    print(dict(counts), "polynomials", len(rows), "factor at 39", float(ratio**39))


if __name__ == "__main__":
    main()
