"""Independent finite tests using permutations, with all counts unnormalized."""

from collections import Counter
from functools import lru_cache
from itertools import combinations_with_replacement, permutations, product


@lru_cache(None)
def orders(n):
    return tuple(permutations(range(n)))


def prices(points):
    return tuple(
        min(a * x + b * y for x, y in points)
        for a, b in [(1, 0), (0, 1), (1, 1), (1, 2)]
    )


def corners(bounds):
    # Lower corners of x>=A, y>=B, x+y>=C, x+2y>=D in doubled units.
    A, B, C, D = bounds
    yield 2 * A, max(2 * B, 2 * (C - A), D - A)
    yield 2 * max(A, C - B, D - 2 * B), 2 * B
    if 2 * C - D >= A and D - C >= B:
        yield 2 * (2 * C - D), 2 * (D - C)


def check(points, bounds):
    assert all(r >= b for r, b in zip(prices(points), bounds))
    for x, y in corners(bounds):
        assert not x % 2 and not y % 2
        assert (x // 2, y // 2) in points


def arbitrary(n):
    total = 0
    for i, j in product(range(n + 1), repeat=2):
        u = [x < i for x in range(n)]
        v = [y < j for y in range(n)]
        inside = [(x, y) for x in range(n) for y in range(n) if u[x] == v[y]]
        flags = {z: 1 << k for k, z in enumerate(inside)}
        masks = [sum(flags.get(z, 0) for z in enumerate(t)) for t in orders(n)]
        for bad in range(1 << len(inside)):
            points = {(n - m.bit_count(), (m & bad).bit_count()) for m in masks}
            check(points, prices(points))
            total += 1
    return total


def histogram(a, b):
    n = len(a)
    A = Counter(a)
    B = Counter(b)
    P = Counter(c for c, _ in a)
    Q = Counter(c for c, _ in b)
    delta = Counter()
    for c, t in A.keys() | B.keys():
        delta[c] += abs(A[c, t] - B[c, t])
    return (
        sum((P - Q).values()),
        max(0, max((P[c] + Q[c] + d) // 2 - n for c, d in delta.items())),
        sum((A - B).values()),
        max(delta.values()),
    )


def signatures(n, witness):
    total = 0
    alphabet = list(product(range(3), range(2)))
    rows = list(combinations_with_replacement(alphabet, n))
    for a, b in combinations_with_replacement(rows, 2):
        costs = [[(int(c != d), int(c == d and s != t)) for d, t in b] for c, s in a]
        points = set()
        for p in orders(n):
            x = y = 0
            for i, j in enumerate(p):
                r, s = costs[i][j]
                x += r
                y += s
            points.add((x, y))
        h = histogram(a, b)
        check(points, h)
        total += 1
        if len(witness) < 4:
            for r, s in product(range(n + 1), repeat=2):
                bad = [
                    i
                    for i, (l, k) in enumerate(zip((r, s, r + s, r + 2 * s), h))
                    if l < k
                ]
                if len(bad) == 1:
                    witness.setdefault(bad[0], (a, b, (r, s), h))
    return total


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    print("Arbitrary relations", [arbitrary(n) for n in range(1, 5)])
    witness = {}
    print("Histograms", [signatures(n, witness) for n in range(1, 6)])
    for i in range(4):
        print(i, witness[i])
