"""Cross-check layer closure against full interpolation matrices."""
from argparse import ArgumentParser
from functools import lru_cache
from itertools import product
from math import comb, prod
from pathlib import Path


def capacities(n, p):
    slots = []
    weight = 1
    while n:
        high = max(0, (n + 1) // p - 1)
        low = n - p * high
        a = min(p - 1, low)
        for size in a, low - a:
            if size:
                slots.append((size, weight))
        n = high
        weight *= p
    return tuple(slots)


class Triangular:
    """One byte per entry, valid for primes through 13.

    The largest entry before reduction is (p-1) + (p-1)**2 < 256.
    Each byte therefore acts independently. The least significant
    nonzero byte is the leftmost nonzero coefficient of a row.
    """

    def __init__(self, p, left, right=0):
        self.p = p
        assert p <= 13
        self.left = left
        self.mask = (1 << (left * 8)) - 1
        self.size = left + right
        self.table = bytes(x % p for x in range(256))
        self.rows = {}

    def mod(self, x):
        return int.from_bytes(x.to_bytes(self.size, 'little').translate(self.table), 'little')

    def reduce(self, row, insert=False):
        while row & self.mask:
            t = ((row & -row).bit_length() - 1) // 8
            a = (row >> (8 * t)) & 255
            if t not in self.rows:
                if insert:
                    self.rows[t] = self.mod(row * pow(a, -1, self.p))
                return t
            row = self.mod(row + (self.p - a) * self.rows[t])
        if insert:
            assert not row
        return None


def matrix(n, p, mode):
    if mode == 'cube':
        points = sorted(range(1 << n), key=int.bit_count)
        return tuple(x.bit_count() for x in points), tuple(
            int.from_bytes(bytes(x & y == y for y in points), 'little') for x in points)
    slots = capacities(n, p) if mode == 'box' else ((n, 1),)
    points = list(product(*(range(a + 1) for a, _ in slots)))

    def weight(x):
        return sum(t * w for t, (_, w) in zip(x, slots))

    points.sort(key=weight)
    assert len(points) <= (n + 1)**2
    return tuple(map(weight, points)), tuple(
        int.from_bytes(bytes(prod(comb(a, b) for a, b in zip(x, y)) % p
                             for y in points), 'little') for x in points)


@lru_cache(maxsize=None)
def get(n, p, mode):
    weights, rows = matrix(n, p, mode)
    groups = [[] for _ in range(n + 1)]
    for w, row in zip(weights, rows):
        groups[w].append(row)
    return weights, groups


def direct(n, p, e, mode='cube'):
    """The first unspanned column is the minimum separating degree.

    Columns are in nondecreasing degree order. If a target row has a
    pivot outside the row span, the first such pivot is where truncated
    ranks first differ. Here n+1 denotes an impossible separation.
    """
    weights, groups = get(n, p, mode)
    sys = Triangular(p, len(weights))
    for w, group in enumerate(groups):
        if (e >> w) & 1:
            for row in group:
                sys.reduce(row, insert=True)
    return tuple(min((weights[piv] for row in group
                      if (piv := sys.reduce(row)) is not None), default=n+1)
                 for group in groups)


@lru_cache(maxsize=None)
def prescribed(n, p, union):
    """Minimum degree for prescribed constant values on each layer.

    Solve all unit right-hand sides at once. The leading column of each
    echelon row must be available whenever that row has nonzero RHS.
    This is also sufficient by back substitution.
    """
    weights, groups = get(n, p, 'box')
    m = len(weights)
    sys = Triangular(p, m, n + 1)
    for w, group in enumerate(groups):
        if (union >> w) & 1:
            for row in group:
                sys.reduce(row | (1 << (8 * (m + w))), insert=True)
    result = [0] * (n + 1)
    for t, row in sys.rows.items():
        right = (row >> (8*m)).to_bytes(n + 1, 'little')
        for w, v in enumerate(right):
            if v:
                result[w] = max(result[w], weights[t])
    return tuple(result)


def recurrent(n, p, e):
    if not n:
        return (int(e & 1),)
    lesser = recurrent(n-2, p, (e >> 1) % (1 << (n-1))) if n >= 2 else ()
    return tuple(n+1 if (e >> j) & 1 else min(
        prescribed(n, p, e | (1 << j))[j],
        lesser[j-1]+1 if 0 < j < n and lesser[j-1] <= n-2 else n+1)
        for j in range(n+1))


def exhaustive():
    tested = symmetric_misses = constant_misses = 0
    for p in (2, 3, 5, 7):
        for n in range(9):
            for e in range(1 << (n+1)):
                raw = direct(n, p, e)
                small = recurrent(n, p, e)
                assert raw == small, (n, p, e, raw, small)
                sym = direct(n, p, e, 'symmetric')
                for j, need in enumerate(raw):
                    tested += 1
                    symmetric_misses += int(need < sym[j])
                    if need <= n:
                        constant = prescribed(n, p, e | (1 << j))[j]
                        constant_misses += int(need < constant)
    assert (tested, symmetric_misses, constant_misses) == (32776, 5457, 3982)
    print(f"degrees={tested} symmetric misses={symmetric_misses} "
          f"constant-target misses={constant_misses}")


def cross_check(path):
    cases = set()
    for line in path.read_text().splitlines():
        p, n, e, d, result = map(int, line.split())
        raw = direct(n, p, e)
        expected = sum(1 << j for j, need in enumerate(raw) if d < need)
        assert result == expected, (line, expected)
        cases.add((p, n, e, d))
    masks = (1, 2, 8, 9, 41, 66, 85, 111)
    wanted = {(p, n, e, d) for p in (2, 3, 5, 7) for n in range(9)
              for e in (range(1 << (n+1)) if n < 6 else masks) for d in range(n+1)}
    assert cases == wanted
    print(f"Lean output verified on {len(cases)} complete closures")


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--compare', type=Path, help='output of ClosureExamples.lean')
    args = parser.parse_args()
    if args.compare:
        cross_check(args.compare)
    else:
        exhaustive()
