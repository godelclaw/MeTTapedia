"""All labelled proper-colouring cuts through six vertices, including internal edges."""

from fractions import Fraction
from functools import lru_cache
from itertools import combinations, product
from math import gcd


def primitive(values):
    scale = gcd(*values)
    assert scale
    return tuple(x // scale for x in values)


def linear(rows, p):
    """Integer elimination with row gcd reduction over Q, ordinary elimination mod p."""
    basis = {}
    for row in rows:
        for i in range(len(row)):
            a = row[i]
            if not a:
                continue
            if i not in basis:
                basis[i] = row if p else primitive(row)
                break
            ref = basis[i]
            c = ref[i]
            row = tuple(
                (c * u - a * v) % p if p else c * u - a * v
                for u, v in zip(row, ref, strict=True)
            )
    return len(basis)


@lru_cache(None)
def ratios(rows):
    # Repeated and zero columns do not affect rank. Identical rows were already merged.
    bits = 0
    for row in rows:
        bits |= row
    cols = set()
    while bits:
        bit = bits & -bits
        bits ^= bit
        cols.add(tuple(int(bool(row & bit)) for row in rows))
    ranks = [linear(sorted(cols), p) for p in (0, 2, 3)]
    assert max(ranks[1:]) <= ranks[0]
    return tuple(Fraction(len(rows), r) for r in ranks)


def census(n):
    words = list(product(range(3), repeat=n))
    valid = [(1 << len(words)) - 1]
    for i, j in combinations(range(n), 2):
        test = sum(1 << k for k, w in enumerate(words) if w[i] != w[j])
        valid.extend([s & test for s in valid])
    assert len(valid) == 1 << (n * (n - 1) // 2)
    result = []
    for a in range(1, n):
        b = n - a
        width = 3**b
        mask = (1 << width) - 1
        best = [Fraction(0)] * 3
        full = 0
        for bits in valid:
            if not bits:
                continue
            rows = set()
            while bits:
                rows.add(bits & mask)
                bits >>= width
            rows.discard(0)
            full += len(rows) == 3**a
            r = ratios(tuple(sorted(rows)))
            best = [max(c, d) for c, d in zip(best, r, strict=True)]
        result.append(tuple(best))
        print("parts", a, b, "full row count", full, "maxima", *best)
        ratios.cache_clear()
    return tuple(map(max, zip(*result, strict=True)))


if __name__ == "__main__":
    for n in range(2, 7):
        print("overall", n, *census(n))
