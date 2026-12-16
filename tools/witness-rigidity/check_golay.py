"""Sharpness for disjoint parallel cubes via a ternary [12,6,6] code."""
from collections import Counter
from itertools import combinations, product
from math import prod

from check_interpolation import coefficients
from spins import matrix, pairs, residue

# The diagonal is zero. Read the other coefficients in lexicographic
# order above the diagonal, with the constant term first.
FORM = tuple({"0": 0, "+": 1, "-": -1}[c] for c in "0--+--++-+----++")
C = matrix(6, FORM)


def encode(s):
    return s + tuple(residue(sum(a*b for a, b in zip(row, s, strict=True))) for row in C)


def full_words():
    return [w for s in product((1, -1), repeat=6) if 0 not in (w := encode(s))]


def bits(w):
    return sum((s == -1) << i for i, s in enumerate(w))


def main():
    for i, j in product(range(6), repeat=2):
        if sum(C[i][k]*C[k][j] for k in range(6)) != 5*(i == j):
            raise AssertionError("conference matrix")
    enumerator = Counter(12-encode(s).count(0) for s in product(range(-1, 2), repeat=6))
    if enumerator != {0: 1, 6: 264, 9: 440, 12: 24}:
        raise AssertionError(enumerator)
    for s in product((1, -1), repeat=6):
        q = residue(sum(C[i][j]*s[i]*s[j] for i, j in pairs(6)))
        if prod(encode(s)[6:]) != q:
            raise AssertionError(("product identity", s))
    words = full_words()
    support = {bits(w) for w in words}
    if len(support) != 24:
        raise AssertionError("wrong number of full words")
    v = [int(x in support) for x in range(4096)]
    degree = max(i.bit_count() for i, a in enumerate(coefficients(v, 3)) if a)
    if degree != 8:
        raise AssertionError(degree)
    columns = list(zip(*words, strict=True))
    for i, col in enumerate(columns):
        if sum(col) or any(sum(x*y for x, y in zip(col, other, strict=True))
                           for other in columns[:i]):
            raise AssertionError(("unbalanced or correlated", i))
    distances = Counter((x ^ y).bit_count() for x, y in combinations(support, 2))
    if distances != {6: 264, 12: 12}:
        raise AssertionError(distances)
    # A parallel decomposition with a free bit toggles all copies of
    # its column and nothing else. Here each column has no other copy.
    if any((x ^ (1 << i)) in support for x in support for i in range(12)):
        raise AssertionError("free singleton")
    print("Weight enumerator", dict(sorted(enumerator.items())))
    print("Full words", len(support), "degree", degree, "pair distances", dict(distances))
    print("Orthogonal columns", len(columns), "minimum parallel branches", len(support))


if __name__ == "__main__":
    main()
