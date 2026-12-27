"""An optimal nine-term rational expansion with one local span of dimension three."""

from itertools import product
from fractions import Fraction as Q
from math import prod

order = ((0, 1, 2), (1, 2, 0), (2, 0, 1), (0, 2, 1), (1, 0, 2), (2, 1, 0))
s = (1, 1, 1, -1, -1, -1)
w = (-5, -3, 2, 2, -3, -5)
v = (-3, -5, 2, 2, -3, -5)


def shift(x, i):
    return tuple(a + i * b for a, b in zip(x, s, strict=True))


def mat(x):
    a, b, c, d, e, f = x
    assert all(x) and a * b * c == d * e * f
    return ((1, 1, 1), (1, Q(a, e), Q(d, c)), (Q(b * c, d), c, e))


def vector(m):
    return tuple(prod(m[i][p[i]] for i in range(3)) for p in order)


def rank(words):
    basis = {}
    for word in words:
        x = list(map(Q, word))
        for i in range(len(x)):
            if not x[i]:
                continue
            if i not in basis:
                basis[i] = [u / x[i] for u in x]
                break
            x = [u - x[i] * z for u, z in zip(x, basis[i], strict=True)]
    return len(basis)


def opposite(actual, j):
    # The kth projected tensor is normalized by its first entry.
    words = []
    for factors in actual:
        vectors = [v for i, v in enumerate(factors) if i != j]
        word = [prod(triple) for triple in product(*vectors)]
        words.append(tuple(Q(x, word[0]) for x in word))
    return len(set(words)), rank(words)


def terms():
    for a, b in product((-1, 1), repeat=2):
        c = a * b
        yield -c, (shift(w, -c), shift(w, a), shift(w, b), shift(w, c))
    for a in (-1, 1):
        yield 2, (w, shift(w, a), shift(w, a), w)
        yield -2 * a, (shift(v, a), w, w, w)
    yield -4, (w, w, w, shift(w, -1))


def check():
    actual = []
    for scale, letters in terms():
        blocks = [list(mat(x)) for x in letters]
        assert tuple(vector(b) for b in blocks) == letters
        blocks[0][0] = tuple(Q(scale, 4) * t for t in blocks[0][0])
        assert all(t for b in blocks for r in b for t in r)
        actual.append(tuple(vector(b) for b in blocks))
    dims = tuple(rank(group) for group in zip(*actual, strict=True))
    assert dims == (3, 2, 2, 2) and len(actual) == 9
    projections = [opposite(actual, j) for j in range(4)]
    assert projections == [(8, 7), (9, 8), (9, 8), (9, 8)]
    print("opposite triple counts and ranks", projections)
    for p in product(range(6), repeat=4):
        assert sum(prod(term[i][p[i]] for i in range(4)) for term in actual) == prod(
            s[i] for i in p
        )
    print("terms", len(actual), "ranks", dims, "entries", 6**4)


if __name__ == "__main__":
    check()
