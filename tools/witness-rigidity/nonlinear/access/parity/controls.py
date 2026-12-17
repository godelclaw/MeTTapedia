"""Exact controls for interpolation and triangular repair. Python 3.10+."""

from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import permutations, product
from math import comb


def scalar():
    print("length, half, best fully supported, best unrestricted")
    for n in range(1, 21):
        # A nonzero ternary coefficient has only a sign to normalize.
        scores = [sum(comb(n, i) for i in range(n + 1)
                      if (n - 2*i + c - t*(-1)**i) % 3 == 0)
                  for c in range(3) for t in (1, -1)]
        half = 1 << (n - 1)
        assert (max(scores) < half) == (n >= 8)
        print(n, half, max(scores), max(half, max(scores)))


def boundaries():
    # The unrestricted product formula fails below 1/2.
    X = range(5)

    def best(f, obs):
        return max(sum((a * obs(x) + b - f(x)) % 11 == 0 for x in X)
                   for a, b in product(range(11), repeat=2))

    assert best(lambda x: x*x, lambda x: x) == 2
    assert best(lambda x: x, lambda x: x*x) == 2
    assert sum(x == y and (x*x - y*y) % 11 == 0 for x, y in product(X, repeat=2)) == 5

    # A bilinear term keeps each slice affine and breaks the product.
    B = list(product(range(2), repeat=2))
    one = max(sum((a*x + b*y + c - (x ^ y)) % 3 == 0 for x, y in B)
              for a, b, c in product(range(3), repeat=3))
    two = sum((x ^ y) == (x+y+y*v) % 3 and (u ^ v) == (u+v+x*u) % 3
              for (x, y), (u, v) in product(B, repeat=2))
    assert (one, two) == (3, 10)
    print("small optima: 5/25 vs 4/25, bilinear: 10/16 vs 9/16")

    # Labels can suppress one bit per block, leaving parity on
    # the rest. Revealing all but one bit can then determine them.
    n = 8
    for omit in range(1, n):
        mask = (1 << n) - 2 - (1 << omit)
        counts = Counter((x & mask, (x >> 1).bit_count() & 1) for x in range(1 << n))
        assert set(counts.values()) == {2}
    assert all(((x & 1) ^ ((x >> 1).bit_count() & 1)) == x.bit_count() & 1
               for x in range(1 << n))


# V = F_3^3. Precompute vector addition and all subspaces.
V = range(27)
E = (1, 3, 9)


def plus(a, b):
    return sum(((a//u + b//u) % 3)*u for u in E)


ADD = [[plus(a, b) for b in V] for a in V]
NEG = [plus(a, a) for a in V]


@cache
def extend(space, v):
    if v in space:
        return space
    return space | frozenset(ADD[u][w] for u in space for w in (v, NEG[v]))


ZERO = frozenset({0})
SPACES = [{ZERO}]
for _ in range(3):
    SPACES.append({extend(D, v) for D in SPACES[-1] for v in V if v not in D})
assert list(map(len, SPACES)) == [1, 13, 13, 1]


def generates(D, cols):
    while True:
        old = D
        for i, u in enumerate(cols):
            if u in D:
                D = extend(D, E[i])
        if D == old:
            return len(D) == 27


def seed(cols):
    return next(i for i, family in enumerate(SPACES)
                if any(generates(D, cols) for D in family))


@cache
def rank(u, v, w):
    D = extend(extend(extend(ZERO, u), v), w)
    return {1: 0, 3: 1, 9: 2, 27: 3}[len(D)]


def triangular():
    # Strictly earlier entries are free. The first column is zero.
    for i, j, k in permutations(range(3)):
        for v in extend(ZERO, E[i]):
            for w in extend(extend(ZERO, E[i]), E[j]):
                a = [0]*3
                a[j], a[k] = v, w
                yield tuple(a)


SHIFTS = sorted(set(triangular()))


def distance(cols):
    x, y, z = (ADD[c] for c in cols)
    return min(rank(x[a], y[b], z[c]) for a, b, c in SHIFTS)


@cache
def block(n, i, v):
    # All n raw coefficients equal v. Group by Hamming weight.
    out = Counter()
    for j in range(n+1):
        p = E[i] if j % 2 == 0 else NEG[E[i]]
        q = (0, v, NEG[v])[(2*j - n) % 3]
        out[ADD[p][q]] += comb(n, j)
    return tuple(out.items())


def maximum(n, cols):
    a = {0: 1}
    for i, v in enumerate(cols):
        b = Counter()
        for x, count in a.items():
            for y, mass in block(n, i, v):
                b[ADD[x][y]] += count*mass
        a = b
    assert sum(a.values()) == 1 << (3*n)
    return max(a.values())


def audit():
    histogram = Counter()
    peaks = {n: [0]*4 for n in (11, 31)}
    for cols in product(V, repeat=3):
        k = seed(cols)
        assert k == distance(cols)
        histogram[k] += 1
        for n, row in peaks.items():
            row[k] = max(row[k], maximum(n, cols))
    print("matrices by minimum rank", sorted(histogram.items()))
    for n, row in peaks.items():
        factor = 2*(1 + 2*Fraction(867, 1000)**(n-1))/3
        for k, count in enumerate(row):
            observed = Fraction(count, 1 << (3*n))
            upper = factor**k / 8
            assert observed <= upper
            print(f"L={n} k={k}: {float(observed):.8f} <= {float(upper):.8f}")


if __name__ == "__main__":
    scalar()
    boundaries()
    audit()
