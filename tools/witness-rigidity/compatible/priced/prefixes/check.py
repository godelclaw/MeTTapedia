"""Cross-check finite residual realizations by exact row reduction and minors."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations, product
from math import prod


def scalar(x, p):
    return x % p if p else Fraction(x)


def decompose(rows, p):
    # A reduced basis, which can contain linear combinations of input rows.
    basis = []
    pivots = []
    for row in rows:
        rem = list(row)
        for j, b in zip(pivots, basis):
            rem = [scalar(a - rem[j] * x, p) for a, x in zip(rem, b)]
        j = next((k for k, x in enumerate(rem) if x), None)
        if j is None:
            continue
        inv = pow(rem[j], -1, p) if p else 1 / rem[j]
        b = [scalar(x * inv, p) for x in rem]
        basis = [[scalar(a - r[j] * x, p) for a, x in zip(r, b)] for r in basis] + [b]
        pivots.append(j)
    coefficients = [[row[j] for j in pivots] for row in rows]
    return coefficients, basis


def build(wordvalues, n, alphabet, p):
    # Every current row has one entry for each possible remaining suffix.
    layers = []
    residual = [[scalar(x, p) for x in wordvalues]]
    for i in range(n):
        size = alphabet ** (n - i - 1)
        rows = [r[x * size : (x + 1) * size] for r in residual for x in range(alphabet)]
        if size == 1:
            left = rows
        else:
            left, residual = decompose(rows, p)
            if not residual:
                residual = [[0] * size]
                left = [[0] for _ in rows]
        layers.append([left[x::alphabet] for x in range(alphabet)])
    return layers


def read(layers, word, p):
    state = [1]
    for layer, x in zip(layers, word):
        state = [
            scalar(sum(a * b for a, b in zip(state, col)), p) for col in zip(*layer[x])
        ]
    (value,) = state
    return value


def minor_rank(rows, p):
    # Independent Leibniz test on the small flattenings.
    for r in range(min(len(rows), len(rows[0])), 0, -1):
        for a in combinations(rows, r):
            for cols in combinations(range(len(a[0])), r):
                value = sum(
                    (-1)
                    ** sum(x > y for i, x in enumerate(order) for y in order[i + 1 :])
                    * prod(row[cols[j]] for row, j in zip(a, order))
                    for order in permutations(range(r))
                )
                if scalar(value, p):
                    return r
    return 0


def check(f, n, d, p):
    layers = build(f, n, d, p)
    widths = [len(layer[0][0]) for layer in layers]
    for word, v in zip(product(range(d), repeat=n), f, strict=True):
        assert read(layers, word, p) == scalar(v, p)
    for i in range(1, n):
        stride = d ** (n - i)
        rows = [f[j : j + stride] for j in range(0, len(f), stride)]
        assert widths[i - 1] == max(1, minor_rank(rows, p))
    return max(widths)


def run():
    for field in (0, 2, 3, 5):
        histogram = Counter(check(f, 3, 2, field) for f in product(range(2), repeat=8))
        assert histogram == {1: 28, 2: 228}
        print("Characteristic", field, "three bits", dict(histogram))
        # Same equality predicate, different observation orders.
        together = [
            int(a == c and b == d) for a, b, c, d in product(range(2), repeat=4)
        ]
        interleaved = [
            int(a == b and c == d) for a, b, c, d in product(range(2), repeat=4)
        ]
        assert check(together, 4, 2, field) == 4
        assert check(interleaved, 4, 2, field) == 2
        neq = [int(i != j) for i in range(3) for j in range(3)]
        assert check(neq, 2, 3, field) == (2 if field == 2 else 3)
        assert check([-5, 0, 1, 7], 1, 4, field) == 1
    # Rational-function factors t^(-1) and t, with a second channel
    # of weight t. The full output is diag(1,t). Specialization drops rank.
    for t in (Fraction(-3), Fraction(1, 5), Fraction(2)):
        rows = [[1 / t * t, 0], [0, t]]
        assert minor_rank(rows, 0) == 2
    assert minor_rank([[1, 0], [0, 0]], 0) == 1
    print("Order, field, single-letter and regular-output checks passed")


if __name__ == "__main__":
    run()
