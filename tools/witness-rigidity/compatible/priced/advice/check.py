"""Exhaustive comparisons of direct generation and the subspace formula over F2."""

from collections import Counter
from itertools import combinations, combinations_with_replacement, product
from math import comb


def spaces(n, k):
    """Unique echelon basis with the highest nonzero bit as pivot."""
    for pivots in combinations(range(n), k):
        free = [
            (i, j) for i, p in enumerate(pivots) for j in range(p) if j not in pivots
        ]
        for bits in product(range(2), repeat=len(free)):
            rows = [1 << i for i in pivots]
            for (i, j), bit in zip(free, bits):
                rows[i] |= bit << j
            yield tuple(rows)


def span(rows):
    elements = [0]
    for x in rows:
        if x not in elements:
            elements += [x ^ z for z in elements]
    return frozenset(elements)


def coordinate(x, y):
    return x & y


def truncated(x, y):
    # F2[t] modulo t^4
    z = 0
    for i in range(4):
        if (x >> i) & 1:
            z ^= y << i
    return z & 15


def flat(x, y):
    # Scalar part in bit zero. The other three coordinates have
    # zero products with one another.
    return ((x & 1) * (y & 1)) | (((x & 1) * (y & 14)) ^ ((y & 1) * (x & 14)))


def direct(rows, mul):
    # Work in the quotient by X^3. An entry has a scalar bit and
    # two four-bit coefficients. Discard its freely available scalar.
    # Close under the actual multiplication until no new value appears.
    state = span(rows)
    while True:
        linear = {x >> 4 for x in state}
        additions = {mul(x, y) for x, y in combinations_with_replacement(linear, 2)}
        if additions <= state:
            return frozenset(x for x in state if x < 16)
        state = span(list(state) + list(additions))


def test(mul):
    # A pure four-dimensional target always costs at most four.
    # Exhaust every smaller pool up to an invertible linear change.
    cost = {}
    pools = 0
    for k in range(4):
        for g in spaces(8, k):
            pools += 1
            cost.setdefault(direct(g, mul), k)
    assert pools == 108206
    subspaces = {span(rows): k for k in range(5) for rows in spaces(4, k)}
    assert len(subspaces) == 67
    models = []
    for u, r in subspaces.items():
        square = span([mul(x, y) for x in u for y in u])
        models.append((square, r))
    report = Counter()
    for w, d in subspaces.items():
        measured = min([4] + [m for v, m in cost.items() if w <= v])
        # Number of first coefficients plus the codimension of their
        # product span inside the sum with the requested subspace.
        predicted = min(
            r + len(span(v | w)).bit_length() - len(v).bit_length() for v, r in models
        )
        assert measured == predicted
        assert d <= comb(measured + 1, 2)
        if mul == flat:
            assert measured == d
        report[d, measured] += 1
    print(
        mul.__name__, pools, "pools,", len(subspaces), "targets", sorted(report.items())
    )
    return report


def main():
    pointwise = test(coordinate)
    test(truncated)
    nilpotent = test(flat)
    assert pointwise[3, 2] > 0 and pointwise[3, 3] > 0 and nilpotent[3, 2] == 0


if __name__ == "__main__":
    main()
