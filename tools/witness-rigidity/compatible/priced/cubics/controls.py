"""Independent exact controls for the five-term rigidity and the cap of three."""

from fractions import Fraction as Q
from itertools import combinations, product
from math import prod


def column(word):
    return [
        prod(x for i, x in enumerate(word) if mask >> i & 1)
        for mask in range(1 << len(word))
    ]


def rank(cols):
    basis = {}
    for c in cols:
        values = list(map(Q, c))
        for i in range(len(values)):
            t = values[i]
            if not t:
                continue
            if i not in basis:
                basis[i] = [x / t for x in values]
                break
            values = [x - t * y for x, y in zip(values, basis[i], strict=True)]
    return len(basis)


def represents(words):
    cols = list(map(column, words))
    target = [0] * (len(cols[0]) - 1) + [1]
    return rank(cols) == rank([*cols, target])


def moments(words, weights):
    rows = zip(*map(column, words), strict=True)
    return [sum(c * v for c, v in zip(weights, row, strict=True)) for row in rows]


def rigidity():
    expected = []
    center = (0, 0, 0)
    for parity in (-1, 1):
        block = [e for e in product((-1, 1), repeat=3) if prod(e) == parity]
        words = [center, *block]
        expected.append(set(words))
        assert rank(list(map(column, words))) == 5
        assert moments(words, [-4, 1, 1, 1, 1]) == [0] * 7 + [4 * parity]
        for z in product((-3, -2, 0, 2, 3), repeat=3):
            assert represents([z, *block]) == (z == center)
    grid = list(product((-1, 0, 1), repeat=3))
    total = eligible = passed = 0
    for tup in combinations(grid, 5):
        total += 1
        if any(max(c.count(i) for i in (-1, 0, 1)) > 2 for c in zip(*tup, strict=True)):
            continue
        eligible += 1
        if represents(tup):
            assert set(tup) in expected
            passed += 1
    assert passed == 2
    print(
        "five-term subsets",
        total,
        "after frequency bound",
        eligible,
        "solutions",
        passed,
    )


def fourth_direction():
    # A third difference in three factors and a first difference in the last.
    terms = [
        ((t, t, t, u), Q(a * b, 6))
        for t, a in zip((-1, 0, 1, 2), (-1, 3, -3, 1), strict=True)
        for u, b in ((0, -1), (1, 1))
    ]
    words, weights = zip(*terms, strict=True)
    assert len(words) == 8 and moments(words, weights) == [0] * 15 + [1]
    print("four available directions permit eight terms")


if __name__ == "__main__":
    rigidity()
    fourth_direction()
