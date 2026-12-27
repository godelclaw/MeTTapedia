"""Direct menu enumeration and elimination at a single common budget."""

from itertools import combinations, product
from functools import reduce
from operator import or_
from simultaneous import faces, price, rank


def bits(row):
    return sum(int(a) << i for i, a in enumerate(row))


def width(rows):
    # Every subfamily of a private family is private.
    words = sorted(set(map(bits, rows)) - {0})
    for k in range(1, len(words) + 2):
        for selected in combinations(words, k):
            if all(
                w & ~reduce(or_, selected[:i] + selected[i + 1 :], 0)
                for i, w in enumerate(selected)
            ):
                break
        else:
            return k - 1
    raise AssertionError


def options(f, n):
    return [
        t
        for t in product(range(-1, n), repeat=2)
        if sum((a >= 0) << i for i, a in enumerate(t)) in f
    ]


def blocks():
    # 3 denotes a missing entry. The three prices are ordered by inclusion of bits.
    choices = [(0, 0, 1, 2), (0, 1, 2, 3), (1, 3, 3, 1), (3, 3, 3, 3), (0, 2, 2, 1)]

    def test(t, x, y, b):
        if x < 0 or y < 0:
            return False
        cost = t[2 * x + y]
        return cost != 3 and cost & b == cost

    budget = range(4)

    def single(t):
        return [
            [test(t, x, y, b) for y, b in product(range(2), budget)] for x in range(2)
        ]

    n = 0
    for t in product(choices, repeat=2):
        expected = sum(width(single(u)) for u in t)
        for f in faces(2):
            words = options(f, 2)
            union = [
                [
                    any(test(u, i, j, b) for u, i, j in zip(t, x, y))
                    for y, b in product(words, budget)
                ]
                for x in words
            ]
            assert width(union) <= expected
            if 1 in f and 2 in f:
                assert width(union) == expected
            check = []
            for mask in f:
                if mask:
                    check.append(
                        [
                            [
                                all(
                                    test(t[i], x[i], y[i], b)
                                    for i in range(2)
                                    if mask >> i & 1
                                )
                                for y, b in product(product(range(2), repeat=2), budget)
                            ]
                            for x in product(range(2), repeat=2)
                        ]
                    )
            for p in (0, 2, 3):
                assert rank(union, p) == sum(rank(block, p) for block in check)
            n += 1
    assert n == 150
    print("Correlated budgets", n)


def columns(alphabets, f, budgets, le):
    inputs = product(*[(-1, *a) for a in alphabets])
    return [
        [
            any(x >= 0 and t >> i & 1 and le(x, b) for i, x in enumerate(xs))
            for t, b in product(f, budgets)
        ]
        for xs in inputs
        if sum((x >= 0) << i for i, x in enumerate(xs)) in f
    ]


def joins():
    n = 0
    for alphabets in product([(0, 1), (1, 2), (1, 3), (0, 3)], repeat=3):
        for f in faces(3):
            members = [s for s in f if s]
            counts = []
            for s in members:
                options = product(*(a for i, a in enumerate(alphabets) if s >> i & 1))
                counts.append(len({reduce(or_, v) for v in options}))
            a = columns(alphabets, f, range(4), lambda x, b: x & b == x)
            for p in (0, 2, 3):
                assert rank(a, p) == sum(counts)
            n += 1
    assert n == 1280
    print("Inclusion budgets", n)


def common():
    for m in range(1, 4):
        for f in faces(m):
            if not all(1 << j in f for j in range(m)):
                continue
            for le, w in [(lambda x, b: x <= b, m), (lambda x, b: x == b, 2 * m)]:
                a = columns([(0, 1)] * m, f, range(2), le)
                assert width(a) == w
                for p in (0, 2, 3):
                    assert rank(a, p) == 2 * (len(f) - 1)
    f = list(range(8))
    a = columns([(0, 1)] * 3, f, range(2), lambda x, b: x <= b)
    b = price((2, 2, 2), f)
    observed = width(a), rank(a, 0), rank(b, 0)
    assert observed == (3, 14, 26)
    print("Menu and ranks", observed)


if __name__ == "__main__":
    blocks()
    joins()
    common()
