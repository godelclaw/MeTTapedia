"""Direct integer checks on maps, term deletions, signs and skew products."""

from itertools import product, permutations
from math import prod

I = range(3)
maps = list(product(I, repeat=3))
Y = ((1, 1, 1, 1), (1, 1, -1, -1), (1, -1, 1, -1))
four = (((1, -1, -1, 1), (1, -1, 1, -1), (1, 1, -1, -1)), Y, Y)
five = (
    ((1, 1, -1, 0, 0), (1, 0, 0, 1, -1), (-1, 0, 1, 0, 1)),
    ((0, 0, 0, 1, 1), (0, 1, 1, 0, 0), (1, 0, 1, 0, 1)),
    ((1, 1, 1, 0, 0), (1, 0, 0, 1, 1), (0, 1, 0, 1, 0)),
)


def check(data, d):
    n = len(data[0][0])
    for p in permutations(I):
        for slots in permutations(I):
            table = [
                [prod(data[slots[i]][p[u[i]]][r] for i in I) for u in maps]
                for r in range(n)
            ]
            target = [d * int(len(set(u)) == 3) for u in maps]
            assert [sum(col) for col in zip(*table)] == target
            for r in range(n):
                assert any(table[r])
                assert any(
                    sum(col) - col[r] != v for col, v in zip(zip(*table), target)
                )
            for a in range(-10, 11):
                assert all(
                    sum(a * x for x in col) == a * v
                    for col, v in zip(zip(*table), target)
                )


def symmetric(data):
    _, y, z = data
    return all(
        y[i][r] * z[j][r] == y[j][r] * z[i][r]
        for r in range(len(y[0]))
        for i, j in product(I, repeat=2)
    )


def controls():
    vectors = list(product(range(-2, 3), repeat=3))
    for y, z in product(vectors, repeat=2):

        def m(i, j):
            return y[i] * z[j]

        def b(i, j):
            return m(i, j) - m(j, i)

        for p, q, u in permutations(I):
            assert all(
                b(p, q) * m(u, j) == b(u, q) * m(p, j) + b(p, u) * m(q, j) for j in I
            )
        if all(b(i, j) == 0 for i, j in product(I, repeat=2)):
            assert all(
                m(i, j) ** 2 == m(i, i) * m(j, j) for i, j in product(I, repeat=2)
            )
    for m0 in range(-12, 13):
        for p, q, r, s in product([m0, -m0], repeat=4):
            if p * s == q * r:
                assert p + q + r + s in (0, 4 * p)
            else:
                assert abs(p + q + r + s) == 2 * abs(p)
    assert symmetric(four)
    assert not symmetric(five)
    print("27 maps, 36 permutations per formula, deletions and signed scales passed")
    print(len(vectors) ** 2, "pairs of factors passed the skew and square tests")


if __name__ == "__main__":
    check(four, 4)
    check(five, 1)
    controls()
