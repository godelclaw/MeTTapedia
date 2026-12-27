"""Direct evaluation on all block-preserving permutations at ten letters."""

from itertools import permutations
from math import prod
from random import Random

from subsets import determinant, rank, sign


def seed(x):
    return int(all(v < 2 or v == i for i, v in enumerate(x) if i >= 2))


def product_test(a):
    s = [(x, sign(x)) for x in permutations(range(5)) if seed(x)]
    assert len(s) == 26
    target = [[0] * 25 for _ in range(25)]
    mask = [[0] * 25 for _ in range(25)]
    for x, sx in s:
        for y, sy in s:
            p = x + tuple(j + 5 for j in y)
            i, j = x[0] * 5 + y[0], x[1] * 5 + y[1]
            assert sign(p) == sx * sy
            target[i][j] += 1
            mask[i][j] += sign(p) * prod(a[u][v] for u, v in enumerate(p))
    return target, mask


def check():
    rng = Random(72)
    a = [
        [rng.choice([-5, -4, -3, -2, -1, 1, 2, 3, 4, 5]) for _ in range(10)]
        for _ in range(10)
    ]
    target, mask = product_test(a)
    for i in range(10):
        for j in range(10):
            if (i < 5) != (j < 5):
                a[i][j] = rng.randrange(-100, 101)
    assert product_test(a) == (target, mask)
    single = [
        [
            sum(1 for x in permutations(range(5)) if x[:2] == (i, j) and seed(x))
            for j in range(5)
        ]
        for i in range(5)
    ]
    assert determinant(single) == 8 and determinant(target) == 8**10
    assert target == [
        [single[i // 5][j // 5] * single[i % 5][j % 5] for j in range(25)]
        for i in range(25)
    ]
    assert rank(mask, 101) == 4
    a[6] = [0] * 10
    assert rank(product_test(a)[1], 101) == 0
    for p in (2, 3, 5, 7, 101):
        s, r = rank(target, p), rank(mask, p)
        assert s == (4 if p == 2 else 25) and r <= 4
        print(p, s, r)


if __name__ == "__main__":
    check()
