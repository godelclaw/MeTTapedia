"""Direct tests of the sign formulas, exchanges and cut ranks."""

from math import comb, prod
from itertools import permutations, product


def sign_test(n):
    m = 2 ** (n - 1)
    rows = list(range(n))
    vectors = [(1,) + x for x in product((1, -1), repeat=n - 1)]
    weights = [prod(x) for x in vectors]
    for u in product(rows, repeat=n):
        target = int(len(set(u)) == n)
        a = sum(c * prod(v[i] for i in u) for c, v in zip(weights, vectors))
        assert a == m * target
        for q in (3, 5, 9, 15):
            assert (a * pow(m, -1, q)) % q == target
    assert sum(comb(n, k) for k in range(0, n + 1, 2)) == m


def tensor_weight(x):
    return 1 + int(set(x[:2]) == {0, 1} and set(x[4:6]) == {4, 5})


def check_ratios(rows, i):
    seen = {}
    for x, v in rows.items():
        y = list(x)
        y[i], y[i + 1] = y[i + 1], y[i]
        w = rows[tuple(y)]
        c, d = seen.setdefault(x[i : i + 2], (v, w))
        if c * w != d * v:
            return False
    return True


def rank(data):
    pivots = {}
    for record in data.values():
        x = {i: v % 7 for i, v in record.items()}
        while x:
            i = min(x)
            value = x[i]
            if i not in pivots:
                pivots[i] = {k: (v * pow(value, -1, 7)) % 7 for k, v in x.items()}
                break
            for k, v in pivots[i].items():
                x[k] = (x.get(k, 0) - v * value) % 7
                if not x[k]:
                    del x[k]
    return len(pivots)


def cut(rows, k):
    # Group the injective prefixes by the set of letters they use.
    blocks = {}
    for x, v in rows.items():
        block = blocks.setdefault(tuple(sorted(x[:k])), {})
        block.setdefault(x[:k], {})[x[k:]] = v
    return sum(rank(b) for b in blocks.values())


def weighted():
    rows = {x: tensor_weight(x) for x in permutations(range(8))}
    assert all(check_ratios(rows, i) for i in (0, 2, 4, 6))
    assert not check_ratios(rows, 1)
    widths = [cut(rows, k) for k in range(0, 9, 2)]
    assert widths == [1, 28, 76, 28, 1]
    print("Weighted example over F7", widths, sum(widths))


if __name__ == "__main__":
    for n in range(1, 7):
        sign_test(n)
    print("All maps through size six and four odd moduli passed.")
    weighted()
