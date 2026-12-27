"""Audit every generic matrix word for the two small examples."""

from itertools import product
from math import comb, factorial
from fractions import Fraction


def cycle_sign(word):
    seen = set()
    cycles = 0
    for i in range(len(word)):
        if i not in seen:
            cycles += 1
            j = i
            while j not in seen:
                seen.add(j)
                j = word[j]
    return (-1) ** (len(word) - cycles)


def expectation(n, word):
    if any(i != r for i, (r, _) in enumerate(word)):
        return (0, 0)
    x = [j for _, j in word]
    if len(set(x)) != n:
        return (0, 0)
    return 1, cycle_sign(x)


def follow(n, word):
    s = 0
    value = 1
    for i, (row, j) in enumerate(word):
        if i != row or s & (1 << j):
            return (0, 0)
        value *= (-1) ** ((s >> (j + 1)).bit_count())
        s |= 1 << j
    assert s == (1 << n) - 1
    return (1, value)


def rank(data):
    pivots = {}
    for row in data:
        r = list(map(Fraction, row))
        for i, v in enumerate(r):
            if v == 0:
                continue
            if i not in pivots:
                pivots[i] = [x / v for x in r]
                break
            for j, u in enumerate(pivots[i]):
                r[j] -= u * v
    return len(pivots)


def audit(n):
    sparse = {}
    total = 0
    pairs = list(product(range(n), repeat=2))
    for w in product(pairs, repeat=n):
        val = expectation(n, w)
        assert val == follow(n, w)
        total += 1
        if val[0]:
            sparse[w] = val
    assert total == (n * n) ** n
    assert len(sparse) == factorial(n)
    print(n, total, "words", total - len(sparse), "zero")
    print(
        " ".join(
            ("+" if v[1] == 1 else "-") + "".join(str(j + 1) for _, j in w)
            for w, v in sparse.items()
        )
    )
    ranks = []
    for k in range(n + 1):
        a, b = {w[:k] for w in sparse}, {w[k:] for w in sparse}
        for t in (0, 1):
            d = rank([[sparse.get(u + v, (0, 0))[t] for v in b] for u in a])
            assert d == comb(n, k)
        ranks.append(d)
    print(
        "Cut ranks",
        ranks,
        "vertices",
        sum(ranks),
        "edges",
        sum(d * (n - k) for k, d in enumerate(ranks)),
    )


if __name__ == "__main__":
    audit(3)
    audit(4)
