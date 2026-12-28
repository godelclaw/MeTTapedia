"""Cross-check Boolean slices, signed interpolation and shortest passing sets."""

from collections import Counter
from itertools import permutations, product
from math import comb
from random import Random


def subsets(s):
    t = s
    while True:
        yield t
        if not t:
            break
        t = (t - 1) & s


def mobius(a):
    x = list(a)
    for i in range(len(x).bit_length() - 1):
        for j in range(len(x)):
            if j >> i & 1:
                x[j] -= x[j ^ (1 << i)]
    return x


def covers(x, m):
    return all(
        any(x >> (i * m + j) & 1 for j in range(m))
        and any(x >> (j * m + i) & 1 for j in range(m))
        for i in range(m)
    )


def accepts(x, m):
    # Evaluate the arithmetic circuit directly on a Boolean input.
    if not covers(x, m):
        return False
    if any(
        (x >> (i * m + j) & 1) and (x >> (i * m + k) & 1)
        for i, j, k in product(range(m), repeat=3)
        if j != k
    ):
        return False
    v = [int(i == 0) for i in range(m)]
    visited = [0] * m
    for _ in range(m):
        visited = [a + b for a, b in zip(visited, v)]
        v = [sum(v[i] * (x >> (i * m + j) & 1) for i in range(m)) for j in range(m)]
    return all(visited)


def cycles(m):
    # Ground truth uses circular orders rooted at zero.
    for seq in permutations(range(1, m)):
        word = (0,) + seq
        yield sum(1 << (m * i + j) for i, j in zip(word, word[1:] + (0,)))


def cube(m):
    masks = range(1 << (m * m))
    h = {
        sum(1 << (i * m + j) for i, j in enumerate(perm))
        for perm in permutations(range(m))
    }
    c = set(cycles(m))
    a = [int(accepts(x, m)) for x in masks]
    assert {x for x in masks if a[x]} == c
    for seq, target in ((a, c), ([int(covers(x, m)) for x in masks], h)):
        b = mobius(seq)
        for x in masks:
            if x.bit_count() <= m:
                assert b[x] == int(x in target)
    return len(masks)


def price(w):
    return sum(1 << t.bit_count() for t in range(len(w)) if w[t])


def balances(w, d, p):
    return sum(a for t, a in enumerate(w) if d & t == d) % p == 1


def folded(exponents, t):
    return tuple(int(bool(e)) if t >> i & 1 else e for i, e in enumerate(exponents))


def masks():
    # Check every signed schedule over two finite fields on three variables.
    # A missing lower equation cannot be hidden on the minimum layer.
    count = 0
    for p in (2, 3):
        for w in product(range(p), repeat=8):
            good = {d for d in range(8) if balances(w, d, p)}
            for d in range(8):
                exp = tuple(1 + ((d >> i) & 1) for i in range(3))
                value = sum(a for t, a in enumerate(w) if sum(folded(exp, t)) == 3)
                assert (value % p == 1) == (d in good)
            family = {d for d in good if set(subsets(d)) <= good}
            if family:
                assert len(family) + sum(bool(a) for a in w) <= price(w) + 1
                if len(family) == price(w):
                    assert sum(w) == 1
                    assert family == set(subsets(w.index(1)))
            count += 1
    return count


def filters(n):
    rng = Random(1703)
    result = 0
    for _ in range(64):
        family = set()
        for i in range(rng.randrange(1, 12)):
            family.update(subsets(rng.randrange(1 << n)))
        beta = [int(d in family) for d in range(1 << n)]
        for i in range(n):
            for d in range(1 << n):
                if not d >> i & 1:
                    beta[d] -= beta[d | 1 << i]
        assert all(not a or d in family for d, a in enumerate(beta))
        assert price(beta) <= sum(2 ** d.bit_count() for d in family)
        for _ in range(60):
            e = tuple(rng.randrange(5) for i in range(n))
            d = sum(1 << i for i, x in enumerate(e) if x > 1)
            support = sum(bool(x) for x in e)
            k = rng.randrange(n + 1)
            if support <= k and d not in family:
                continue
            table = Counter()
            for t, a in enumerate(beta):
                if a:
                    g = folded(e, t)
                    if sum(g) == k:
                        table[g] += a
            expected = {folded(e, (1 << n) - 1): 1} if k == support else {}
            assert {g: a for g, a in table.items() if a} == expected
            result += 1
    return result


def adversaries():
    # Multiplicity on a smaller support can masquerade as degree two.
    # x*y + x^2 - x has the same Boolean values as x*y.
    assert all(x * y + x * x - x == x * y for x, y in product(range(2), repeat=2))
    assert folded((2, 0), 0) == (2, 0) and sum(folded((2, 0), 1)) == 1
    # Admitting masks outside the family can be cheaper.
    for n in range(2, 11):
        assert sum(comb(n, j) * 2**j for j in range(n)) == 3**n - 2**n > 2**n
    # Pointwise correctness does not force a polynomial identity.
    # The two inconsistent equations x=0 and 1-x=0 have this discrepancy.
    assert all(x + (1 - x) * (1 - x) == 1 for x in range(2))
    assert 2 + (1 - 2) * (1 - 2) != 1


if __name__ == "__main__":
    print("graphs", sum(cube(m) for m in range(1, 5)))
    print("weighted schedules", masks())
    print("low-degree tests", sum(filters(n) for n in range(1, 9)))
    adversaries()
