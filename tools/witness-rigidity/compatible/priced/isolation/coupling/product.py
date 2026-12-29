"""Direct Hall subset counts and independent checks of cloned-slot matchings."""
from fractions import Fraction
from itertools import product, combinations
from math import ceil
from width import matched, subsets


def laws(n, m):
    rows = tuple(frozenset(r) for r in subsets(tuple(range(m))) if r)
    return product(rows, repeat=n)


def prices(rows):
    table = {}
    for u in subsets(tuple(range(len(rows)))):
        if u:
            offers = frozenset().union(*(rows[i] for i in u))
            table[u] = (Fraction(len(u), len(offers)), offers)
    best = max(v for v, _ in table.values())
    tight = {u: s for u, (v, s) in table.items() if v == best}
    return best, tight


def relax(rows, *edges):
    return tuple(s | {z for j, z in edges if j == i} for i, s in enumerate(rows))


def transfer():
    comparisons = joint = 0
    for rows in (*laws(2, 3), *laws(3, 3)):
        before, tight = prices(rows)
        safe = []
        for i, s in enumerate(rows):
            for z in set(range(3))-s:
                trial = relax(rows, (i, z))
                after, _ = prices(trial)
                comparisons += 1
                assert after <= before
                assert (after == before) == any(i not in u or z in a for u, a in tight.items())
                if after == before:
                    safe.append((i, z))
        for a, b in combinations(safe, 2):
            trial = relax(rows, a, b)
            after, _ = prices(trial)
            joint += after < before
            assert (after == before) == any(
                all(i not in u or z in t for i, z in (a, b)) for u, t in tight.items())
    print(comparisons, "single extensions,", joint, "joint losses")
    assert joint


def tensor():
    pairs = discounts = 0
    for a, b in product(laws(2, 3), laws(3, 2)):
        rows = [frozenset(2*i+j for i in u for j in v) for u, v in product(a, b)]
        price, _ = prices(rows)
        f = prices(a)[0]
        g = prices(b)[0]
        assert price == f*g
        rel = {(i, j) for i, s in enumerate(rows) for j in s}
        for q in (1, price.denominator):
            p = ceil(price*q)
            d = tuple(range(6))*q
            assert matched(d, range(6), [p]*6, rel)
            assert not matched(d, range(6), [p-1]*6, rel)
        pairs += 1
        discounts += ceil(price) < ceil(f)*ceil(g)
    print(pairs, "independent products,", discounts, "strict rounding discounts")
    assert discounts


if __name__ == "__main__":
    transfer()
    tensor()
