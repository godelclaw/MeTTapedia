"""Independent enumeration of profile prices, capacities, changes and tensor laws."""
from fractions import Fraction as F
from itertools import product

from atoms import laws, prices, relax, subsets


def profile(rows, m, largest=False):
    x = set(range(len(rows)))
    z = set(range(m))
    a, w = [F()]*len(rows), [F()]*m
    while x:
        order = sorted(x)
        rate, choices = prices([rows[i] & z for i in order])
        i = (max if largest else min)(choices, key=len)
        chosen = {order[j] for j in i}
        offers = choices[i]
        for j in chosen:
            a[j] = rate
        for j in offers:
            w[j] = rate
        x -= chosen
        z -= offers
    assert all(min(w[j] for j in r) == a[i] for i, r in enumerate(rows))
    return a, w


def curve(rows, w):
    n = len(rows)
    cuts = [(len(u), len(frozenset().union(*(rows[i] for i in u))))
            for u in subsets(tuple(range(n)))]
    for k in set(w) | {0, 1, 2, 3}:
        value = sum(max(price-k, 0) for price in w)
        assert value == max(i-k*j for i, j in cuts)
    return cuts


def costs(rows, m, cuts):
    n = len(rows)
    assignments = [(max(a.count(j) for j in range(m)),
                    sum(j not in rows[i] for i, j in enumerate(a)))
                   for a in product(range(m), repeat=n)]
    for k in range(1, n+1):
        if k*m >= n:
            optimum = min(edits for load, edits in assignments if load <= k)
            assert optimum == max(i-k*j for i, j in cuts)


def check():
    total = added = visible = hidden = 0
    for n, m in ((2, 3), (3, 3), (4, 3)):
        for rows in laws(n, m):
            a, w = profile(rows, m)
            assert (a, w) == profile(rows, m, True)
            costs(rows, m, curve(rows, w))
            total += 1
            for i, row in enumerate(rows):
                for j in set(range(m))-row:
                    new = relax(rows, (i, j))
                    b, v = profile(new, m)
                    assert ((a, w) == (b, v)) == (a[i] <= w[j])
                    assert (sorted(w) == sorted(v)) == (a[i] <= w[j])
                    added += 1
                    if a[i] > w[j]:
                        visible += 1
                        hidden += all(sum(max(t-k, 0) for t in w) == sum(
                            max(t-k, 0) for t in v) for k in range(n+1))
    print(total, "instances,", added, "extensions,", visible,
          "changes,", hidden, "hidden at every integer")
    assert hidden


def products():
    checked = 0
    for p, q in product(laws(2, 3), laws(3, 2)):
        rows = [frozenset(2*i+j for i in a for j in b) for a, b in product(p, q)]
        a, b = profile(p, 3)
        c, d = profile(q, 2)
        r, w = profile(rows, 6)
        assert r == [i*j for i in a for j in c]
        assert w == [i*j for i in b for j in d]
        curve(rows, w)
        checked += 1
    print(checked, "product profiles")


if __name__ == "__main__":
    check()
    products()
