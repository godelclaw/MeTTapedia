"""Independent finite checks for integral marginal projections."""

from itertools import product
from math import comb

X = tuple(range(8))


def subset(x, y):
    return not (x & ~y)


def coefficient(family, s):
    return sum((-1) ** ((u ^ s).bit_count()) for u in family if subset(s, u))


def price(family):
    return sum(abs(coefficient(family, s)) for s in X)


def atom(family, d, x):
    # Recover the sparse distribution by downward substitution in the
    # non-reference moments of a single atom.
    row = [0] * 8
    for s in reversed(X):
        if s in family:
            row[d ^ s] = int(subset(s, d ^ x)) - sum(
                row[d ^ u] for u in X if u != s and subset(s, u)
            )
    return tuple(row)


def matrix(family, d):
    result = []
    costs = []
    for x in X:
        w = atom(family, d, x)
        for s in family:
            for t in X:
                if subset(t, s):
                    assert sum(w[a] for a in X if a & s == t) == int(x & s == t)
        other = [0] * 8
        for s in X:
            other[(d & ~s) | (x & s)] += coefficient(family, s)
        assert tuple(other) == w
        costs.append(sum(map(abs, w)))
        result.append(w)
    assert max(costs) == costs[d ^ 7] == price(family)
    assert (min(map(min, result)) >= 0) == (
        not family or any(all(subset(t, s) for t in family) for s in family)
    )
    return tuple(result)


def compose(a, b):
    # Columns are indexed first.
    cols = []
    for v in b:
        w = [0] * 8
        for x, t in enumerate(v):
            if t:
                for i, u in enumerate(a[x]):
                    w[i] += t * u
        cols.append(tuple(w))
    return tuple(cols)


def histories():
    families = [frozenset(s for s in X if mask >> s & 1) for mask in range(256)]
    families = [
        f for f in families if all(t in f for s in f for t in X if subset(t, s))
    ]
    assert len(families) == 20
    for f in families:
        for t in X:
            trace = frozenset(s for s in f if subset(s, t))
            assert price(trace) <= price(f)
            if t not in f and all(u in f for u in X if u != t and subset(u, t)):
                assert price(trace) == 2 ** t.bit_count() - 1
    mats = {(f, d): matrix(f, d) for f, d in product(families, X)}
    count = fail = 0
    for (f, d), p in mats.items():
        for (h, e), q in mats.items():
            r = mats[f & h, 0]
            m = compose(p, q)
            assert compose(m, p) == m
            assert compose(r, m) == r and compose(m, r) == m
            if d == e:
                assert m == mats[f & h, d]
            fail += int(m != compose(q, p))
            count += 1
    assert fail
    print(len(families), "families,", count, "histories,", fail, "order-sensitive")


def degree():
    # Upward inversion grouped by cardinality, compared with the binomial formula.
    for n in range(1, 41):
        for k in range(n):
            values = [0] * (n + 1)
            for i in reversed(range(k + 1)):
                values[i] = 1 - sum(
                    comb(n - i, j - i) * values[j] for j in range(i + 1, k + 1)
                )
                assert values[i] == (-1) ** (k - i) * comb(n - i - 1, k - i)
            total = sum(comb(n, i) * abs(x) for i, x in enumerate(values))
            if k == n - 1:
                assert total == 2**n - 1
            if k == 6 and n in (7, 10, 20, 40):
                print("n", n, "k", k, "variation", total, "negative", (total - 1) // 2)


def triangle():
    # Three fair bits separately forced to disagree along all three edges.
    # No nonnegative joint law has these pair distributions.
    w = (-1, 1, 1, 0, 1, 0, 0, 0)
    for s in (3, 5, 6):
        for t in X:
            if subset(t, s):
                assert sum(w[a] for a in X if a & s == t) == int(t not in (0, s))
    assert sum(w) == 2
    assert all(any(a & s in (0, s) for s in (3, 5, 6)) for a in X)
    print(
        "Triangle pair laws realized with mass",
        sum(w),
        "and negative part",
        sum(max(-x, 0) for x in w),
    )


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions required")
    histories()
    degree()
    triangle()
