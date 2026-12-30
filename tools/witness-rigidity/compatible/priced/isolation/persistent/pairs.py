"""Exact controls for disjoint-pair prices, the integer maximum and missing crosses."""
from fractions import Fraction
from itertools import product
from math import comb


def masks(s):
    v = s
    while v:
        yield v
        v = (v-1) & s
    yield 0


def cliques(n):
    rows = [(a, b) for a in range(2**n) for b in masks(2**n-1-a)]
    cost = [Fraction(1, comb((a | b).bit_count(), a.bit_count())) for a, b in rows]
    adj = [{j for j, (c, d) in enumerate(rows) if a & d and b & c} for a, b in rows]
    total = tight = 0

    def visit(candidates, mass):
        nonlocal total, tight
        assert mass <= 1
        total += 1
        tight += mass == 1
        while candidates:
            i = candidates.pop()
            visit(candidates & adj[i], mass + cost[i])

    visit(set(range(len(rows))), Fraction(0))
    print("sites, set-pair systems, tight", n, total, tight)


def peak(t, d):
    m = t*(d+1)//(t+1)
    return comb(m, t)*(d-m)


def repairs(n, t):
    rows = [a for a in range(2**n) if a.bit_count() == t]
    total = repairs = violations = 0
    for code in product(*[[None, *masks(2**n-1-a)] for a in rows]):
        c = {a: b for a, b in zip(rows, code) if b is not None}
        total += 1
        cost = {a: n-t-b.bit_count() for a, b in c.items()}
        violations += sum(cost.values()) > peak(t, n)
        for k in range(t+1):
            live = set(c)
            paid = set()
            while True:
                bad = {a: {b for b in live if b != a and not b & c[a]} for a in live}
                a = next((a for a in live if len(bad[a]) > k), None)
                if a is None:
                    break
                paid.add(a)
                live -= bad[a]
            assert (k+1)*len(paid)+len(live) <= len(c)
            assert all(any(a != b and not b & c[a] for a in paid) for b in set(c)-live)
            grown = {a: c[a] for a in live}
            for a in live:
                for b in bad[a]:
                    available = b & ~a
                    grown[a] |= available & -available
                    repairs += 1
                assert not a & grown[a] and all(b & grown[a] for b in live-{a})
                assert t + grown[a].bit_count()+cost[a] <= n+k
            assert sum(cost[a] for a in live) <= peak(t, n+k)
    print("sites, t, systems, repairs, violations without repair", n, t, total, repairs, violations)


if __name__ == "__main__":
    for d in range(101):
        for t in range(d+3):
            assert peak(t, d) == max(comb(m, t)*(d-m) for m in range(d+1))
        assert peak(1, d) == d*d//4
    for n in range(5):
        cliques(n)
    for t in (1, 2, 3):
        repairs(4, t)
