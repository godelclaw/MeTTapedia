"""Exact permutation checks for deficient rows and overlap controls."""
from itertools import combinations, permutations, product
from fractions import Fraction
from math import comb, factorial, perm


def masks(s):
    v = s
    while v:
        yield v
        v = (v-1) & s
    yield 0


def check(n, t):
    full = 2**n-1
    sites = [1 << i for i in range(n)]
    labels = [sum(v) for v in combinations(sites, t)]
    alternatives = [[None, *masks(full ^ a)] for a in labels]
    stops = 2 * (1+2**(t+1)) * factorial(2*t+2) * n
    total = failed = loose = marks = 0
    peak = max(comb(m, t)*(n-m) for m in range(t, n+1))
    for code in product(*alternatives):
        c = {a: b for a, b in zip(labels, code) if b is not None}
        if any(a != b and not a & c[b] for a in c for b in c):
            continue
        total += 1
        holes = [(a, x, y) for a in c for x in sites if a & x
                 for y in sites if c[a] & y and (a ^ x | y) not in c]
        missed = set(holes)
        price = sum(Fraction(1, comb(t+b.bit_count(), t)) for b in c.values())
        loss = peak-sum(n-t-b.bit_count() for b in c.values())
        assert loss >= (1-price)*peak
        assert Fraction(len(holes), perm(stops+t+1, t+1)) <= 2*(t+1)*(1-price)
        for order in permutations(sites):
            first = [0]
            for i in order:
                first.append(first[-1] | i)
            hits = [a for a in c if any((w & a) == a and not w & c[a] for w in first)]
            assert len(hits) <= 1
            failed += not hits
            for w in first:
                early = [a for a in c if (a & w) == a]
                charged = 0
                for a, x, y in holes:
                    if a not in early or c[a] & w != y:
                        continue
                    if [i for i in order if i & (a | y)][-2:] != [y, x]:
                        continue
                    if any(b & ~(a | y) for b in early):
                        loose += bool(hits)
                        continue
                    assert not hits
                    missed.discard((a, x, y))
                    charged += 1
                assert charged <= t+1
                marks += charged
        assert not missed
    print(n, t, total, "systems,", failed, "failed orders,", marks, "charges,",
          loose, "false charges without excluding other early rows")


if __name__ == "__main__":
    for t in (1, 2, 3):
        check(4, t)
