"""Independent Möbius transforms of all one-query adversaries through eight bits."""
from collections import Counter
from itertools import combinations
from math import comb

from check_interpolation import coefficients
from check_probe_recovery import budget


def grids(n, d):
    top = (1 << d)-1
    for a, b in ((1, 0), (1, 1), (2, 1), (2, 2)):
        for lost in combinations(range(d), a):
            for gain in combinations(range(d, n), b):
                yield a, b, top ^ sum(1 << i for i in lost+gain), lost


def check(n, d, stats):
    top = (1 << d)-1
    m = n-d
    base = 1 << m
    unit = range(1 << n)

    def monomial(t, x):
        return int(x & t == t)

    def signed(terms):
        return [sum(c*monomial(t, x) for t, c in terms.items()) % 3 for x in unit]

    def support(f):
        return {x for x in unit if f[x]}

    seen = set()
    swaps = []
    for a, b, t, lost in grids(n, d):
        assert t not in seen and t != top
        seen.add(t)
        terms = {top: 1}
        if (a, b) == (2, 1):
            terms.update({t | 1 << i: 1 for i in lost})
        f, g = signed(terms), signed({**terms, t: -1})
        h, k = coefficients(f, 3), coefficients(g, 3)
        assert h[top] == k[top] == 1
        assert {x for x in unit if h[x] != k[x]} == {t}
        assert all(not (h[x] or k[x]) for x in unit if x.bit_count() > d)
        u, v = support(f), support(g)
        assert u != v and 2*max(len(u), len(v)) <= 3*base
        assert (len(u) != len(v)) == (b == 2)
        stats[a, b] += 1
        if b == 2:
            assert f[top] == g[top] == 1
            swaps.append(t)
    assert len(seen) == budget(d, m)
    assert len(swaps) == comb(d, 2)*comb(m, 2)
    pools = [set(swaps[::2]), set(swaps[1::2])]
    assert max(map(len, pools)) == (len(swaps)+1)//2
    for t in [None, *swaps]:
        votes = [True, *(t in pool for pool in pools)]
        assert votes.count(t is not None) >= 2


if __name__ == "__main__":
    stats = Counter()
    for n in range(9):
        for d in range(n+1):
            check(n, d, stats)
    print(dict(stats), sum(stats.values()), "pairs")
