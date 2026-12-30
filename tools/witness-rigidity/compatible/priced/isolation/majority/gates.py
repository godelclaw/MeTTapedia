"""Cross-check finite optima, table counts and fan-in inequalities."""

from itertools import combinations, product
from math import log


def complement(table, size):
    return sum(1 << x for x in range(size) if not table >> (size-1-x) & 1)


def union(tables):
    out = 0
    for t in tables:
        out |= t
    return out


def words(n):
    return range(1 << n)


def optimize(n, signed, or_top):
    # Enumerate sets of named conjunctions up to gate cost n+2 for n <= 3.
    # For OR top, build literal clauses, intersect into CNFs and union.
    top = (1 << (1 << n)) - 1
    atoms = []
    for p in words(n):
        for q in words(n) if signed else (0,):
            if p & q:
                continue
            term = sum(1 << x for x in words(n) if x & p == p and not x & q)
            clause = sum(1 << x for x in words(n) if x & p or ~x & q)
            assert clause == complement(term, 1 << n)
            atoms.append(top ^ clause if or_top else term)
    opt = {}
    for m in range(1, n+1):
        for pool in combinations(atoms, m):
            middle = {union(s) for j in range(1, m+1) for s in combinations(pool, j)}
            for k in range(1, n+2-m):
                for batch in combinations(middle, k):
                    f = top ^ union(top ^ t for t in batch)
                    if or_top:
                        f ^= top
                    if f & 1 or not (f >> top.bit_length()-1):
                        continue
                    a = min(x.bit_count() for x in words(n) if f >> x & 1)
                    b = max(x.bit_count() for x in words(n) if not (f >> x & 1))
                    for lo in range(a):
                        for hi in range(max(b+1, lo+1), n+1):
                            old = opt.get((lo, hi), n+3)
                            opt[lo, hi] = min(old, m+k+1)
    assert len(opt) == n*(n+1)//2
    return opt


def gates():
    for n in (1, 2, 3):
        for signed in (False, True):
            a = optimize(n, signed, False)
            b = optimize(n, signed, True)
            assert all(v == b[n-h, n-l] for (l, h), v in a.items())
            if n == 3:
                assert a[1, 2] == 5
                assert a[0, 2] != b[0, 2]
            print(n, "signed" if signed else "positive", a, b)


def enumerate_tables(n):
    # Two DNFs of two terms, each term sampling twice with replacement.
    seen = [0] * (1 << n)
    terms = [sum(1 << x for x in words(n) if x >> i & x >> j & 1)
             for i, j in product(range(n), repeat=2)]
    for a, b, c, d in product(terms, repeat=4):
        t = (a | b) & (c | d)
        while t:
            seen[(t & -t).bit_length()-1] += 1
            t &= t-1
    for x in words(n):
        assert seen[x] == (n**4 - (n**2-x.bit_count()**2)**2)**2
    return n**8


def fan_ins():
    checked = 0
    for n in range(3, 41):
        k = 2*n+2
        assert (1+k)*2**n < 2**k
        for lo, hi in combinations(range(1, n), 2):
            w = 0
            while hi**w < 8*k*lo**w:
                w += 1
            m = (n**w + hi**w-1)//hi**w
            assert 2*m*k*lo**w <= n**w <= m*hi**w
            gamma = log(n/hi)/log(hi/lo)
            estimate = (2+gamma)*log(n) + log(96) + gamma*log(32) + log(n/hi)
            assert log(1+k+m*k*k) <= estimate
            checked += 1
    return checked


if __name__ == "__main__":
    gates()
    print("ordered samples", sum(map(enumerate_tables, (2, 3, 4))))
    print("rounding checks", fan_ins())
