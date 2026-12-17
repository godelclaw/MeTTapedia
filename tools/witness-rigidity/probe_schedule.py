"""Least fixed coefficient probes under a support budget over F3.

The coefficient on the degree-d monomial top is supplied and nonzero.
Indices are bit masks. The output is a set of indices, with no assertion
about time to process the answers.
"""
from itertools import combinations
from math import comb


def rows(n, d, bound):
    """Yield disjoint classes as pairs (deleted sites, inserted sites)."""
    if not 0 <= d <= n:
        raise ValueError("invalid degree")
    m = n-d
    base = 1 << m
    if bound < base:
        return
    if bound < 2*base:
        if 2*bound < 3*base:
            yield 1, 0
            yield 1, 1
            if 4*bound >= 5*base:
                yield 2, 2
            return
        radius = (base//(2*base-bound)).bit_length()
        for i in range(1, min(d, radius, max(3, m))+1):
            yield i, i
            yield i, i-1
        return
    k = bound.bit_length()-1-m
    for i in range(1, d+1):
        for j in range(max(0, i-k), min(i, m)+1):
            yield i, j
    for b in range(min(m, d-k-1)+1):
        exception = k == 1 and b == m and m >= 3
        if bound >= (base << k) + base - (base >> b) + int(exception):
            yield k+1+b, b


def size(n, d, bound):
    return sum(comb(d, i)*comb(n-d, j) for i, j in rows(n, d, bound))


def probes(n, top, bound):
    if top < 0 or top >> n:
        raise ValueError("top must be a mask on the given sites")
    inside = [1 << i for i in range(n) if top >> i & 1]
    outside = [1 << i for i in range(n) if not top >> i & 1]
    for i, j in rows(n, len(inside), bound):
        for drop in combinations(inside, i):
            fixed = top ^ sum(drop)
            for gain in combinations(outside, j):
                yield fixed | sum(gain)
