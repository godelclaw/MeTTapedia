"""Cycle signs and arbitrary balanced subsets using exact integer totals."""

from fractions import Fraction
from itertools import combinations, permutations
from math import floor

from complete import totals
from odd import prediction
from strict import orient


def extend(n, h):
    t = (n+1)//2
    if n % 2:
        d, l, z = prediction(t, h)
        a, b = ((t-l)*h+z, t*h-z) if l else (t*h-1, t*h)
        y = t-l
        length = 2*t*t*h-d
    else:
        z = 1+t*h % 2
        l, y, a, b = 1, t, t*h-z, t*h+z
        length = 2*t*(t+1)*h
    c, p, bound, r, f, _, _ = orient(l, t, y, h, a, b)
    assert len(f) == n and bound == length
    residue = sum(c.values()) % h
    u = 4 if 2*residue < h else -2
    for i, j in permutations(range(n), 2):
        x = c.setdefault((i, j), u)
        y = floor(r*x+Fraction(1, length)+f[j]-f[i])
        assert p.setdefault((i, j), y) == y
        assert x*y > 0 and max(abs(x), abs(y)) <= h
    return c, p, length, u


def closed(n, h, c, p, length):
    count = 0
    for k in range(2, min(len(c), h//8, (length-1)//2)+1):
        for edges in combinations(c, k):
            degree = [0]*n
            for i, j in edges:
                degree[i] += 1
                degree[j] -= 1
            if not any(degree):
                assert sum(c[e] for e in edges)*sum(p[e] for e in edges) > 0
                count += 1
    return count


def check():
    count = pos = neg = subsets = 0
    for n in range(3, 9):
        for h in range(8*n, 8*n+20):
            c, p, length, u = extend(n, h)
            for k, x, y in totals(n, c, p):
                assert x*y > 0
                count += 1
            if n <= 4:
                subsets += closed(n, h, c, p, length)
            pos += u > 0
            neg += u < 0
    for n in (3, 4):
        h = 8*n*(n-1)
        c, p, length, u = extend(n, h)
        subsets += closed(n, h, c, p, length)
    print("cycles, balanced subsets, positive and negative completions", count, subsets, pos, neg)
    for n in range(3, 8):
        for h in range(6, 8*n):
            c, p, length, u = extend(n, h)
            for k, x, y in totals(n, c, p):
                if x*y < 0:
                    print("failure below sufficient height (n, H, length, cost, target)", n, h, k, x, y)
                    return
    raise AssertionError("no separating control")


if __name__ == "__main__":
    check()
