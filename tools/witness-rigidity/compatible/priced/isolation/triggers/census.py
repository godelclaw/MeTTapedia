"""Direct truth tables for simultaneous singleton intersections."""
from itertools import product
from math import prod


def settings(n, r):
    words = range(1 << (n*r))
    for active, center in product(words, repeat=2):
        if active & center:
            continue
        singles = [0]*n
        for y in words:
            hit = y & active
            if hit.bit_count() == 1:
                singles[(hit.bit_length()-1)//r] |= 1 << y
        yield 1 << center, singles


def census(n, r):
    rows = list(settings(n, r))
    assert len(rows) == 3**(n*r)
    full = (1 << (1 << (n*r))) - 1
    labels = range(1 << n)
    w = [i+1 for i in range(n)]
    weight = [prod(1+w[i] for i in range(n) if u >> i & 1) for u in labels]
    bound = prod(3**r + z*2**r for z in w)
    ties = 0
    peak = [0]*(n+1)
    for f in range(full+1):
        hist = [0]*(1 << n)
        for center, singles in rows:
            missed = 0
            if f & center:
                for i, mask in enumerate(singles):
                    missed |= (not f & mask) << i
            hist[missed] += 1
        score = sum(a*b for a, b in zip(weight, hist))
        assert score <= bound
        ties += score == bound
        up = hist.copy()
        for i in range(n):
            for u in labels:
                if not u >> i & 1:
                    up[u] += up[u | 1 << i]
        for u in labels:
            b = r*u.bit_count()
            upper = 2**b * 3**(n*r-b)
            assert up[u] <= upper
            if f == full:
                assert up[u] == upper
        for g in range(1, n+1):
            peak[g] = max(peak[g], sum(hist[u] for u in labels if u.bit_count() >= g))
    print(n, r, len(rows), full+1, bound, ties, peak[1:])


if __name__ == "__main__":
    for pair in [(1, 4), (2, 2), (3, 1), (4, 1)]:
        census(*pair)
