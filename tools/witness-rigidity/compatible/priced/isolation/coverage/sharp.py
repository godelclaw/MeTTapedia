"""Extremal occupancy laws and exact pair counts, independent of the variance proof."""
from collections import Counter
from fractions import Fraction
from itertools import product


def profiles(s, q, lo=0):
    if q == 1:
        if s >= lo:
            yield (s,)
        return
    for a in range(lo, s//q+1):
        for rest in profiles(s-a, q-1, a):
            yield (a,) + rest


def envelope(s, q):
    # A finite linear program. Symmetrize over points and label names.
    # Each candidate has an average excess collision count x and loss y.
    # With one constraint x <= 0 the optimum mixes at most two profiles.
    best = {}
    count = 0
    for c in profiles(s, q):
        x = q*sum(n*(n-1) for n in c) - s*(s-1)
        y = s if 0 in c else c.count(1)
        best[x] = max(y, best.get(x, 0))
        count += 1
    # Keep only profiles improving on every smaller collision count.
    records = []
    for x, y in sorted(best.items()):
        if not records or y > records[-1][1]:
            records.append((x, y))
    opt = max(y for x, y in records if x <= 0)
    for x, a in records:
        if x >= 0:
            break
        for z, b in records:
            if z > 0:
                opt = max(opt, Fraction(z*a-x*b, z-x))
    return opt, count


def arrays(q):
    t = q-1
    for word in product(range(q), repeat=t*t):
        if sorted(Counter(word).values()) == [t]*t:
            yield word


def verify():
    laws = pair_tests = assignments = 0
    for q in range(2, 8):
        limit = max(2, (q-1)**2)
        for s in range(1, limit+12):
            opt, count = envelope(s, q)
            laws += count
            assert opt <= limit
            if s == limit:
                assert opt == limit
            if (s, q) == (5, 3):
                assert opt == Fraction(11, 3)
    for q, k in ((3, 1), (3, 2), (4, 1)):
        size = (q-1)**2
        words = [sum(blocks, ()) for blocks in product(tuple(arrays(q)), repeat=k)]
        for w in words:
            for d in range(len(w)):
                begin = d//size*size
                labels = {w[i] for i in range(begin, begin+size) if i != d}
                assert len(labels) < q
                assignments += 1
        for x in range(k*size):
            for y in range(x):
                hist = Counter((w[x], w[y]) for w in words)
                assert len(hist) == q*q
                assert all(n*q*q == len(words) for n in hist.values())
                pair_tests += 1
    return laws, pair_tests, assignments


if __name__ == "__main__":
    print(verify())
