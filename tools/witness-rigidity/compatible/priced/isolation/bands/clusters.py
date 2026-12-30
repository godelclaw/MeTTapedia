"""Exhaust score differences and test the separation of comparable columns."""
from collections import Counter
from itertools import product
from math import comb


def atoms():
    for ell in range(1, 21):
        n = 2*ell**2
        assert ell*comb(n, n//2) <= 2**n
    cases = 0
    universe = range(1 << 10)
    for a in range(1, 11):
        x = (1 << a)-1
        for b in range(11-a):
            y = ((1 << b)-1) << a
            for z in range(11-a-b):
                common = ((1 << z)-1) << (a+b)
                d = Counter(((x | common) & s).bit_count() - ((y | common) & s).bit_count()
                            for s in universe)
                for k, count in d.items():
                    assert count == comb(a+b, b+k) << (10-a-b)
                for ell, w in product((1, 2), range(1, 6)):
                    if 2*ell*ell <= a:
                        assert ell*sum(v for k, v in d.items() if abs(k) < w) <= 2*w*len(universe)
                        cases += 1
    return cases


def controls():
    u, b, g = 12, 9, 8
    w = g*b
    m = 4*(g*b)**4
    # Each group shares a core of m rows and then adds its own nested tail.
    # Cores are stored by their lengths and scores, so no large matrix is allocated.
    columns = list(product(range(b), range(u)))
    assert len(columns) <= b*u
    # Deliberately put the first core close to a boundary.
    base = (m//(2*w))*w - 1
    scores = {(i, j): base + i*(w+u) + j for i, j in columns}
    assert max(scores.values()) <= m
    assert scores[0, 0]//w != scores[0, 1]//w
    boundary = {}
    for a in range(w):
        group = {x: (s+a)//w for x, s in scores.items() if (s+a)%w >= b}
        assert max(Counter(group.values()).values()) <= 4*u
        boundary[a] = len(columns)-len(group)
        for (i, j), (k, t) in product(group, repeat=2):
            if i == k and 0 <= t-j <= b:
                assert group[i, j] == group[k, t]
    assert g*min(boundary.values()) <= len(columns)
    return len(columns), min(boundary.values()), max(boundary.values())


if __name__ == "__main__":
    print(atoms(), controls())
