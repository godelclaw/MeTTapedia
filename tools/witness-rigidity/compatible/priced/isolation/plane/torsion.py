"""Direct coverage, matching and translation checks on modular grids."""

from collections import Counter
from itertools import combinations, product
from math import comb, factorial, gcd


def grid(s, d):
    points = list(product(range(s), repeat=2))
    hits = [{(i, (y-i*x) % s) for i in range(d)} for x, y in points]
    lines = {(i, j): {p for p, h in enumerate(hits) if (i, j) in h}
             for i in range(d) for j in range(s)}
    assert all(len(line) == s for line in lines.values())
    good = all(gcd(i, s) == 1 for i in range(1, d))
    assert good == all(len(a & b) == 1 for (i, a), (j, b) in combinations(lines.items(), 2)
                       if i[0] != j[0])
    if (s-1) % factorial(d) == 0:
        assert good
    return hits


def small(s, d, l):
    hits = grid(s, d)
    pts = range(s*s)
    k = l + d*(s-l)
    choices = [t for t in combinations(pts, l) if len(set().union(*(hits[i] for i in t))) == d*l]
    covers = [t for t in combinations(pts, k) if len(set().union(*(hits[i] for i in t))) == d*s]
    assert len(choices) <= len(covers)*comb(k, l)
    degree = Counter(i for t in covers for i in t)
    assert len(set(degree.values())) == 1 and len(degree) == s*s
    for t in choices:
        u = set(t)
        missing = set().union(*hits) - set().union(*(hits[i] for i in t))
        u.update(next(i for i, h in enumerate(hits) if x in h) for x in missing)
        assert len(u) <= k
        assert len(set().union(*(hits[i] for i in u))) == d*s
    return len(choices), len(covers)


if __name__ == "__main__":
    for d in range(2, 7):
        for s in range(d, 27):
            grid(s, d)
    print("115 grids, including failed nonunit differences")
    examples = [(3, 2, 2), (3, 3, 2), (4, 2, 3), (5, 3, 4)]
    for s, d, l in examples:
        print((s, d, l), "matchings and covers", small(s, d, l))
