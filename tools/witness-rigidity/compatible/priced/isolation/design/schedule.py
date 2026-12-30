"""Check split graphs with every choice of core on two to four roles."""
from collections import Counter
from itertools import combinations
from blocks import placements


def test(v, core):
    outside = set(range(v)) - core
    edges = [(x, y) for x, y in combinations(range(v), 2)
             if x in core or y in core]
    e, b, r = len(edges), len(core), len(outside)
    assert 2*e == b*(b-1) + 2*b*r
    p, g, xs = placements(v, edges)
    degree = (p-1)//(2*e)
    a, z, hits = Counter(), Counter(), Counter()
    for k in range(degree):
        for t in range(p):
            x = [(t + pow(g, e*k, p)*u) % p for u in xs]
            first = {x[i] for i in core}
            second = {x[i] for i in outside}
            assert len(first) == b and len(second) == r and first.isdisjoint(second)
            a.update(first)
            z.update(second)
            hits.update((i, j) for i, j in combinations(sorted(first | second), 2)
                        if i in first or j in first)
    assert hits == Counter(combinations(range(p), 2))
    for i in range(p):
        assert a[i] == b*degree and z[i] == r*degree
    return p*degree, r*p*degree


def main():
    checks = [test(v, set(c)) for v in range(2, 5)
              for b in range(1, v) for c in combinations(range(v), b)]
    print(len(checks), *(sum(t) for t in zip(*checks)))


if __name__ == "__main__":
    main()
