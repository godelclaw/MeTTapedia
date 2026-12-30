"""Independently enumerate placements and check all pair and role counts."""
from collections import Counter
from itertools import combinations, permutations
from math import isqrt


def placements(v, edges):
    e = len(edges)
    for p in range(2*e+1, 1000, 2*e):
        if p < v or any(p % u == 0 for u in range(2, isqrt(p)+1)):
            continue
        g = next(a for a in range(1, p) if
                 len({pow(a, i, p) for i in range(p-1)}) == p-1)
        classes = [{pow(g, k, p) for k in range(t, p-1, e)} for t in range(e)]
        start = (0, 1) if edges[0] == (0, 1) else (0,)
        for trial in permutations(range(len(start), p), v-len(start)):
            xs = start + trial
            if all((xs[j]-xs[i]) % p in classes[t] for t, (i, j) in enumerate(edges)):
                return p, g, xs
    raise AssertionError(edges)


def verify(v, edges):
    p, g, xs = placements(v, edges)
    e = len(edges)
    l = (p-1)//(2*e)
    role = Counter()
    pairs = Counter()
    for i in range(l):
        slope = pow(g, e*i, p)
        for t in range(p):
            ys = [(t+slope*x) % p for x in xs]
            assert len(set(ys)) == v
            role.update(enumerate(ys))
            pairs.update(tuple(sorted((ys[a], ys[b]))) for a, b in edges)
    assert pairs == Counter(combinations(range(p), 2))
    assert role == Counter({(i, x): l for i in range(v) for x in range(p)})
    if l > 1:
        wrong = Counter()
        for i in range(l):
            for t in range(p):
                ys = [(t+pow(g, 2*e*i, p)*x) % p for x in xs]
                wrong.update(tuple(sorted((ys[a], ys[b]))) for a, b in edges)
        assert (wrong == pairs) == (l % 2 == 1)
    return p, p*l, len(pairs), l % 2 == 0


def main():
    all_edges = list(combinations(range(4), 2))
    results = [verify(4, edges) for m in range(1, 7)
               for edges in combinations(all_edges, m)]
    print(len(results), max(x[0] for x in results),
          *(sum(x[i] for x in results) for i in (1, 2, 3)))


if __name__ == "__main__":
    main()
