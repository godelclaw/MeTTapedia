"""Finite budget and conflict checks for one- and two-incidence tests."""
from collections import Counter, defaultdict
from itertools import product
from random import Random


def layout(b, u, n, seed):
    rng = Random(seed)
    ranks = [rng.randrange(b*b) for _ in range(n)]
    s = (2*n*b*b + b*b*u + n-1)//(b*b*u+n)
    top = {k for k, _ in Counter(ranks).most_common(s)}
    singles = sum(k in top for k in ranks)
    assert 2*n-singles <= u*s
    r = s+20*b
    cap = u//b
    loads = [0]*r
    naive = [0]*r
    chunk = 4*u
    compared = 0
    for start in range(0, n, chunk):
        group = ranks[start:start+chunk]
        bins = defaultdict(list)
        for i, t in enumerate(group):
            if t in top:
                bins[0, t].append(i)
            else:
                bins[1, t//b].append(i)
                bins[2, t % b].append(i)
        rows = [bucket[j:j+cap] for bucket in bins.values() for j in range(0, len(bucket), cap)]
        assert len(rows) <= r
        rows.sort(key=len, reverse=True)
        assignment = sorted(range(r), key=loads.__getitem__)
        codes = [set() for _ in group]
        for j, row in enumerate(rows):
            assert len(row) <= cap
            naive[j] += len(row)
            loads[assignment[j]] += len(row)
            for i in row:
                codes[i].add(assignment[j])
        for i, t in enumerate(group):
            assert len(codes[i]) == 1+(t not in top)
            for j, v in enumerate(group):
                if t != v:
                    assert not codes[i] <= codes[j]
                    compared += 1
        assert max(loads)-min(loads) <= cap
    assert sum(loads) == 2*n-singles
    assert max(loads) <= u
    return compared, max(loads), max(naive)


if __name__ == "__main__":
    pairs = 0
    for b, k in product(range(2, 45), range(1, 21)):
        u = b+k
        for n in (1, u, b*u, b*b*u//2, b*b*u-1, b*b*u):
            s = (2*n*b*b + b*b*u+n-1)//(b*b*u+n)
            assert 0 < s <= b*b
            assert (s-1)*(b*b*u+n) < 2*n*b*b <= s*(b*b*u+n)
            assert 8*u+(s+1+2*b)*(u//b) <= (s+20*b)*(u//b) <= 20*b*u
            pairs += 1
    print(pairs)
    for count in (700, 5000, 10000, 30000):
        print(count, layout(30, 60, count, 77))
