"""Enumerate boundaries and count the absent sets forced by outside rows."""
from itertools import combinations
from math import comb


def level(r, t):
    return {frozenset(s) for s in combinations(r, t)}


def check(g, sites, t, reverse):
    c = {}
    for a in g:
        z = sites-a
        for i in sorted(z, reverse=reverse):
            if all(other & (z-{i}) for other in g if other != a):
                z -= {i}
        c[a] = z
    region = {a: a | c[a] for a in g}
    d = max(map(len, region.values()))
    defect = {a: sum((a-{x}) | {y} not in g for x in a for y in c[a]) for a in g}
    perfect = {a for a in g if not defect[a]}
    pairs = outside = lost = 0
    for r in set(region.values()):
        cluster = {a for a in perfect if region[a] == r}
        absent = level(r, t)-cluster
        for a in cluster:
            for u in absent:
                pairs += 1
                assert any(j <= a | u <= region[j] for j in g-perfect)
                lost += not any(j <= u and a | u <= region[j] for j in g-perfect)
        for a in g:
            if a <= r:
                continue
            assert all(not a & r <= z for z in cluster)
            b = min(len(c[a])//2, (len(r)-t)//2)
            if t >= 2 and b > defect[a]:
                outside += 1
                assert len(absent) >= comb(b, 2)
    assert pairs <= len(g-perfect)*d**t*comb(2*t, t)**2
    return pairs, outside, lost


def main():
    count = pairs = outside = lost = 0
    for n in range(1, 6):
        sites = set(range(n))
        for t in range(1, n+1):
            rows = sorted(level(sites, t), key=sorted)
            for code in range(1, 2**len(rows)):
                g = {a for j, a in enumerate(rows) if code >> j & 1}
                for reverse in (False, True):
                    count += 1
                    p, o, l = check(g, sites, t, reverse)
                    pairs += p
                    outside += o
                    lost += l
    for b in range(3, 10):
        sites = set(range(2*b+3))
        g = level(sites-{0}, 2) | level(sites-{1, 2}, 2)
        p, o, l = check(g, sites, 2, False)
        assert o > 0 and p > 0
        outside += o
    assert lost > 0
    print(count, "systems,", pairs, "boundaries,", lost,
          "failures requiring the boundary inside the target alone,",
          outside, "outside tests across seven larger controls")


if __name__ == "__main__":
    main()
