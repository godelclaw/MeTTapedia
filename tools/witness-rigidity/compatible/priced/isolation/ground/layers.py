"""Check the subset-growth step on all uniform families through five sites."""
from itertools import combinations
from math import comb, factorial


def level(row, k):
    return {frozenset(x) for x in combinations(row, k)}


def block(family, row, sites, trim):
    z = sites-row
    if trim:
        for i in sorted(z):
            if all(other & (z-{i}) for other in family if other != row):
                z -= {i}
    return z


def check(family, sites, t, trim):
    g = {a: block(family, a, sites, trim) for a in family}
    u = set().union(*g)
    assert all(not a & c and all(a & g[z] for z in g if a != z) for a, c in g.items())
    defect = {a: sum((a-{x}) | {y} not in g for x in a for y in g[a]) for a in g}
    d = max(t+len(z) for z in g.values())
    v = u | set().union(*g.values())
    total = sum(d-t-len(c & u) for c in g.values())
    assert len(v) <= len(u)+total
    assert total <= max(comb(m, t)*(d-m) for m in range(d+1))
    layers = [set().union(*(level(a, k) for a in g)) for k in range(t+1)]
    active = skipped = 0
    for b in range(1, len(sites)+1):
        bad = {a for a in g if len(g[a]) < 2*b or defect[a] >= b}
        s = set().union(*bad)
        clean = [{a for a in layer if not a <= s} for layer in layers]
        assert len(clean[1]) == len(u-s)
        active += bool(clean[1])
        for k in range(1, t):
            for x in clean[k]:
                assert sum(x < y for y in clean[k+1]) >= b
            assert len(clean[k])*b <= (k+1)*len(clean[k+1])
        assert len(u-s)*b**(t-1) <= len(g)*factorial(t)
        skipped += len(u)*b**(t-1) > len(g)*factorial(t)
    return active, skipped


def main():
    count = active = skipped = 0
    for n in range(1, 6):
        sites = set(range(n))
        for t in range(1, n+1):
            rows = sorted(level(sites, t), key=sorted)
            for code in range(1, 2**len(rows)):
                g = {a for j, a in enumerate(rows) if code >> j & 1}
                for trim in (False, True):
                    count += 1
                    extra, fail = check(g, sites, t, trim)
                    active += extra
                    skipped += fail
    print(count, "systems,", active, "nonempty clean supports,",
          skipped, "violations if every site is treated as clean")


if __name__ == "__main__":
    main()
