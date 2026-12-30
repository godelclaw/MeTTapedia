"""Independent cylinder counts with arbitrary targets and hereditary tests."""
from functools import lru_cache


def subsets(s):
    t = s
    while t:
        yield t
        t = (t-1) & s
    yield 0


def members(f):
    while f:
        yield (f & -f).bit_length()-1
        f &= f-1


def check(n):
    s = (1 << n)-1
    points = range(s+1)
    filters = range(1 << (s+1))
    cubes = [sum(1 << t for t in subsets(r)) for r in points]
    avoid = [cubes[s ^ a] for a in points]
    hits = [[sum(1 << d for d in points if a & d == 1 << i) for i in range(n)]
            for a in points]

    @lru_cache(maxsize=16384)
    def silent(p, g):
        return [a for a in subsets(p) if not any(m & g for m in hits[a])]

    def project(s0, f, p):
        g = sum(1 << q for q in {d & p for d in members(f)})
        z = silent(p, g)
        defect = (1 << p.bit_count()) - sum((g & avoid[a]).bit_count() for a in z)
        cylinder = sum(1 << d for d in subsets(s0) if g >> (d & p) & 1)
        holes = cylinder ^ f
        q = 1 << (s0 ^ p).bit_count()
        assert cylinder & f == f and cylinder.bit_count() == q*g.bit_count()
        penalty = q*defect + sum((holes & avoid[a]).bit_count() for a in z)
        assert penalty + sum((f & avoid[a]).bit_count() for a in z) == 1 << s0.bit_count()
        assert penalty >= holes.bit_count()
        return g, cylinder, defect, penalty

    hereditary = [v for v in filters if v & 1 and
                  all(cubes[t] & v == cubes[t] for t in members(v))]
    # On four sites use all filters against every uniform test and one
    # singleton test for each support. Smaller orders are exhaustive.
    events = filters if n < 4 else sorted(set(cubes) | {
        sum(1 << t for t in points if t.bit_count() == k) for k in range(n+1)} | {
        sum(1 << t for t in points if t.bit_count() <= k) for k in range(n+1)} | {
        sum(1 << t for t in subsets(p) if t.bit_count() <= 1) for p in points})
    data = {}
    for v in events:
        blocked = {t: sum(1 << i for i in range(n) if not v >> (t | (1 << i)) & 1)
                   for t in members(v)}
        best = sum(1 << (n - t.bit_count()) for t in members(v))
        data[v] = blocked, best, v in hereditary
    near = tight = 0
    for f in filters:
        rows = []
        for a in points:
            count = (f & avoid[a]).bit_count()
            if count:
                h = sum(1 << i for i, mask in enumerate(hits[a]) if mask & f)
                options = sum(1 << t for t in subsets(a) if h & ~t == 0)
                rows.append((options, count))
        memo = {}
        for v, (blocked, best, down) in data.items():
            loss = best - sum(k for menu, k in rows if menu & v)
            total = 0
            for t, p in blocked.items():
                if (t, p) not in memo:
                    memo[t, p] = project(s ^ t, f & avoid[t], p)
                total += memo[t, p][3]
            assert total <= loss
            tight += total == loss
            if down:
                p = blocked[0]
                g, c, defect, _ = memo[0, p]
                factor = 1 << (s ^ p).bit_count()
                if loss < factor:
                    assert not defect and c in cubes and (c ^ f).bit_count() <= loss
                    near += 1
                r = min(subsets(p), key=lambda x: (cubes[x] ^ g).bit_count())
                dist = (cubes[r | (s ^ p)] ^ f).bit_count()
                assert dist <= (c ^ f).bit_count() + factor*(cubes[r] ^ g).bit_count()
                assert dist <= (1 << p.bit_count())*loss
    print("sites, tests, pairs, sharp sums, near cases", n, len(events),
          len(events)*len(filters), tight, near)


if __name__ == "__main__":
    for n in range(5):
        check(n)
