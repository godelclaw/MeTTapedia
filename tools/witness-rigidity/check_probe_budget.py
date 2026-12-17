"""Cross-check least affine probes, signed recovery and simultaneous count lower bounds."""
from collections import Counter
from math import comb
from random import Random

from check_filtration import orbits, rank, signed_four
from check_interpolation import coefficients
from probe_recovery import affine_hull, recover_signed


def budget(d, m, radius):
    return d + comb(d, 2)*m + sum(comb(d, j)*comb(m, j) for j in range(1, radius+1))


def with_oracle(n, top, lead, radius, oracle):
    d = top.bit_count()
    m = n-d
    fixed = set()

    def first(t):
        assert 0 <= t < 1 << n and t not in fixed and t != top
        a, b = (top & ~t).bit_count(), (t & ~top).bit_count()
        assert (a, b) in ((1, 0), (2, 1)) or 1 <= a == b <= radius
        fixed.add(t)
        return oracle(t)

    h = affine_hull(n, top, lead, first, radius)
    assert len(fixed) == budget(d, m, radius)
    seen = set()

    def read(t):
        assert t not in seen and t != top
        assert (top & ~t).bit_count() <= radius and d-radius <= t.bit_count() <= d
        seen.add(t)
        return oracle(t)

    out = recover_signed(n, top, lead, read, radius)
    assert h == out.hull and fixed <= seen
    assert len(seen-fixed) <= sum(comb(m+h.extra, j) for j in range(h.extra))
    return out, len(fixed), len(seen-fixed)


def check(n, vals, radius, stats, every=True):
    coeff = coefficients(vals, 3)
    d = max(i.bit_count() for i, a in enumerate(coeff) if a)
    m = n-d
    points = [x for x, val in enumerate(vals) if val]
    if (len(points) << radius)+(1 << m) >= 1 << (m+radius+1):
        return
    rows = [(1,)+tuple(x >> i & 1 for i in range(n)) for x in points]
    affine = rank(rows)-1
    stats["tables"] += 1
    for top, a in enumerate(coeff):
        if not a or top.bit_count() != d:
            continue
        model, _, extra = with_oracle(n, top, a, radius, coeff.__getitem__)
        assert len(model.hull.inputs) == affine
        assert all(model.hull.contains(x) for x in points)
        assert [model.value(x) for x in range(1 << n)] == vals
        stats["pivots"] += 1
        stats["extra batch"] += extra > 0
        stats["max rank"] = max(stats["max rank"], model.hull.extra)
        if not every:
            break


def exchange(r, rng):
    n = 2*r
    full = (1 << n)-1
    left = sum(1 << i for i in rng.sample(range(n), r))
    right = full ^ left
    shift = rng.randrange(1 << n)
    vals = [(int((x ^ shift) & left == left)-int((x ^ shift) & right == right)) % 3
            for x in range(1 << n)]
    # Attach a copy with the parity sign of the new bit. This costs
    # one degree and preserves both the weight and the pivot order.
    i = rng.randrange(n)
    out = [(v*(1-b-(x >> i & 1))) % 3 for b in (0, 1) for x, v in enumerate(vals)]
    return n+1, out


def large(d, m, r):
    top = (1 << d)-1
    other = top ^ ((1 << r)-1) ^ (((1 << r)-1) << d)
    model, base, extra = with_oracle(d+m, top, 1, r, lambda t: 2*int(t == other))
    assert model.hull.extra == r
    assert model.value(top) == 1 and model.value(other) == 2 and model.value(top | other) == 0
    assert model.value(0) == 0
    count = 0
    for k in range(2, r+1):
        weight = (2 << m)-(2 << (m-k))
        assert weight > 1 << m and (weight << r)+(1 << m) < 1 << (m+r+1)
        count += comb(d, k)*comb(m, k)
    print("Large", d, m, r, "forced on reference", count, "hull", base, "further", extra)


if __name__ == "__main__":
    stats = Counter()
    for f, _ in orbits(4, signed_four()):
        check(4, [f.get(x, 0)*(-1)**x.bit_count() % 3 for x in range(16)], 3, stats)
    print("Quadratic representatives", dict(stats), flush=True)
    stats = Counter()
    rng = Random(2319)
    for r in range(2, 7):
        for _ in range(6):
            n, vals = exchange(r, rng)
            check(n, vals, r, stats, every=False)
    assert stats["tables"] == 30
    print("Shifted exchanges with copies", dict(stats), flush=True)
    large(10, 12, 4)
