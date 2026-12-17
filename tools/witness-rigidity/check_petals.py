"""Direct parity-moment and degree checks for punctured coordinate cubes."""
from collections import Counter
from itertools import product


def subsets(x):
    y = x
    while y:
        yield y
        y = (y-1) & x
    yield 0


def blocks(sizes):
    t = 0
    for a in sizes:
        yield ((1 << a)-1) << t
        t += a


def words(groups):
    return [x for group in groups for x in subsets(group) if x]


def order(signed, p):
    """First nonzero positive-literal moment, from the actual physical points."""
    moments = Counter()
    for x, sign in signed:
        for t in subsets(x):
            moments[t] += sign
    return min(t.bit_count() for t, v in moments.items() if v % p)


def indicator_order(points, p):
    return order(((x, (-1)**x.bit_count()) for x in points), p)


def predicted(groups, active, p):
    t = len(groups)
    total = sum(1 << a.bit_count() for a in groups if not a & active)
    if (total-t) % p:
        return 0
    if t % p:
        return 1
    return max(1, min((a & active).bit_count() for a in groups))


def audit(sizes, p):
    groups = tuple(blocks(sizes))
    n = sum(sizes)
    hits = words(groups)
    counts = Counter()
    for active in range(1 << n):
        physical = [x | ((x & ~active) << n) for x in hits]
        want = predicted(groups, active, p)
        assert indicator_order(physical, p) == want
        counts[want] += 1
    if p == 3 and len(sizes) == 2 and sizes[0] == sizes[1]:
        assert max(counts) == 1
        signed = [(x, (-1)**x.bit_count() * (1 if x & groups[0] else -1)) for x in hits]
        assert order(signed, p) == sizes[0]
    return counts


def affine(sizes, p):
    """Exhaust added affine outputs, including sums that combine several blocks."""
    groups = tuple(blocks(sizes))
    n = sum(sizes)
    hits = words(groups)
    legal = 0
    for row in product(range(p), repeat=n+1):
        col = [(row[0]+sum(c for i, c in enumerate(row[1:]) if x >> i & 1)) % p for x in hits]
        if max(col) > 1:
            continue
        assert row[0] in (0, 1)
        flips = sum(1 << i for i, c in enumerate(row[1:]) if c)
        assert all(y == (row[0] ^ ((x & flips).bit_count() & 1)) for x, y in zip(hits, col))
        out = [x | y << n for x, y in zip(hits, col)]
        assert indicator_order(out, p) == predicted(groups, ((1 << n)-1) ^ flips, p)
        legal += 1
    return legal


def small_exception():
    """Two size-two blocks. The missing corner can now take a third value."""
    groups = tuple(blocks((2, 2)))
    physical = []
    for x in words(groups):
        a, b = ((x & g).bit_count() for g in groups)
        u, v = (a+b-1) % 3, (a-b-1) % 3
        assert max(u, v) <= 1
        physical.append(x | u << 4 | v << 5)
    assert indicator_order(physical, 3) == 2
    assert max(predicted(groups, r, 3) for r in range(16)) == 1
    return physical


if __name__ == "__main__":
    total = Counter()
    for sizes in [(1, 3), (2, 3), (3, 3), (3, 4), (4, 4), (5, 5), (3, 3, 3), (2, 3, 4)]:
        for p in (3, 5, 7):
            total.update(audit(sizes, p))
    print(sum(total.values()), "copy profiles", dict(sorted(total.items())))
    print("Legal affine readings", [affine((3, 3), p) for p in (3, 5)], affine((2, 3), 3))
    print("Two-bit exception", small_exception())
