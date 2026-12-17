"""Audit fixed signed-table probes against full ternary truth tables."""
from collections import Counter
from functools import lru_cache
from math import comb
from itertools import product

from check_filtration import rank
from check_interpolation import coefficients
from probe_schedule import probes, size


def bit(mask):
    return mask & -mask


def budgets(n, d):
    base = 1 << (n-d)
    return range(base, (1 << n)+1)


@lru_cache(maxsize=None)
def almost_half(bits):
    """Orient an ordinary Hamming sum and find two adjacent class sizes."""
    counts = [sum(comb(bits, k) for k in range(t, bits+1, 3)) for t in range(3)]
    for small, big in product(range(3), repeat=2):
        if counts[small]+1 == counts[big]:
            return small, big, (bits % 3 == small)
    raise AssertionError(bits)


def attack(n, top, t, bound):
    """Produce two tables whose answers differ at exactly t."""
    d = top.bit_count()
    m = n-d
    base = 1 << m
    lost = top & ~t
    gain = t & ~top
    a, b = lost.bit_count(), gain.bit_count()
    spare = ((1 << n)-1) & ~(top | t)
    i = bit(lost)
    x, y = bit(gain), bit(gain ^ bit(gain))

    def pair(z):
        def hit(s):
            return int(z & s == s)

        h, c, u = hit(top), hit(t), hit(i)
        if b == 0:
            s = c*(-1)**((lost & z).bit_count())
            return s+c, s-c
        if a == b:
            if a == 2 and 2*bound < 3*base:
                w = hit(x)+hit(y)-1
                s = hit(top & t)*(u+w)*(hit(lost ^ i)+w)
                return s+c, s-c
            return h, h-c
        if bound >= base+(base << (a-b-1)):
            s = h-c*u
            return s, s+c
        if spare:
            s = hit(top ^ i)*(u+hit(bit(spare))-1)-c*u
            return s, s+c
        if b >= 3:
            assert a-b >= 3
            mask = lost ^ i
            small, big, flip = almost_half(a-1)
            level = ((z ^ (bit(mask) if flip else 0)) & mask).bit_count() % 3
            s = h + c*int(level == small if u else level != big)
            return s, s-c
        w = hit(x) if b == 1 else hit(x)+hit(y)-1
        s = hit(top ^ i)*(u+w)+c*u
        return s, s-c

    f, g = zip(*(pair(z) for z in range(1 << n)))
    c, e = coefficients(f, 3), coefficients(g, 3)
    assert c[top] == e[top] == 1
    assert {s for s, (u, v) in enumerate(zip(c, e)) if u != v} == {t}
    assert all(not (u or v) for s, (u, v) in enumerate(zip(c, e)) if s.bit_count() > d)
    left = {s for s, v in enumerate(f) if v % 3}
    right = {s for s, v in enumerate(g) if v % 3}
    assert left != right and max(len(left), len(right)) <= bound, (n, d, t, bound)
    return a, b


def saturation():
    """Check both sides of the one-unit delay and the higher cubic cases."""
    cases = 0
    for m in range(3, 6):
        for k in range(1, 5):
            d = m+k+1
            n = d+m
            top = (1 << d)-1
            t = ((1 << m)-1) << d
            price = (1 << (m+k))+(1 << m)-1+int(k == 1)
            assert t not in set(probes(n, top, price-1))
            assert t in set(probes(n, top, price))
            attack(n, top, t, price)
            cases += 1
    return cases


def quadratic_boolean():
    """Exhaust every quadratic on four inputs over F3."""
    mons = [t for t in range(16) if t.bit_count() <= 2]
    selected = [[j for j, t in enumerate(mons) if x & t == t] for x in range(16)]
    hist = Counter()
    for c in product(range(3), repeat=len(mons)):
        total = 0
        for js in selected:
            v = sum(c[j] for j in js) % 3
            if v == 2:
                break
            total += v
        else:
            hist[total] += 1
    assert {7, 9}.isdisjoint(hist) and {5, 6, 8, 10, 11} <= hist.keys()
    return dict(sorted(hist.items()))


def exhaustive(n, d, top, stats):
    """All coefficient vectors with the supplied leading value one."""
    unknown = [t for t in range(1 << n) if t != top and t.bit_count() <= d]
    classes = {}
    for cap in budgets(n, d):
        queries = tuple(sorted(probes(n, top, cap)))
        classes[queries] = (cap, set())
    for vals in product(range(3), repeat=len(unknown)):
        c = dict(zip(unknown, vals))
        w = sum((int(x & top == top) + sum(v for t, v in c.items() if x & t == t)) % 3 != 0
                for x in range(1 << n))
        stats["tables"] += 1
        for queries, (cap, seen) in classes.items():
            if w > cap:
                continue
            key = bytes(c[t] for t in queries)
            assert key not in seen, (n, d, top, cap)
            seen.add(key)
            stats["transcripts"] += 1


def selector(m):
    n = 2*m+1
    a = (1 << m)-1
    b = a << m
    vals = [int(x & (a if x >> (2*m) else b) == (a if x >> (2*m) else b))
            for x in range(1 << n)]
    c = coefficients(vals, 3)
    assert sum(vals) == 2 << m
    assert max(t.bit_count() for t, v in enumerate(c) if v) == m+1
    assert rank([(1,)+tuple(x >> i & 1 for i in range(n)) for x, v in enumerate(vals) if v]) == n+1


if __name__ == "__main__":
    stats = Counter()
    cases = 0
    for n in range(9):
        for d in range(n+1):
            top = (1 << d)-1
            prev = set()
            for cap in budgets(n, d):
                indices = set(probes(n, top, cap))
                assert len(indices) == size(n, d, cap) and prev <= indices and top not in indices
                for t in indices-prev:
                    stats[attack(n, top, t, cap)] += 1
                prev = indices
                cases += 1
            assert len(prev) == sum(t.bit_count() <= d for t in range(1 << n))-1
    print(cases, "budgets", sum(stats.values()), "single-coefficient pairs", dict(stats))
    stats = Counter()
    for n in range(4):
        for top in range(1 << n):
            exhaustive(n, top.bit_count(), top, stats)
    exhaustive(4, 2, 5, stats)
    print("Exhaustive", dict(stats))
    print("Saturated prices", saturation(), "Boolean quadratics by weight", quadratic_boolean())
    for m in range(1, 10):
        selector(m)
    print("Full-dimension indicators through m = 9")
