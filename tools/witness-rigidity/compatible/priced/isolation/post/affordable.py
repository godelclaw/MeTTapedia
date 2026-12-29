"""Direct coloring checks and an independent implementation of the split."""
from fractions import Fraction
from itertools import combinations_with_replacement, product
from random import Random


def weight(cols, q):
    return sum((Fraction(q, len(c) + 1) for c in cols), Fraction())


def covers(cols, groups):
    return all(c & t for c in cols for t in groups)


def brute(n, q, m):
    masks = [frozenset(i for i in range(n) if c >> i & 1)
             for c in range(1 << n) if c.bit_count() >= q]
    patterns = set()
    for word in product(range(q), repeat=n):
        if len(set(word)) != q:
            continue
        patterns.add(sum(1 << i for i, c in enumerate(masks)
                         if len({word[j] for j in c}) == q))
    total = blocked = half = 0
    low = None
    for indices in combinations_with_replacement(range(len(masks)), m):
        cols = [masks[i] for i in indices]
        query = sum(1 << i for i in set(indices))
        works = any(p & query == query for p in patterns)
        total += 1
        if not works:
            blocked += 1
            w = weight(cols, q)
            low = min(low, w) if low is not None else w
            assert 5*w >= 6
        if all(2*len(s)+1 >= (m+1)*q for s in cols):
            half += 1
            assert works
    return total, blocked, half, low


def direct(cols, q):
    # Assign fresh representatives by an augmenting path for each request.
    match = {}

    def add(i, seen):
        for x in cols[i // q]:
            if x in seen:
                continue
            seen.add(x)
            if x not in match or add(match[x], seen):
                match[x] = i
                return True
        return False

    for i in range(len(cols)*q):
        assert add(i, set())
    return [{x for x in match if match[x] % q == a} for a in range(q)]


def merge(first, second):
    return [s | t for s, t in zip(first, second)]


def overlap(cols, q):
    for j, c in enumerate(cols):
        for i in range(j):
            common = c & cols[i]
            if len(common) >= q:
                keep = set(sorted(common)[:q])
                rest = [t-keep for k, t in enumerate(cols) if k not in (i, j)]
                return merge([{x} for x in sorted(keep)], overlap(rest, q))
    return direct(cols, q)


def allocate(cols, q):
    if len(cols) <= 2:
        return overlap(cols, q)
    m = len(cols)
    large = min(len(c) for c in cols
                if 2*(len(c)+1) > (m+1+sum(len(t) < len(c) for t in cols))*q)
    first = allocate([t for t in cols if len(t) < large], q)
    used = set().union(*first)
    rest = [t-used for t in cols if len(t) >= large]
    assert all(2*len(c)+1 >= (len(rest)+1)*q for c in rest)
    return merge(first, overlap(rest, q))


def random_checks():
    rng = Random(501)
    count = 0
    for _ in range(1600):
        m, q = rng.randrange(1, 21), rng.randrange(1, 9)
        sizes = [rng.randrange(max(q, m*q//2), 2*m*q+1) for _ in range(m)]
        universe = range(max(sizes) * rng.randrange(1, 4))
        cols = [set(rng.sample(universe, z)) for z in sizes]
        if 5*weight(cols, q) >= 6:
            continue
        parts = allocate(cols, q)
        assert covers(cols, parts)
        assert sum(map(len, parts)) == len(set().union(*parts))
        assert all(len(s) <= m for s in parts)
        count += 1
    return count


if __name__ == "__main__":
    for triple in [(5, 2, 4), (6, 2, 3), (6, 3, 3), (7, 4, 3)]:
        print(triple, brute(*triple))
    print(random_checks(), "constructed reservations")
    tiers = (3, 4, 6, 8, 12, 16)
    prices = (4, 4, 2, 2, 1, 3)
    assert all(a*sum(prices[i:]) == 48 for i, a in enumerate(tiers))
    assert 5*sum(t*p for t, p in zip(tiers, prices)) > 2*6*48
    assert 24*2*(256 + 256*4) == 5*12288
