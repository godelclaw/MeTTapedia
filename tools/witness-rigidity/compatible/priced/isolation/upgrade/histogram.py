"""Test capacity, conflict repair and the excess moment independently."""
from itertools import product
from math import isqrt
from random import Random


def split(seq, u):
    return [seq[i:i+u] for i in range(0, len(seq), u)]


def accounting(count, u):
    dedicated = 0
    rest = 0
    loss = 0
    for c in count:
        full, z = divmod(c, u)
        dedicated += full + (2*z > u)
        if 2*z <= u:
            rest += z
        loss += min(u//2, c)
    assert dedicated*u + 2*rest <= sum(count) + loss
    assert 2*loss**2 <= u*sum((2*j+1)*c for j, c in enumerate(count))
    return loss


def test(rows, n, u):
    m = len(rows)
    d = (n+u-1)//u
    cols = [{a for a, s in enumerate(rows) if i in s} for i in range(n)]
    assert len(set(map(frozenset, cols))) == n
    assert all(c & e for c in cols for e in cols)
    assert all(len(s) <= u for s in rows)
    defects = sum(a < b for a in cols for b in cols)
    levels = [[] for _ in range(m+1)]
    for i, c in enumerate(cols):
        assert len(c) >= d
        levels[len(c)-d].append(i)
    counts = list(map(len, levels))
    e = accounting(counts, u)
    assert 2*(e**2+n**2) <= 2*m*u*u+n*u
    pooled = []
    extra = [set()]
    for group in levels:
        for chunk in split(group, u):
            if 2*len(chunk) <= u:
                pooled.extend(chunk)
            else:
                extra.append(set(chunk))
    b = 1+isqrt(2*m-1)
    t = 1
    while t**3 < m:
        t += 1
    for digits in [2, 3]:
        selected = [i for i in pooled if (len(cols[i]) <= t*t) == (digits == 2)]
        for a in range(digits):
            buckets = [[] for _ in range(t)]
            for i in selected:
                buckets[((len(cols[i])-1)//t**a) % t].append(i)
            for bucket in buckets:
                extra.extend(map(set, split(bucket, u)))
    assert len(extra) <= b + 1 + 6*t
    for j, s in enumerate(extra, start=m):
        assert len(s) <= u
        for i in s:
            cols[i].add(j)
    assert all(i == j or a - b for i, a in enumerate(cols) for j, b in enumerate(cols))
    return len(pooled), sum(len(cols[i] & set(range(m))) > t*t for i in pooled), defects


if __name__ == "__main__":
    cases = 0
    for cap in range(2, 11):
        for hist in product(range(2*cap+1), repeat=4):
            accounting(hist, cap)
            cases += 1
    rng = Random(11117)
    pooled = heavy = defects = 0
    for size in range(3, 32):
        for cap in range(3, size+1):
            # Pair triples give one heavy column. Extra rows perturb the histogram.
            family = {frozenset((0, i, j)) for i in range(1, size) for j in range(i+1, size)}
            if cap % 2:
                family.update(frozenset(rng.sample(range(size), rng.randrange(cap+1)))
                              for _ in range(2*size))
            if size == 3:
                family.update(frozenset((i,)) for i in range(1, size))
            x, y, z = test(list(family), size, cap)
            pooled += x
            heavy += y
            defects += z
    assert heavy > 0 and defects > 0
    print(cases, pooled, heavy, defects)
