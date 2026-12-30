"""Direct tests of row extraction and of the permutation hypothesis."""

from itertools import permutations, product


def bits(mask):
    return [i for i in range(mask.bit_length()) if (mask >> i) & 1]


def ordered(s, tests):
    return any(all(any(test & (1 << i) and not test & sum(1 << j for j in p[:k])
                       for test in tests)
                   for k, i in enumerate(p)) for p in permutations(bits(s)))


def matrices():
    tried = attained = 0
    for tests in product(range(8), repeat=3):
        best = [max(u.bit_count() for u in range(s+1)
                    if u & s == u and ordered(u, tests)) for s in range(8)]
        for w in product(range(4), repeat=3):
            s = sum((x > 0) << i for i, x in enumerate(w))
            if not s or any(not any(t >> i & 1 for t in tests) for i in bits(s)):
                continue
            r = max(min(sum(w[j] for j in bits(t)) for t in tests if t >> i & 1)
                    for i in bits(s))
            assert sum(w) <= best[s] * r
            attained += sum(w) == best[s] * r
            tried += 1
    return tried, attained


def charts():
    checked = 0
    for n in (4, 5, 6, 7, 8):
        for f in (lambda a, z: (a+z) % n, lambda a, z: (z-a) % n):
            assert all(len({f(a, z) for a in range(n)}) == n for z in range(4))
            assert all(len({f(a, z) for z in range(4)}) == 4 for a in range(n))
            for directions in range(1, 16):
                masks = bits(directions)
                size = sum(any(z & s == 0 for s in masks) for z in range(4))
                for b in range(1 << n):
                    rows = [[b >> f(a, z) & 1 for z in range(4)] for a in range(n)]
                    assert sum(map(sum, rows)) == 4*b.bit_count()
                    r = max((min(sum(row[u] for u in range(4) if (u ^ z) & ~s == 0)
                                 for s in masks)
                             for row in rows for z in range(4) if row[z]), default=0)
                    assert 4*b.bit_count() <= n*size*r
                    checked += 1
    # Injections in each row alone can hide most marked points.
    rows = [list(range(4)) for _ in range(8)]
    b = 0b11110001
    assert all(sum(b >> i & 1 for i in row) == 1 for row in rows)
    assert 4*b.bit_count() > len(rows)
    return checked


if __name__ == "__main__":
    print("weighted matrices, equality cases", matrices(), "charts", charts())
