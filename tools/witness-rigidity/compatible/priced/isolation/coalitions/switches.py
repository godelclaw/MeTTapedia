"""Check both sides of each local trade and the translated pair tables."""
from collections import Counter
from itertools import combinations, product


# n, second center, three rows, additional fixed blocks
GRIDS = [
    (71, 30, [(70, 1, 60), (7, 16, 65), (51, 54, 26)], []),
    (83, 35, [(82, 1, 68), (30, 56, 39), (76, 13, 58)], [(0, 3, 51, 75)]),
    (95, 62, [(94, 1, 88), (38, 82, 53), (10, 37, 41)],
     [(0, 3, 19, 65), (0, 5, 22, 77)]),
    (107, 97, [(106, 1, 81), (64, 87, 40), (103, 59, 52)],
     [(0, 18, 37, 71), (0, 14, 31, 46), (0, 5, 13, 35)]),
    (131, 115, [(130, 1, 125), (94, 68, 19), (61, 102, 22)],
     [(0, 14, 86, 113), (0, 9, 57, 88), (0, 11, 66, 89), (0, 4, 50, 123), (0, 16, 87, 107)])]


def pairs(rows):
    return Counter(pair for r in rows for pair in combinations(sorted(r), 2))


def check(n, z, grid, fillers):
    d = (n+1)//3

    def starters(b):
        r, s = (z, 0) if b else (0, z)
        return {frozenset(x) for x in ([(r, *t) for t in grid] +
                                       [(s, *t) for t in zip(*grid)] + fillers)}

    def translate(b, i):
        return {frozenset((i + t) % n for t in r) for r in starters(b)}

    assert pairs(starters(0)) == pairs(starters(1))
    candidates = set()
    for i in range(n):
        local = translate(0, i) | translate(1, i)
        assert not candidates.intersection(local)
        candidates.update(local)
        for b in (0, 1):
            triples = Counter(j for r in translate(b, i) for j in r
                              if (j-1) % n in r and (j+1) % n in r)
            assert triples == Counter({i: 1}) if not b else not triples
    assert len(candidates) == n*(12 + len(fillers))
    assert all(len(r) == 4 for r in candidates)
    # Check every local word with neighbors chosen independently.
    for a, b, c in product(range(2), repeat=3):
        around = translate(a, n-1) | translate(b, 0) | translate(c, 1)
        west, east = ({r for r in around if {0, t} <= r} for t in [n-1, 1])
        assert len(west) == len(east) == 2 and len(west | east) == 3+b
    for word in [(0,)*n, (1,)*n, tuple(i % 2 for i in range(n)),
                 tuple(int(i in (0, n-1, n//3)) for i in range(n))]:
        rows = set().union(*(translate(b, i) for i, b in enumerate(word)))
        assert 4*len(rows) == d*n
        cnt = pairs(rows)
        assert all(cnt[i, j] == 1 + (j-i in (1, n-1)) for i, j in combinations(range(n), 2))
        cols = [{r for r in rows if j in r} for j in range(n)]
        for i, x in enumerate(cols):
            assert len(x) == d
            rivals = [x & y for j, y in enumerate(cols) if i != j]
            assert max(len(y | z) for y, z in combinations(rivals, 2)) == 3+word[i]
    print(n, "objects,", len(rows), "rows,", len(candidates), "possible rows, values", d-3, d-4)


if __name__ == "__main__":
    for params in GRIDS:
        check(*params)
