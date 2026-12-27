"""Independent checks for recovery of two-lists from proper colourings."""

from collections import Counter
from itertools import combinations, product

C = range(3)


def start(a, b):
    return tuple(0 if i == a or i != j else 1 + (i == b) for i in C for j in C)


def step(s, a, b):
    out = []
    for i in C:
        for j in C:
            z = max(s[3 * i + k] for k in C if k != j)
            out.append(0 if j == a or z == 0 else (2 if j == b else z))
    return tuple(out)


def close(s):
    return max(s[3 * i + j] for i in C for j in C if i != j)


def nextpair(s, a, b):
    return step(s[:9], a, b) + step(s[9:], b, a)


def begin(a, b):
    return start(a, b) + start(b, a)


def le(s, t):
    return all(i <= j for i, j in zip(s, t))


def place(pool, t):
    if t in pool or any(le(s, t) for s in pool):
        return
    pool.difference_update([s for s in pool if le(t, s)])
    pool.add(t)


def fixed_point():
    """Two simultaneous ternary reachability tables, anchored at a difference."""
    pool = [set(), {begin(0, 1)}]
    while True:
        old = [s.copy() for s in pool]
        for parity in [1, 0]:
            for s, a, b in product(pool[parity], C, C):
                place(pool[1 - parity], nextpair(s, a, b))
        if old == pool:
            break
    assert any(le(t, begin(0, 1)) for t in pool[1])
    for s in pool[0]:
        assert max(close(s[:9]), close(s[9:])) == 2
    for parity in [0, 1]:
        for s, a, b in product(pool[parity], C, C):
            nxt = nextpair(s, a, b)
            assert any(le(t, nxt) for t in pool[1 - parity])
    print("minimal tables by parity", list(map(len, pool)))


def criterion(n, edges):
    """Two-colour and count edges within each connected component."""
    neighbors = [set() for _ in range(n)]
    for a, b in edges:
        neighbors[a].add(b)
        neighbors[b].add(a)
    side = {}
    for root in range(n):
        if root in side:
            continue
        side[root] = 0
        stack = [root]
        size = twice = 0
        while stack:
            v = stack.pop()
            size += 1
            twice += len(neighbors[v])
            for w in neighbors[v]:
                if w not in side:
                    side[w] = 1 - side[v]
                    stack.append(w)
                elif side[w] == side[v]:
                    return False
        if twice > 2 * size:
            return False
    return True


def census():
    total = Counter()
    for n in range(7):
        words = list(product(C, repeat=n))
        universal = (1 << len(words)) - 1
        pairs = list(combinations(range(n), 2))
        good = {
            e: sum(1 << j for j, y in enumerate(words) if y[e[0]] != y[e[1]])
            for e in pairs
        }
        rows = {
            x: sum(
                1 << j
                for j, y in enumerate(words)
                if all(b != a for a, b in zip(x, y, strict=True))
            )
            for x in words
        }
        for mask in range(1 << len(pairs)):
            edges = [e for i, e in enumerate(pairs) if mask >> i & 1]
            live = universal
            for e in edges:
                live &= good[e]
            distinct = {r & live for r in rows.values()}
            exact = len(distinct - {0}) == 3**n
            assert criterion(n, edges) == exact
            total["graphs"] += 1
            total["all extend"] += 0 not in distinct
            total["recoverable"] += exact
            if n == 5 and edges == list(product(range(2), range(2, 5))):
                x, z = (1, 0, 0, 1, 2), (0, 1, 0, 1, 2)
                assert rows[x] & live == rows[z] & live
                assert 0 not in distinct and len(distinct) == 225
                print(
                    "K(2,3) shared extensions",
                    [y for j, y in enumerate(words) if (rows[x] & live) >> j & 1],
                )
    print(dict(total))


if __name__ == "__main__":
    fixed_point()
    census()
