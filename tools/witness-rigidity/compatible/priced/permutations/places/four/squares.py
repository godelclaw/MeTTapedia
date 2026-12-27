"""Reconstruct the small lower certificate from the exhaustive census."""

from itertools import permutations, product, combinations
from math import prod
from sys import stdin

P = list(permutations(range(4)))
F = [[i for i, p in enumerate(P) if p[k] == k] for k in range(4)]


def square(i, j):
    p = P[i]
    q = (1, 2, 3)[j]
    t, u = sorted(set(range(1, 4)) - {q})

    def move(s):
        a = list(p)
        if s & 1:
            a[0], a[q] = a[q], a[0]
        if s & 2:
            a[t], a[u] = a[u], a[t]
        return P.index(tuple(a))

    return tuple(map(move, range(4)))


S = [s for j in range(3) for i in range(24) if min(s := square(i, j)) == i]


def bits(x):
    return sum(1 << j for j in x)


T = [bits(f) for f in F]


def orientation():
    # Build connected components from the two possible pairings per square.
    chosen = [s for i, s in enumerate(S) if 0xF3F9 >> i & 1]
    assert len(chosen) == 12
    for v in product([0, 1], repeat=12):
        c = {0}
        while True:
            u = c.copy()
            for (a, b, f, d), k in zip(chosen, v):
                for j, l in [(a, b), (f, d)] if k else [(a, f), (b, d)]:
                    if j in c or l in c:
                        c.update([j, l])
            if c == u:
                break
        assert any(set(face) <= c for face in F)


def sign(p):
    return (-1) ** sum(p[i] > p[j] for i, j in combinations(range(4), 2))


def masks():
    a = [[1, -1, -1, 1], [1, 1, 0, 0], [0, 0, 1, 1], [-1, 1, -1, 1]]
    for p in P:
        x = sum(
            prod(a[(i + k) % 3 if i < 3 else i][p[i]] for i in range(4))
            for k in range(3)
        )
        assert x == sign(p)
    assert all(sign(p) % 2 == 1 for p in P)


def bank_data():
    # Translate maximal failures to minimal sets of omitted squares.
    X = [((1 << 18) - 1 - int(m), int(b)) for m, b in [r.split() for r in stdin]]
    assert len(X) == 480
    xx = [bits(v) for v in combinations(range(18), 7)]
    rem = xx
    U = []
    for k in range(2, 6):
        for m, b in sorted(X, key=lambda p: p[1].bit_count()):
            if m.bit_count() == k and any(m & t == m for t in rem):
                rem = [t for t in rem if m & t != m]
                U.append((m, b))
    for m, b in U[::-1]:
        if all(any(mm & t == mm for mm, _ in U if mm != m) for t in xx if m & t == m):
            U.remove((m, b))

    def sat(x, s):
        a, b, c, d = [x >> i & 1 for i in s]
        return a + d == b + c

    assert len(U) == 59
    assert all(
        x % 2
        and not any(x & t == t for t in T)
        and bits(i for i, s in enumerate(S) if not sat(x, s)) == m
        for m, x in U
    )
    rows = [x for _, x in U]
    bank = [bits(i for i, x in enumerate(rows) if sat(x, s)) for s in S]
    assert all(
        any(not (mask & m) for m, _ in U)
        for mask in map(bits, combinations(range(18), 11))
    )
    print("Examples", rows)
    print("Columns", bank)


if __name__ == "__main__":
    orientation()
    masks()
    bank_data()
