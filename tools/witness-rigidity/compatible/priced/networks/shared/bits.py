"""Two-party tests including exact tree depths and the overlap charge."""

from functools import lru_cache
from itertools import product
from simultaneous import faces, rank


def depth(m):
    # Split each input set in all ways, fixing one local input on one side.
    rows = tuple(sum(a << i for i, a in enumerate(r)) for r in m)

    def splits(v):
        v0 = v ^ (v & -v)
        a = v0
        while a:
            yield a, v ^ a
            a = (a - 1) & v0

    @lru_cache(None)
    def cost(x, y):
        nonlocal rows
        answers = {r & y for i, r in enumerate(rows) if x >> i & 1}
        if answers in ({0}, {y}):
            return 0
        best = 100
        for a, b in splits(x):
            z = cost(a, y)
            if z < best:
                best = min(best, max(z, cost(b, y)))
        for a, b in splits(y):
            z = cost(x, a)
            if z < best:
                best = min(best, max(z, cost(x, b)))
        return 1 + best

    return cost((1 << len(m)) - 1, (1 << len(m[0])) - 1)


def verify(m, q, f, ordered):
    le = (lambda a, b: a <= b) if ordered else (lambda a, b: a == b)
    X = list(product(range(-1, q), repeat=m))
    Y = [(0, 0)] + [(s, b) for s in f if s for b in range(q)]

    def cert(x, y):
        s, b = y
        return {(i, a) for i, a in enumerate(x) if a >= 0 and s >> i & 1 and le(a, b)}

    def ok(x, y):
        return bool(cert(x, y))

    table = [[int(ok(x, y)) for y in Y] for x in X]
    neg = [[1 - v for v in row] for row in table]
    r = (len(f) - 1) * q
    assert len({tuple(row) for row in table}) == (q + 1) ** m
    for p in (0, 2, 3, 5):
        assert rank(table, p) == r
        assert rank(neg, p) == r + 1
    yes = [
        (tuple(a if j == i else -1 for j in range(m)), (1 << i, a))
        for i in range(m)
        for a in range(q)
    ]
    assert len(yes) == m * q
    assert all(x in X and y in Y and ok(x, y) for x, y in yes)
    assert all(not (ok(x, b) and ok(a, y)) for x, y in yes for a, b in yes if x != a)
    # Every certificate has rectangular support. The cover has the claimed size.
    labels = {(i, a) for i in range(m) for a in range(q)}
    assert set().union(*(cert(x, y) for x in X for y in Y)) == labels
    for name in labels:
        rect = {(x, y) for x in X for y in Y if name in cert(x, y)}
        assert rect == set(product({x for x, y in rect}, {y for x, y in rect}))
    if ordered:

        def miss(s, b):
            return tuple(
                (b + 1 if b + 1 < q else -1) if s >> i & 1 else 0 for i in range(m)
            )

        no = [(miss(*y), y) for y in Y]
        assert all(x in X and not ok(x, y) for x, y in no)
        assert all(ok(x, b) or ok(a, y) for x, y in no for a, b in no if y != b)
    if len(X) <= 9:
        assert depth(table) == 1 + r.bit_length()
    return len(X), len(Y), r, m * q, 1 + r.bit_length()


if __name__ == "__main__":
    n = 0
    for m in range(1, 4):
        for f in faces(m):
            if all(1 << i in f for i in range(m)):
                for q, o in product(range(1, 4), [True, False]):
                    verify(m, q, f, o)
                    n += 1
    print("Instances", n)
    for m, q, f in [(3, 1, range(8)), (3, 2, range(8)), (3, 2, [0, 1, 2, 3, 4])]:
        print("Rows, columns, rank, cover, bits", verify(m, q, f, True))
