"""Direct tests of the cover bound and kernel vectors in small characteristics."""

from itertools import combinations
from math import comb, prod
from random import Random
from subsets import paired, rank


def vector(row, u, ids):
    return [int(u <= s) * prod(row[x] for x in s - u) for s in ids]


def tests(n, t, p, rng):
    d = n - 2 * t
    ids = [frozenset(s) for s in combinations(range(n), t)]
    heads = [frozenset(s) for s in combinations(range(n), p - 1)]
    H = rng.sample(heads, d)
    assert t >= p - 1
    ws = [
        (j, next(i for i, h in enumerate(H) if h <= s))
        for j, s in enumerate(ids)
        if any(h <= s for h in H)
    ]

    def test(b, identity=False):
        a = paired(n, t, b=b)
        k = rank(a, p)
        v = [vector(b[i], ids[j] - H[i], ids) for j, i in ws]
        assert all(sum(x * y for x, y in zip(row, w)) % p == 0 for row in a for w in v)
        if identity:
            for w, (j, _) in zip(v, ws):
                assert w == [int(k == j) for k in range(len(ids))]
        assert k <= comb(n, t) - len(ws)
        return k, rank(v, p)

    unit = test([[int(x in h) for x in range(n)] for h in H], True)
    repeated = test([[1] * n for _ in range(d)])
    ordinary = test([[rng.randrange(p) for _ in range(n)] for _ in range(d)])
    print(n, t, p, len(ws), unit, repeated, ordinary)
    return repeated[1] < len(ws)


if __name__ == "__main__":
    rng = Random(72)
    print(
        "n t p covered then (matrix rank, vector rank) at coordinate, repeated, random rows"
    )
    cases = [
        (6, 2, 2),
        (7, 3, 2),
        (8, 2, 3),
        (8, 3, 3),
        (9, 3, 3),
        (9, 4, 5),
        (10, 4, 5),
    ]
    drops = [tests(*x, rng) for x in cases]
    assert any(drops)
    # A characteristic assumption cannot be omitted.
    m = paired(5, 2, b=[[1] * 5])
    assert rank(m, 3) == 9 and rank(m, 5) == 10
