"""Verify signed diagrams, cut rank and integer bias inequalities."""
from collections import Counter
from fractions import Fraction
from itertools import product
from math import prod
from random import Random

from check_filtration import signed_four, rank
from check_interpolation import coefficients
from quadratic import Quadratic


def reconstruct(table):
    n = len(table).bit_length()-1
    c = coefficients(table, 3)
    return Quadratic(c[0], tuple(c[1 << i] for i in range(n)),
                     tuple(tuple(c[(1 << i)+(1 << j)] for j in range(i+1, n))
                           for i in range(n)))


def check(q, table, weights, stats):
    n = q.n
    diagram = q.compile()
    result = [0]*3
    for x, t in enumerate(table):
        path = 0
        for i, step in enumerate(diagram.steps):
            path = step[path][x >> i & 1]
        assert diagram.values[path] == t
        result[t] += prod(pair[x >> i & 1] for i, pair in enumerate(weights))
    assert tuple(result) == diagram.partition(weights)
    size = 1 << n
    score = 3*table.count(0)-size
    sparse = 16*(size-table.count(0)) <= 7*size
    for k, width in enumerate(diagram.widths()):
        rows = {tuple(table[x::1 << k]) for x in range(1 << k)}
        assert len(rows) == width
        r = rank(tuple(q.cross(i, j) for j in range(k, n)) for i in range(k))
        assert width <= 3**(r+1)
        assert score**2 * 4**r <= 4 * size**2 * 3**r
        stats["cuts"] += 1
        if sparse:
            assert r <= 7 and width <= 6561
            stats["sparse max rank"] = max(stats["sparse max rank"], r)
            stats["sparse max width"] = max(stats["sparse max width"], width)
    stats["sparse"] += int(sparse)
    stats["tables"] += 1


def main():
    stats = Counter()
    for signed in signed_four():
        table = [signed.get(x, 0)*(-1)**x.bit_count() % 3 for x in range(16)]
        check(reconstruct(table), table, ((2, 1), (0, 7), (4, 5), (1, 0)), stats)
    print("Nonzero four-bit quadratics up to scale", dict(stats))
    stats = Counter()
    rng = Random(8291)
    for n in range(11):
        for _ in range(32):
            q = Quadratic(rng.randrange(3), tuple(rng.randrange(3) for _ in range(n)),
                          tuple(tuple(rng.randrange(3) for _ in range(i))
                                for i in reversed(range(n))))
            table = [q.evaluate(bits[::-1]) for bits in product(range(2), repeat=n)]
            p = [Fraction(rng.randrange(12), 11) for _ in range(n)]
            check(q, table, [(1-v, v) for v in p], stats)
    print("Rational weights", dict(stats))

    # Inner product attains exponential width at an unrestricted cut.
    k = 12
    hard = Quadratic(0, (0,)*(2*k), tuple(tuple(int(j-i == k)
                     for j in range(i+1, 2*k)) for i in range(2*k))).compile()
    assert hard.widths()[k] == 1 << k
    dist = [1, 0, 0]
    for _ in range(k):
        dist = [3*x+dist[i-1] for i, x in enumerate(dist)]
    assert hard.partition([(1, 1)]*(2*k)) == tuple(dist)
    print("Twelve independent products", hard.widths(), tuple(dist))

    # Dense mixed matrix with every entry nonzero. The polynomial is
    # (sum of bits)^2 - 1, nonzero just at multiples of three.
    n = 512
    soft = Quadratic(2, (1,)*n, tuple((2,)*i for i in reversed(range(n)))).compile(3)
    c = [1, 0, 0]
    for _ in range(n):
        c = [x+2*c[i-1] for i, x in enumerate(c)]
    assert soft.partition([(1, 2)]*n) == (c[1]+c[2], 0, c[0])
    print("Dense quadratic", n, "bits", max(soft.widths()), "peak states",
          sum(soft.widths()[:-1]), "nonterminal states")


if __name__ == "__main__":
    main()
