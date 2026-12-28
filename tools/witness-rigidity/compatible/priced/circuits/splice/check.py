"""Exact, root-free fourth moment checks."""

from fractions import Fraction
from itertools import product
from random import Random


def checks(m, n, P, f, g):
    # All masses are perfect squares of rational amplitudes.
    X = list(product(range(m), range(n)))
    cross = four = 0
    for (a, b), (c, d) in product(X, repeat=2):
        if P[a, d] and P[c, b]:
            cross += (P[a, b] * P[c, d]) ** 2
        four += P[a, b] * P[a, d] * P[c, b] * P[c, d]
    l = sum(P[a, b] * f[a] * g[b] for a, b in X)
    u = sum(v * v for v in f)
    v = sum(z * z for z in g)
    assert l**4 <= four * (u * v) ** 2
    assert four <= cross
    return cross > four


def grids():
    strict = 0
    for values in product(range(3), repeat=9):
        P = dict(zip(product(range(3), repeat=2), values))
        strict += checks(3, 3, P, [1, 2, 3], [2, 2, 1])
    rng = Random(377)
    for _ in range(100):
        P = {k: rng.randrange(6) for k in product(range(4), range(5))}
        checks(
            4,
            5,
            P,
            [rng.randrange(-5, 6) for _ in range(4)],
            [rng.randrange(-5, 6) for _ in range(5)],
        )
    print("strict", strict, "of", 3**9)


def planes():
    for q in (2, 3, 5, 7, 11, 13, 17, 19):
        # For each line, count its points on every other line.
        lines = {
            (a, b): {(x, (a * x + b) % q) for x in range(q)}
            for a, b in product(range(q), repeat=2)
        }
        P = sum(map(len, lines.values()))
        delta = Fraction(P, q**4)
        counts = set()
        for L in lines.values():
            peers = {x: 0 for x in L}
            for M in lines.values():
                shared = L & M
                for x in shared:
                    peers[x] += len(shared)
            counts.update(peers.values())
        assert counts == {2 * q - 1}
        assert delta == Fraction(1, q)
        assert Fraction(min(counts), q**4) == (2 - delta) * delta**3
        print(q, delta, counts.pop())


if __name__ == "__main__":
    grids()
    planes()
