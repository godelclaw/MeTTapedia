"""Exhaustive optimal deterministic and randomized coverage on small cubes."""
from itertools import product
from math import comb


def optimum(n, h):
    size = 1 << n
    volume = sum(comb(n, k) for k in range(h+1))
    words = range(size)
    balls = [sum(1 << x for x in words if (x ^ y).bit_count() <= h) for y in words]
    assert all(b.bit_count() == volume for b in balls)
    best = [(-1, None)]*(size+1)
    for code in range(1, 1 << size):
        hit = 0
        for y in words:
            if code >> y & 1:
                hit |= balls[y]
        m = code.bit_count()
        if hit.bit_count() > best[m][0]:
            best[m] = (hit.bit_count(), [i for i in words if code >> i & 1])
    for m, (v, centers) in enumerate(best[1:], 1):
        assert v <= min(size, m*volume)
        if h == 0:
            assert v == m
        # The public coin translates the input and the answer.
        f = [min(centers, key=lambda y: (x ^ y).bit_count()) for x in words]
        assert all(sum((x ^ (f[x ^ w] ^ w)).bit_count() <= h for w in words) == v
                   for x in words)
    return [v for v, _ in best[1:]]


def general():
    # Exhaust all binary message protocols on three inputs and three outputs.
    # A code is just the set of outputs used by a decoder.
    for rel in range(1 << 9):
        def score(x, y):
            return rel >> (3*x+y) & 1
        best_code = max(sum(max(score(x, a), score(x, b)) for x in range(3))
                        for a, b in product(range(3), repeat=2))
        best_protocol = max(sum(score(x, g[f[x]]) for x in range(3))
                            for f in product(range(2), repeat=3)
                            for g in product(range(3), repeat=2))
        assert best_code == best_protocol
    print("512 relations")


if __name__ == "__main__":
    general()
    for n in range(1, 5):
        for h in range(n+1):
            values = optimum(n, h)
            print(n, h, "optimum hits by alphabet size", values)
            if (n, h) == (4, 1):
                assert values[2] == 13 < 3*5
