"""Direct interpolation on observed patterns and unrelated finite tables."""
from itertools import product
from math import comb
from random import Random


def degree(reads, target, p):
    """Grow the space by multiplying current basis elements by each reading."""
    basis = {}

    def reduce_row(row, insert=False):
        for j in range(len(row)):
            a = row[j]
            if not a:
                continue
            if j not in basis:
                if insert:
                    inv = pow(a, -1, p)
                    basis[j] = tuple(x * inv % p for x in row)
                return True
            row = tuple((x - a * y) % p for x, y in zip(row, basis[j]))
        return False

    assert any(target)
    current = [(1,) * len(target)]
    d = 0
    while current:
        fresh = []
        for u in current:
            if reduce_row(u, True):
                fresh.append(u)
        if not reduce_row(target):
            return d
        current = [tuple(x*y % p for x, y in zip(u, v)) for u in fresh for v in reads]
        d += 1
    return None


def layer_checks(p):
    cases = tests = 0
    for n in range(1, 9):
        for k in range(1, n+1):
            xs = [x for x in range(1 << n) if not x or x.bit_count() == k]
            xs += xs[:2]  # repeated measurements
            reads = [tuple((x >> i) & 1 for x in xs) for i in range(n)]
            target = tuple(int(not x) for x in xs)
            q = 1
            while k % (q*p) == 0:
                q *= p
            d = min(q, n-k+1)
            assert degree(reads, target, p) == d
            assert q == next(i for i in range(1, k+1) if comb(k, i) % p)
            for a in range(1 << n):
                if a.bit_count() != k + d - 1:
                    continue
                points = [x for x in xs[1:-2] if x & a == x]
                for t in range(1 << n):
                    if t.bit_count() < d:
                        assert sum(x & t == t for x in points) % p == int(t == 0)
                        tests += 1
            cases += 1
    return cases, tests


def random_table(rng, p):
    size = rng.randint(2, 6)
    points = rng.sample(list(product(range(p), repeat=3)), size)
    # Force constant and linearly dependent observations.
    reads = list(zip(*points)) + [tuple((a+b) % p for a, b, _ in points), (1,) * size]
    target = (1,) + tuple(rng.randrange(p) for _ in range(size-1))
    return reads, target


def tensor_checks(rng, p):
    for _ in range(100):
        u, s = random_table(rng, p)
        v, t = random_table(rng, p)
        rows = [tuple(a for a in read for _ in t) for read in u]
        rows.extend(tuple(b for _ in s for b in read) for read in v)
        target = tuple(a*b % p for a in s for b in t)
        assert degree(rows, target, p) == degree(u, s, p) + degree(v, t, p)
    # Losing a reading can make extension impossible.
    assert degree([(0, 0, 1)], (1, 0, 0), p) is None
    # A joint reading can reduce the degree.
    reads = [(0, 0, 1, 1), (0, 1, 0, 1)]
    f = (0, 0, 0, 1)
    assert degree(reads, f, p) == 2 and degree(reads + [f], f, p) == 1


if __name__ == "__main__":
    rng = Random(13459)
    for p in (2, 3, 5, 7):
        a, b = layer_checks(p)
        tensor_checks(rng, p)
        print(f"p={p} layers={a} signed moments={b} products=100")
