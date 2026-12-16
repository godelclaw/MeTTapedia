"""Exhaustive base cases for the ternary quadratic classification."""
from collections import Counter
from itertools import combinations, product

from check_endpoint import closures
from spins import degree_sequence, evaluate, linear, matrix, next_level, pairs, residue, spin


def direct(n, q):
    plus = minus = 0
    for x in range(1 << n):
        y = residue(q[0] + sum(v*(-1 if ((x >> i) ^ (x >> j)) & 1 else 1)
                                for v, (i, j) in zip(q[1:], pairs(n), strict=True)))
        plus |= (y == 1) << x
        minus |= (y == -1) << x
    return plus, minus


def uniform(n, a):
    """Can all edge signs be made equal by changing coordinate signs?"""
    return (all(a[i][j] for i, j in pairs(n)) and
            len({a[i][j]*a[j][k]*a[k][i] for i, j, k in combinations(range(n), 3)}) <= 1)


def columns(n, support):
    """Boolean affine reads up to complementation, excluding constants."""
    points = [x for x in range(1 << n) if (support >> x) & 1]
    result = set()
    for c in product(range(3), repeat=n):
        if next((v for v in c if v), 0) != 1:
            continue
        values = [sum(a for i, a in enumerate(c) if (x >> i) & 1) % 3 for x in points]
        if len(set(values)) == 2:
            result.add(tuple(v != values[0] for v in values))
    return len(result)


def contractible(n, support):
    for i, j in pairs(n):
        mask = spin(n, i) ^ spin(n, j)
        if (support & mask) in (0, support):
            return True
    return False


def inspect(n, q):
    a = matrix(n, q)
    p, m = evaluate(n, q)
    hits = p | m
    w = hits.bit_count()
    size = 1 << n
    if direct(n, q) != (p, m) or p & m or w*8 > 3*size:
        raise AssertionError((n, q, "evaluation"))
    if not w:
        if any(q):
            raise AssertionError((n, q, "zero"))
        return
    if min(degree_sequence(a)) == 0:
        return
    if w*4 < size or (w*4 == size and n > 4):
        raise AssertionError((n, q, "minimum"))
    if n >= 7 and not (contractible(n, hits) or uniform(n, a)):
        raise AssertionError((n, q, "shape"))
    if closures(n, hits)[1][1] != w:
        raise AssertionError((n, q, "quadratic closure"))
    if w*8 == 3*size:
        if n > 6:
            raise AssertionError((n, q, "endpoint"))
        # The distinguished homogenizing vertex may belong to the
        # active set, or one can use an extra unused vertex instead.
        counts = {columns(n, hits)}
        for i in range(n):
            counts.add(columns(n, hits & ~spin(n, i)))
        return "".join("0+-"[x] for x in q), sorted(counts)


def test_extensions(n, t, w):
    p, m = evaluate(n, t)
    if p & m or (p | m).bit_count() != w:
        raise AssertionError(("extension", n, t, w))


def test_linear(n):
    rows = linear(n)
    if len({u for u, _, _ in rows}) != 3**n:
        raise AssertionError(("incomplete", n))
    for u, p, m in rows:
        for x in range(1 << n):
            value = residue(sum(-v if (x >> i) & 1 else v for i, v in enumerate(u)))
            if ((p >> x) & 1, (m >> x) & 1) != (value == 1, value == -1):
                raise AssertionError(("linear mask", n, u, x))


def main():
    parents = [(0,)]
    total = Counter()
    attempts = 0
    for n in range(2, 9):
        test_linear(n-1)
        attempts += len(parents)*(n-1)*3**(n-1)
        parents = list(next_level(n-1, parents, test_extensions))
        print("Spins", n, "orbits including isolated vertices and zero", len(parents))
        for q in parents:
            r = inspect(n, q)
            if r is not None:
                total[n] += 1
                print("  endpoint", *r)
    print("Extensions tested", attempts)
    print("Endpoint with all spins active", dict(total))


if __name__ == "__main__":
    main()
