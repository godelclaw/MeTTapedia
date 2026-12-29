"""Exhaustive three-bit check via switches, splicing, testing and subtraction."""
from itertools import combinations, product
from math import prod

N = 3
WORDS = range(1 << N)
FULL = len(WORDS) - 1
BITS = [1 << i for i in range(N)]


def masks():
    # A single-site disagreement forces its mask bit to be independent of that site.
    sites = [(b, x) for b in BITS for x in WORDS if not x & b]
    for choices in product((False, True), repeat=len(sites)):
        u = [0] * len(WORDS)
        for (b, x), mark in zip(sites, choices):
            if mark:
                u[x] |= b
                u[x | b] |= b
        yield tuple(u)


def bad_pair(u):
    return next(((x, y) for x, y in combinations(WORDS, 2)
                 if not (x ^ y) & ~(u[x] ^ u[y])), None)


def stable(u):
    return all((x ^ y) & u[x] or u[x] == u[y] for x in WORDS for y in WORDS)


def branch_masks():
    return {tuple((s | b) if (x & b) == h else FULL for x in WORDS)
            for s in WORDS for b in BITS for h in (0, b)}


def mix(u, a, b):
    return (a & ~u) | (b & u)


def degree(u, a, b):
    return sum(x == mix(u[x], a, b) for x in WORDS)


def witness(u, x, y):
    # At a site unused by x, supply y instead.
    a, b = mix(u[x], x, y), mix(u[x], y, x)
    assert degree(u, a, b) >= 2
    den = 4 * (N + 1)
    mass = 0
    for z in WORDS:
        errors = (z ^ mix(u[z], a, b)).bit_count()
        mass += (den - 1) ** (N - errors)
    assert 2 * mass > 3 * den**N


def signed(u):
    # When bit 2 is zero the first two bits have independent odds 1:2 and 1:3.
    # Otherwise give their four settings correlated weights, with neutral tests.
    m = [6, 3, 2, 1, 5, 1, 1, 7]
    tests = [((-1, 5), (2, -2)), ((3, -3), (0, 4))]
    for a, b in tests:
        values = [(a[x & 1], b[(x >> 1) & 1], 1) if x < 4 else (1, 1, 1)
                  for x in WORDS]
        for i in range(N):
            for x in WORDS:
                y = x ^ (1 << i)
                assert m[x]*values[x][i] + m[y]*values[y][i] == m[x] + m[y]
        assert sum(m[x] * prod(values[x][i] for i in range(N) if u[x] & (1 << i))
                   for x in WORDS) == sum(m)


def sinks(u):
    # For each face, force the outmap to vanish on the free coordinates.
    for free in WORDS:
        for fixed in WORDS:
            if fixed & free:
                continue
            if sum((x & ~free) == fixed and not (x ^ u[x]) & free for x in WORDS) != 1:
                return False
    return True


def three_sources():
    # Two sites, and the choice of source at each depends only on the other bit.
    words = list(product((0, 1), repeat=2))
    pools = list(product((0, 1), repeat=6))
    count = 0
    for a, b, c, d in product(range(3), repeat=4):
        m = {x: ((a, b)[x[1]], (c, d)[x[0]]) for x in words}
        pairs = all(any(x[i] != y[i] and m[x][i] == m[y][i] for i in range(2))
                    for x, y in combinations(words, 2))
        def fits(x, p):
            return p[m[x][0]] == x[0] and p[3+m[x][1]] == x[1]
        assert pairs == all(sum(fits(x, p) for x in words) == 1 for p in pools)
        count += pairs
    print(count)


def run():
    branches = branch_masks()
    assert all(map(stable, branches))
    total = aligned = universal = failed = 0
    for u in masks():
        total += 1
        good = stable(u)
        aligned += good
        assert good == all(bad_pair(tuple(z & ~w for z, w in zip(v, u))) is None
                           for v in branches)
        pair = bad_pair(u)
        assert (pair is None) == all(degree(u, a, b) == 1 for a, b in product(WORDS, repeat=2))
        assert (pair is None) == sinks(u)
        if pair is None:
            universal += 1
            signed(u)
        else:
            failed += 1
            witness(u, *pair)
    print(total, len(branches), aligned, universal, failed)
    assert 0 < aligned < universal < total


if __name__ == "__main__":
    run()
    three_sources()
