"""Direct finite checks of selection from an unknown family of requests."""

from collections import Counter
from functools import cache
from itertools import combinations, product
from math import prod


def join(bits):
    v = 0
    for bit in bits:
        v |= bit
    return v


def subsets(n):
    return range(1 << n)


def monotone(n):
    """Truth tables of all monotone bits on subsets of n requests."""
    for b in subsets(1 << n):
        if all(
            not (b >> u & 1) or b >> (u | (1 << i)) & 1
            for u in subsets(n)
            for i in range(n)
        ):
            yield b


@cache
def partitions(full, bits, m):
    """Enumerate all partitions induced by a simultaneous batch of m questions."""
    if not m:
        return {(full,)}
    return {
        tuple(sorted(c for a in blocks for c in (a & b, a & ~b) if c))
        for blocks in partitions(full, bits, m - 1)
        for b in bits
    }


def solve(offers, n, monos=None):
    """Exact recursion. Branches may use different allowed suffix schedules."""
    full = (1 << (1 << n)) - 1
    live = tuple(sum(1 << u for u in subsets(n) if u & w) for w in offers)
    permits = live + (full ^ join(live),)
    bits = monos or tuple(
        sorted(
            {join(ss) for m in range(len(offers) + 1) for ss in combinations(live, m)}
        )
    )

    @cache
    def can(domain, shapes):
        if not domain:
            return True
        if not shapes:
            return False
        if () in shapes and any(domain & ~p == 0 for p in permits):
            return True
        for b in {s[0] for s in shapes if s}:
            tails = tuple(s[1:] for s in shapes if s and s[0] == b)
            if any(
                all(can(a & domain, tails) for a in split)
                for split in partitions(full, bits, b)
            ):
                return True
        return False

    return can


def cover(offers):
    return next(
        m
        for m in range(len(offers) + 1)
        if any(join(ss) == join(offers) for ss in combinations(offers, m))
    )


def probe_inputs(offers, n):
    """All active request sets obtained by excluding selected witnesses."""
    return join(
        1 << (((1 << n) - 1) ^ join(ss))
        for m in range(len(offers) + 1)
        for ss in combinations(offers, m)
    )


def all_incidence():
    n = 3
    full = (1 << (1 << n)) - 1
    mono = tuple(monotone(n))
    assert len(mono) == 20
    counts = Counter()
    shapes = ((), (0,), (1,), (2,), (3,), (1, 1), (0, 1), (1, 0), (1, 1, 1))
    families = [
        tuple(ss) for m in range(len(shapes) + 1) for ss in combinations(shapes, m)
    ]
    capacities = [
        max((prod(k + 1 for k in s) for s in family), default=0) for family in families
    ]
    for offers in product(subsets(n), repeat=3):
        t = cover(offers)
        counts[t] += 1
        # Test all monotone bits on probe inputs, then only pool tests on all inputs.
        lower = solve(offers, n, mono)
        upper = solve(offers, n)
        probes = probe_inputs(offers, n)
        for family, c in zip(families, capacities):
            assert lower(probes, family) == upper(full, family) == (t < c), (
                offers,
                family,
                t,
            )
        lower.cache_clear()
        upper.cache_clear()
    print("3x3 cover histogram", sorted(counts.items()))
    print(
        "schedule families",
        len(families),
        "comparisons",
        sum(counts.values()) * len(families),
    )


def controls():
    mono = tuple(monotone(3))
    # Restricting active requests to singletons and the empty set changes the answer.
    singleton = 1 | 2 | 4 | 16
    identity = solve((1, 2, 4), 3, mono)
    assert identity(singleton, ((2,),))
    assert not identity(255, ((2,),))
    assert identity(255, ((1, 1),))
    # Overlap: all three pairs of a triangle cover the same three points in pairs.
    triangle = solve((3, 5, 6), 3)
    assert triangle(255, ((2,),)) and not triangle(255, ((1,),))
    assert cover((3, 5, 6)) == 2
    # Without a limit on changes, two unrestricted bits suffice on all inputs.
    code = [0 if u == 0 else (u & -u).bit_length() for u in subsets(3)]
    bits = tuple(
        sum(1 << u for u, c in enumerate(code) if c >> i & 1) for i in range(2)
    )
    assert solve((1, 2, 4), 3, bits)(255, ((2,),))
    assert not set(bits) <= set(mono)
    print("promise, overlapping answers and nonmonotone controls passed")


def optimize():
    count = 0
    for r in range(1, 7):
        for k in range(13):
            q, h = divmod(k, r)
            optimum = (q + 2) ** h * (q + 1) ** (r - h)
            for cuts in combinations(range(k + r), r):
                b = tuple(j - i - 1 for i, j in zip((-1,) + cuts, cuts))
                size = prod(v + 1 for v in b)
                assert size <= optimum
                assert (size == optimum) == (
                    sum(b) == k and all(v in (q, q + 1) for v in b)
                )
                count += 1
    print("profiles with slack", count)


if __name__ == "__main__":
    all_incidence()
    controls()
    optimize()
