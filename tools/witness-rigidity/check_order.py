"""Exact cut tests and independent subset minimization over every physical order."""
from collections import Counter
from itertools import combinations_with_replacement
from random import Random

from read_order import best, cut_rank, profile
from witness import Code


def words(code):
    """Expand each message once. This check is independent of the width formula."""
    for z in range(1 << len(code.columns)):
        if sum(c for j, c in enumerate(code.columns) if (z >> j) & 1) % code.modulus == code.target:
            yield sum(((0 if j is None else (z >> j) & 1) ^ b) << i
                      for i, (j, b) in enumerate(code.wires))


def direct(points, mask):
    """Group live rows by their set of suffixes and check disjointness."""
    rows = {}
    for z in points:
        rows.setdefault(z & mask, set()).add(z & ~mask)
    distinct = {frozenset(x) for x in rows.values()}
    if sum(map(len, distinct)) != len(set().union(*distinct)):
        raise AssertionError("Overlapping unequal rows")
    return len(distinct)


def optimum(code):
    """The last read deletes a single bit of the subset in the recurrence."""
    points = tuple(words(code))
    opt = [0]*(1 << len(code.wires))
    for mask in range(len(opt)):
        rank = direct(points, mask)
        if rank != cut_rank(code, mask):
            raise AssertionError(("cut formula", code, mask, rank))
        prev = []
        rest = mask
        while rest:
            prev.append(opt[mask ^ (rest & -rest)])
            rest &= rest-1
        opt[mask] = max(rank, min(prev, default=0))
    return opt[-1]


def verify(code, seen):
    target, order = best(code)
    found = optimum(code)
    if found != target or max(profile(code, order)) != target:
        raise AssertionError((code, target, found, order))
    seen[found] += 1
    return 1 << len(order)


def sample(rng, sizes, free, pins, target):
    wires = [(i, rng.randrange(2)) for i, k in enumerate(sizes+free) for _ in range(k)]
    wires.extend((None, rng.randrange(2)) for _ in range(pins))
    rng.shuffle(wires)
    columns = tuple(rng.choice((1, 2)) for _ in sizes) + (0,)*len(free)
    return Code(tuple(wires), columns, target)


def exact(rng):
    seen = Counter()
    cuts = 0
    for k in (0, 4, 5, 6, 7):
        for sizes in combinations_with_replacement(range(1, 4), k):
            for free, pins in [((), 0), ((2,), 0), ((1, 2), 1)]:
                if sum(sizes+free)+pins <= 11:
                    for target in range(3):
                        cuts += verify(sample(rng, sizes, free, pins, target), seen)
    # The second-weight width-six example.
    triple = Code(tuple((i, 0) for _ in range(3) for i in range(5)), (1,)*5, 1)
    cuts += verify(triple, seen)
    print("order optima", sorted(seen.items()), "cuts", cuts, flush=True)


def other_moduli(rng):
    cuts = 0
    for q in (1, 2, 3, 4, 5, 6, 7, 9):
        for n in range(8):
            for _ in range(8):
                columns = tuple(rng.randrange(q) for _ in range(n))
                wires = [(j, rng.randrange(2)) for j in range(n)]
                for _ in range(rng.randrange(5)):
                    wires.append((rng.choice([None] + list(range(n))), rng.randrange(2)))
                rng.shuffle(wires)
                code = Code(tuple(wires), columns, rng.randrange(q), q)
                points = tuple(words(code))
                for _ in range(12):
                    mask = rng.randrange(1 << len(wires))
                    if cut_rank(code, mask) != direct(points, mask):
                        raise AssertionError(("other modulus", code, mask))
                    cuts += 1
    print("other cut checks", cuts, flush=True)


def large():
    for m in (3, 6, 12, 24, 60, 120):
        k = m+2
        code = Code(tuple((i, 0) for _ in range(3) for i in range(k)), (1,)*5 + (0,)*(k-5), 1)
        a, order = best(code)
        good = max(profile(code, order))
        bad = cut_rank(code, (1 << k)-1)
        if a != good or a != 6 or 4*bad != 5*(1 << m):
            raise AssertionError(("triplicate", m, good, bad))
        print("m", m, "wires", 3*k, "grouped", good, "split", bad)


if __name__ == "__main__":
    rng = Random(25766)
    exact(rng)
    other_moduli(rng)
    large()
