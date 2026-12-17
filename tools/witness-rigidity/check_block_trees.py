"""Prescribed block trees, minimum outside occurrences, and rectangle closure."""

from collections import Counter, defaultdict
from functools import cache
from itertools import permutations, product


# A tree is None for a block literal and (absorber, left, right) otherwise.
@cache
def trees(c):
    if c == 1:
        return (None,)
    return tuple((a, t, u) for i in range(1, c) for a in range(2)
                 for t in trees(i) for u in trees(c-i))


def price(t, parent=None):
    if t is None:
        return 2 if parent is None else 1
    a, left, right = t
    raw = price(left, a) + price(right, a)
    return raw + int(a != parent and uniform(t, a))


def uniform(t, a):
    return t is None or t[0] == a and uniform(t[1], a) and uniform(t[2], a)


@cache
def states(t):
    """Minimize over all active assemblies, indexed by available constants.

    A side subtree with no block variables supplies either constant.
    One literal suffices. Wrapping twice with the same absorber adds
    no further outputs, so we need at most two successive wrappers.
    """
    base = {}
    if t is None:
        base[0] = 0
    else:
        a, left, right = t
        neutral = 1 << (1-a)
        for u, i in states(left).items():
            for v, j in states(right).items():
                if u & v & neutral:
                    key = u | v
                    base[key] = min(base.get(key, i+j), i+j)
    result = {}
    for mask, cost in base.items():
        for added in range(4):
            k = mask | added
            n = cost + added.bit_count()
            result[k] = min(result.get(k, n), n)
    return result


# Constant a is coded by -1-a, positive values represent surviving subsets.
def combine(a, u, v, left_size):
    if -1-a in (u, v):
        return -1-a
    live = max(0, u) | (max(0, v) << left_size)
    return live or a-2


def leaves(t):
    return 1 if t is None else leaves(t[1]) + leaves(t[2])


@cache
def tables(t):
    """All optimal local restriction tables up to outside signs and bit order."""
    states_here = states(t)
    raw = []
    if t is None:
        raw.append((0, (1,)))
    else:
        a, l, r = t
        for (u, left), (v, right) in product(tables(l), tables(r)):
            if u & v & (1 << (1-a)):
                raw.append((u | v, tuple(combine(a, i, j, leaves(l))
                                        for j in right for i in left)))
    result = set()
    for mask, table in raw:
        for guards in ((), (0,), (1,), (0, 1), (1, 0)):
            code, expanded = mask, table
            for b in guards:
                code |= 1 << b
                expanded += (-1-b,)*len(expanded)
            if 1 << states_here[code] == len(expanded):
                result.add((code, expanded))
    return result


@cache
def close(points):
    seen = set(points)
    while True:
        new = {x ^ y ^ z for x,y,z in permutations(seen, 3)
               if not (x ^ y) & (x ^ z)}
        if new <= seen:
            return len(seen)
        seen |= new


def check_tables(t):
    counter = Counter()
    c = leaves(t)
    for mask, table in tables(t):
        fibers = defaultdict(list)
        for word, residual in enumerate(table):
            fibers[residual].append(word)
        assert len(fibers) == (1 << c) - 1 + mask.bit_count()
        for wanted in range(4):
            best = min(n for w, n in states(t).items() if w & wanted == wanted)
            if mask & wanted != wanted or len(table) != 1 << best:
                continue
            counter["assemblies"] += 1
            keep = [rows for code, rows in fibers.items()
                    if code > 0 or wanted & (1 << (-1-code))]
            for sample in product(*keep):
                assert close(tuple(sorted(sample))) == len(table)
                counter["selections"] += 1
    return counter


def table_mixed():
    masks = []
    for a,b,c,d in product(range(2), repeat=4):
        word = sum((((a | x) & (b | y) & c) | (d & z)) << (x+2*y+4*z)
                   for x,y,z in product(range(2), repeat=3))
        masks.append(word)
    assert len(set(masks)) == 9
    print("mixed example in abcd order", " ".join(f"{n:02x}" for n in masks))


def shared_example():
    # Two opposite-coloured pairs below OR. Seven occurrences use five distinct bits.
    values = set()
    for a,b,c,d,e in product(range(2), repeat=5):
        values.add(tuple(((a | x) & (b | y) & c) |
                         ((d | u) & (e | v) & (1 - (d & e)))
                         for x,y,u,v in product(range(2), repeat=4)))
    assert len(values) == 17


if __name__ == "__main__":
    table_mixed()
    shared_example()
    checks = Counter()
    for n in range(1, 9):
        optimum = Counter()
        for t in trees(n):
            dp = states(t)
            assert dp[3] == price(t)
            optimum[dp[3]] += 1
            for s in (0, 1):
                assert min(c for m,c in dp.items() if m & (1 << (1-s))) == price(t, s)
            if n <= 3:
                checks.update(check_tables(t))
        assert set(optimum) == set(range(n+1, n+max(1,n//2)+1))
        print("leaves", n, "trees", len(trees(n)), "minimum distribution", dict(optimum))
    print("rectangle checks", dict(checks))
