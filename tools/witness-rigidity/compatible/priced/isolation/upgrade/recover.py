"""Exhaust all row sets on two, three and four columns."""
from itertools import combinations
from math import isqrt


def recover(rows, supports, u):
    t = 1 + isqrt(len(rows) - 1)
    extended = rows | {0}
    for power in (1, t):
        digits = [((len(s)-1)//power) % t for s in supports]
        for j in range(t):
            bucket = [i for i, d in enumerate(digits) if j == d]
            for k in range(0, len(bucket), u):
                extended.add(sum(1 << i for i in bucket[k:k+u]))
    assert len(extended - rows) <= 4*t
    assert max(r.bit_count() for r in extended) <= u
    return extended


def full(rows, n):
    return all(len({((r >> i) & 1, (r >> j) & 1) for r in rows}) == 4
               for i, j in combinations(range(n), 2))


def census(n, u):
    weak = strong = 1 << n
    total = strict = 0
    universe = [r for r in range(1 << n) if r.bit_count() <= u]
    for mask in range(1 << len(universe)):
        rows = {r for k, r in enumerate(universe) if mask >> k & 1}
        col = [{r for r in rows if r >> i & 1} for i in range(n)]
        ok = all(x != y and x & y for x, y in combinations(col, 2))
        if full(rows, n):
            assert ok
            strong = min(strong, len(rows))
        if ok:
            weak = min(weak, len(rows))
            total += 1
            added = recover(rows, col, u) - rows
            assert full(rows | added, n)
            strict += bool(any(x < y for x in col for y in col))
            tails = {i for i, x in enumerate(col) if any(x < y for y in col)}
            assert len(tails) <= u*len(added)
    assert n*n <= u*u*weak <= u*u*strong
    assert strong*n <= weak*(n+8*u)
    return total, strict, weak, strong


if __name__ == "__main__":
    for length in range(2, 5):
        for cap in range(2, length+1):
            print(length, cap, *census(length, cap))
