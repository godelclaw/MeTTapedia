"""Exhaustive profile search for restrictions in a band of Hamming weights.

Both orientations have a triple of minimum costs, in the order
constant zero, constant one, and worst live code. Empty live families
use a third entry of zero. Unreachable codes cost infinity.
"""
from collections import Counter
from functools import cache
from math import comb, inf

from read_once import leaves, restrictions, show


def join(x, y, a, i, j):
    e = 1 - a
    z = [None, None, 0]
    z[a] = min(x[a], y[a])
    z[e] = x[e] + y[e]
    if i and j:
        z[2] = max(x[2] + y[2], x[2] + y[e], x[e] + y[2])
    elif i:
        z[2] = x[2] + y[e]
    elif j:
        z[2] = x[e] + y[2]
    return tuple(z)


@cache
def profiles(c, n):
    """Count all ordered binary tree shapes, gate labels and signed outside leaves.

    Leaves of each kind are distinguishable by position. Block polarity
    precomposes every output by the same permutation, so fix it positive.
    """
    if (c, n) == (0, 1):
        return Counter({((0, 1, 0), (1, 0, 0)): 1, ((1, 0, 0), (0, 1, 0)): 1})
    if (c, n) == (1, 0):
        return Counter({((inf, inf, 0),) * 2: 1})
    out = Counter()
    for i in range(c + 1):
        for j in range(n + 1):
            if i + j == 0 or i + j == c + n:
                continue
            for (p, q), k in profiles(i, j).items():
                for (u, v), m in profiles(c - i, n - j).items():
                    for a in range(2):
                        key = join(p, u, a, i, c - i), join(q, v, a, i, c - i)
                        out[key] += k * m
    size = c + n
    catalan = comb(2 * size - 2, size - 1) // size
    assert sum(out.values()) == catalan * comb(size, c) * 2 ** (size - 1 + n)
    return out


EXAMPLES = {
    2: (0, (1, 'a', (0, 'b', 'x')), (1, '~c', (0, '~d', 'y'))),
    3: (1, (0, 'a', 'x'), (0, (1, 'b', 'y'), (1, (0, 'c', '~d'), (0, '~e', 'z')))),
    4: (0, (1, 'a', (1, (0, '~b', 'x'), (0, '~c', 'y'))),
        (1, (0, 'd', '~e'), (1, (0, '~f', 'z'), (0, '~g', 'w')))),
}


def check_examples():
    for c, tree in EXAMPLES.items():
        block = 'xyzw'[:c]
        outside = 'abcdefg'[:(5 * c + 2) // 3]
        assert sorted(leaves(tree)) == sorted(block + outside)
        outputs = restrictions(tree, block, outside)
        rows = {}
        for v, table in enumerate(outputs):
            if v.bit_count() == 2:
                rows.setdefault(table, []).append(''.join(x for i, x in enumerate(outside) if v >> i & 1))
        assert len(rows) == 2 ** c + 1 and set(outputs) == rows.keys()
        print(f"c={c}, n={len(outside)}, weight 2, {show(tree)}")
        print(' '.join(f"{r:0{(2**c+3)//4}x}:{','.join(rows[r])}" for r in sorted(rows)))


def check_bounds():
    checks = 0
    for c in range(5):
        for n in range(8):
            if c + n == 0:
                continue
            data = profiles(c, n)
            costs = Counter()
            for (p, q), count in data.items():
                costs[max(p), max(q)] += count
            for width in range(n + 1):
                possible = any(u + v <= n + width for u, v in costs)
                assert possible == (c + 1 <= n and c + 2 <= n + width and 5*c <= 3*n + 2*width)
                checks += 1
            if c in EXAMPLES and n <= (5*c + 2) // 3:
                full = sum(count for (u, v), count in costs.items() if u + v <= n)
                print(f"{c=} {n=} full={full}/{sum(data.values())} profiles={len(data)}")
    print(f"Verified feasibility for {checks} parameter triples.")


if __name__ == '__main__':
    check_bounds()
    check_examples()
