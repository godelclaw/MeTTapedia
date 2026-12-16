"""Cross-check the constructive theorem against an exhaustive cost search,
full truth tables and a linear traversal of large generated examples.
"""
from functools import cache
from itertools import product
from math import inf
from random import Random

from check_bands import join, profiles
from read_once import leaves, restrictions
from restriction_builder import build, feasible


def read_prices(tree):
    if isinstance(tree, str):
        if tree.startswith('x'):
            return 1, (inf, inf, 0), (inf, inf, 0)
        low, high = (0, 1, 0), (1, 0, 0)
        return (0, high, low) if tree.startswith('~') else (0, low, high)
    a, left, right = tree
    i, x, y = read_prices(left)
    j, u, v = read_prices(right)
    return i+j, join(x, u, a, i, j), join(y, v, a, i, j)


def check(c, n, p, q, actual=False):
    tree = build(c, n, p, q)
    if tree is None:
        return False
    block = [f'x{i}' for i in range(c)]
    outside = [f'a{i}' for i in range(n)]
    assert sorted(leaves(tree)) == sorted(block + outside)
    size, u, v = read_prices(tree)
    assert (size, max(u) <= p, max(v) <= q) == (c, True, True)
    if actual:
        tables = restrictions(tree, block, outside)
        fibers = {}
        for word, t in enumerate(tables):
            fibers.setdefault(t, set()).add(word.bit_count())
        assert len(fibers) == (1 << c) + 1
        assert max(min(s) for s in fibers.values()) == max(u)
        assert max(n - max(s) for s in fibers.values()) == max(v)
        assert all(len(s) == max(s) - min(s) + 1 for s in fibers.values())
    return True


@cache
def frontier(c, n):
    return {(max(u), max(v)) for u, v in profiles(c, n)}


def main():
    tested = tables = 0
    for c, n in product(range(3, 5), range(8)):
        for p, q in product(range(n+2), repeat=2):
            ok = any(u <= p and v <= q for u, v in frontier(c, n))
            assert ok == feasible(c, n, p, q)
            assert ok == check(c, n, p, q, True)
            tested += 1
            tables += ok
    print(f"Exhaustive agreement on {tested} cases, {tables} generated formula truth tables.")
    count = 0
    for c in range(3, 8):
        for n in range(c+1, 13):
            for p in range(n+1):
                q = next((q for q in range(n+1) if feasible(c, n, p, q)), None)
                if q is not None:
                    assert check(c, n, p, q, True)
                    count += 1
    print(f"Verified the complete fibers for {count} additional boundary tests.")
    rng = Random(3781)
    bigger = 0
    for _ in range(1500):
        c = rng.randrange(3, 350)
        n = rng.randrange(c+1, 4*c+1)
        p = rng.randrange(max((c+1)//2, 2*c-n), n+1)
        q = max((c+1)//2, 2*c-n, 4*c-n-2*p, (4*c-n-p+1)//2, (5*c-n-2*p+1)//2)
        assert not feasible(c, n, p, q-1)
        assert check(c, n, p, q)
        bigger += 1
    print(f"Checked both prices by traversal on {bigger} seeded boundary trees.")


if __name__ == '__main__':
    main()
