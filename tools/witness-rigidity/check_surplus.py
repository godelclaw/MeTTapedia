"""Independent truth-table, field rank and biased probability checks."""
from fractions import Fraction
from itertools import product
from math import prod
from random import Random
import sys
from timeit import repeat

from box_fibers import Index
from read_once import column, leaves, restrictions
from restriction_builder import balanced, build


def key(mask, block):
    all_bits = (1 << (1 << len(block)))-1
    if mask in (0, all_bits):
        return mask == all_bits
    return frozenset(x for i, x in enumerate(block)
                     if (mask ^ (mask << (1 << i))) & column(len(block), i))


def check(tree, block):
    index = Index(tree, block)
    outside = sorted(set(leaves(tree)) - set(block))
    tables = restrictions(tree, block, outside)
    labels = {key(t, block): t for t in set(tables)}
    assert len(labels) == len(set(tables)) == 2**len(block) + 1
    s = len(outside)-len(block)
    weights = {x: Fraction((3*i+1) % 8, 7) for i, x in enumerate(outside)}
    masses = dict.fromkeys(labels, 0)
    codes = [key(t, block) for t in tables]
    for v, target in enumerate(codes):
        masses[target] += prod(weights[x] if v >> i & 1 else 1-weights[x]
                               for i, x in enumerate(outside))
    masks = {x: column(len(outside), i) for i, x in enumerate(outside)}
    full = (1 << len(codes))-1

    def hits(box):
        mask = full
        for x, b in box.items():
            mask &= masks[x] if b else full ^ masks[x]
        return mask

    for target, table in labels.items():
        boxes = index.boxes(target)
        assert len(boxes.cover) <= 2**(s-1)
        assert len(boxes.signed) <= 2**s-1
        cover = 0
        for term in boxes.cover:
            cover |= hits(term)
        assert cover == sum(1 << v for v, t in enumerate(tables) if t == table)
        # Compare small integer coefficients packed with enough room
        # between positions for the absolute sum of all the terms.
        def pack(mask):
            value = 0
            while mask:
                low = mask & -mask
                value |= 1 << ((s+1) * (low.bit_length()-1))
                mask ^= low
            return value

        assert all(abs(c) == 1 for c, _ in boxes.signed)
        assert sum(c*pack(hits(term)) for c, term in boxes.signed) == pack(cover)
        assert boxes.evaluate(weights) == index.probability(target, weights) == masses[target]
    return len(labels)


def grow(c, n, seed):
    """Grow full trees by composition, with outside-only substitution."""
    if not c:
        if n == 1:
            return 'a'
        k = seed.randrange(1, n)
        return seed.randrange(2), grow(0, k, seed), grow(0, n-k, seed)
    if n > c+1 and seed.randrange(2):
        i = seed.randrange(c+1)
        j = seed.randrange(i+1, n-(c-i))
        return seed.randrange(2), grow(i, j, seed), grow(c-i, n-j, seed)
    j = seed.randrange(1, n-c+1)
    op = seed.randrange(2)
    return op, grow(c-1, n-j, seed), (1-op, grow(0, j, seed), 'x')


def random_tree(c, n, seed):
    count = {'x': 0, 'a': 0}

    def label(t):
        if isinstance(t, str):
            name = t + str(count[t])
            count[t] += 1
            return seed.choice(['', '~']) + name
        op, l, r = t
        return (op, label(l), label(r)) if seed.randrange(2) else (op, label(r), label(l))
    return label(grow(c, n, seed))


def rank(rows, p):
    pivots = {}
    for row in rows:
        v = list(row)
        for i in range(len(v)):
            if v[i] % p == 0:
                continue
            if i not in pivots:
                inv = pow(v[i], -1, p)
                pivots[i] = [(x*inv) % p for x in v]
                break
            v = [(x-v[i]*y) % p for x, y in zip(v, pivots[i])]
    return len(pivots)


def hard(s):
    return balanced(0, [(1, f't{i}', (0, f'u{i}', f'x{i}')) for i in range(s)])


def controls():
    for s in range(1, 8):
        x = [f'x{i}' for i in range(s)]
        t = [f't{i}' for i in range(s)]
        u = [f'u{i}' for i in range(s)]
        tree = hard(s)
        assert len(Index(tree, x).boxes(0).signed) == 2**s-1
        rows = restrictions(tree, x, t + u)
        size = 2**s
        data = [[int(v == 0) for v in rows[i:i+size]] for i in range(0, len(rows), size)]
        for p in (2, 3, 5):
            assert rank(data, p) == size-1
        if s <= 5:
            check(tree, x)
        # At surplus s = k+1 the all-live cell requires 2^k boxes.
        k = s-1
        tree = (1, 'z', balanced(1, [(0, (1, t[i], '~'+u[i]), x[i])
                                     for i in range(k)])) if k else 'z'
        rows = restrictions(tree, x[:k], t[:k] + u[:k] + ['z'])
        target = frozenset(x[:k]) if k else 0
        assert len(Index(tree, x[:k]).boxes(target).cover) == 2**k
        for i, j in product(range(2**k), repeat=2):
            assert (key(rows[i + (j << k)], x[:k]) == target) == (j & ~i == 0)
        if s <= 6:
            check(tree, x[:k])
        # Two crossing cylinders. Verify the partition by first differing bit.
        def chain(name):
            out = name
            for i in range(k):
                out = (1, out, (0, name+str(i), name+'x'+str(i)))
            return out
        tree = (0, chain('a'), chain('b'))
        block = [w+'x'+str(i) for w in 'ab' for i in range(k)]
        outside = [z for w in 'ab' for z in [w]+[w+str(i) for i in range(k)]]
        cells = Index(tree, block).boxes(0)
        assert (len(cells.cover), len(cells.signed)) == (2, 3 if k else 2)
        # All OR steps make the zero cell of each chain a single point.
        volumes = [2**s]+[2**i for i in range(s)]
        assert sum(volumes) == 2**(s+1)-1 and sum(volumes).bit_count() == s+1
        if k <= 4:
            rows = restrictions(tree, block, outside)
            actual = [0]*(s+1)
            for i, z in enumerate(rows):
                a, b = i % size, i // size
                assert (z == 0) == (a == 0 or b == 0)
                if z == 0:
                    actual[a.bit_length()] += 1
            assert actual == volumes
    print("Sharp ranks mod 2, 3, 5 and fooling sets through surplus 7. "
          "Disjoint partition volumes checked through 5 bits per cylinder.")


def exercise():
    seed = Random(16830)
    trees = count = 0
    for c in range(5):
        block = [f'x{i}' for i in range(c)]
        for n in range(c+1, 9):
            for _ in range(16):
                count += check(random_tree(c, n, seed), block)
                trees += 1
            if c >= 3:
                for p, q in product(range(n+1), repeat=2):
                    tree = build(c, n, p, q)
                    if tree is not None:
                        count += check(tree, block)
                        trees += 1
    # A single semi-full child with two absorbing inputs.
    tree = (0, 'a', (1, 'b', (1, 'c', (1, 'd', 'x'))))
    count += check(tree, ['x'])
    print(f"{trees+1} full trees, {count} fibers, exhaustive outside rows, rational biases.")


def benchmark():
    """Compare single query costs after compiling all representations."""
    for s in (4, 6, 8):
        tree = hard(s)
        block = [f'x{i}' for i in range(s)]
        outside = [z for z in leaves(tree) if z not in block]
        weights = {x: Fraction((3*i+1) % 6+1, 7) for i, x in enumerate(outside)}
        index = Index(tree, block)
        terms = index.boxes(0)
        rows = [v for v, t in enumerate(restrictions(tree, block, outside)) if t == 0]

        def direct():
            # Use a common denominator to give row enumeration cheap integer weights.
            ps = [(7-int(7*weights[x]), int(7*weights[x])) for x in outside]
            return Fraction(sum(prod(p[v >> i & 1] for i, p in enumerate(ps)) for v in rows),
                            7**len(outside))

        queries = (lambda: index.probability(0, weights), lambda: terms.evaluate(weights), direct)
        assert len({q() for q in queries}) == 1
        times = [min(repeat(q, number=n, repeat=3))*1000/n
                 for q, n in zip(queries, (200, 10, 1))]
        print(f"{s=} rows={len(rows)} terms={len(terms.signed)} "
              f"ms/query tree={times[0]:.3f} signed={times[1]:.3f} direct={times[2]:.3f}")


if __name__ == '__main__':
    exercise()
    controls()
    if "--bench" in sys.argv:
        benchmark()
