"""Check cut messages for Boolean trees with arbitrary copies and outside uses."""
from collections import Counter
from itertools import product
from random import Random


def value(tree, x, y):
    if isinstance(tree, int):
        return (x >> tree if tree >= 0 else y >> ~tree) & 1
    gate, u, v = tree
    p, q = value(u, x, y), value(v, x, y)
    return (gate >> (2*p+q)) & 1


def uses(tree):
    if isinstance(tree, int):
        return Counter([tree]) if tree >= 0 else Counter()
    return uses(tree[1]) + uses(tree[2])


def subtrees(tree):
    yield tree
    if isinstance(tree, tuple):
        yield from subtrees(tree[1])
        yield from subtrees(tree[2])


def interfaces(tree):
    all_occurrences = uses(tree)
    for part in subtrees(tree):
        inside = uses(part)
        outside = all_occurrences-inside
        scope = sum(1 << i for i in inside)
        boundary = sum(1 << i for i in inside if i in outside)
        yield part, scope, boundary


def messages():
    rng = Random(2473)
    comparisons = trees = varying = 0

    def build(n):
        leaves = [rng.randrange(-2, n) for _ in range(10)]
        while len(leaves) > 1:
            a = leaves.pop(rng.randrange(len(leaves)))
            b = leaves.pop(rng.randrange(len(leaves)))
            leaves.append((rng.choice((1, 7, 8, 14)), a, b))
        return leaves[0]

    for n in range(2, 6):
        for _ in range(40):
            tree = build(n)
            trees += 1
            xs = range(1 << n)
            tests = range(4)
            outcomes = [[value(tree, x, y) for y in tests] for x in xs]
            duplicates = sum(c > 1 for c in uses(tree).values())
            maximum = 0
            for part, scope, boundary in interfaces(tree):
                maximum = max(maximum, boundary.bit_count())
                msg = [(x & boundary, tuple(value(part, x, y) for y in tests)) for x in xs]
                assert len(set(msg)) <= 2**(boundary.bit_count()+len(tests))
                for x, z in product(xs, repeat=2):
                    if msg[x] == msg[z]:
                        assert outcomes[(x & scope) | (z & ~scope)] == outcomes[z]
                        comparisons += 1
            assert maximum <= duplicates
            varying += maximum < duplicates
    assert varying
    return trees, comparisons, varying


def separators():
    # The left x0 AND x1 subtree is zero on both inputs. Its context also uses x0.
    tree = (14, (8, 0, 1), 0)
    x, z = 1, 0
    assert value(tree[1], x, 0) == value(tree[1], z, 0)
    assert value(tree, x, 0) != value(tree, z, 0)
    # Duplicating every variable inside its own local subtree costs one live bit.
    for n in range(1, 65):
        tree = (8, 0, 0)
        for i in range(1, n):
            tree = (14, tree, (8, i, i))
        assert sum(c > 1 for c in uses(tree).values()) == n
        assert max(b.bit_count() for _, _, b in interfaces(tree)) == 1
    return n


if __name__ == "__main__":
    print(messages(), "trees, exchanges, strict improvements")
    print(separators(), "families with boundary one")
