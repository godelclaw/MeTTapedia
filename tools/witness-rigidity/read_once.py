"""Binary De Morgan trees and restriction tables.

A leaf is a name or '~' followed by a name. Gates are triples (0, l, r)
for AND and (1, l, r) for OR. A restriction table is a bit mask with
row j at bit j. The first listed variable is the low bit of j.
"""
from functools import cache
from itertools import chain


def show(tree):
    if isinstance(tree, str):
        return tree
    op, x, y = tree
    return f"({show(x)} {'&|'[op]} {show(y)})"


def leaves(tree):
    if isinstance(tree, str):
        return [tree.removeprefix('~')]
    return leaves(tree[1]) + leaves(tree[2])


@cache
def column(n, i):
    return sum(1 << x for x in range(1 << n) if (x >> i) & 1)


def evaluate(tree, inputs, full):
    if isinstance(tree, str):
        return full ^ inputs[tree[1:]] if tree.startswith('~') else inputs[tree]
    op, x, y = tree
    a, b = evaluate(x, inputs, full), evaluate(y, inputs, full)
    return a & b if op == 0 else a | b


def restrictions(tree, block, outside):
    """Return one truth table on the block for every outside assignment."""
    assert set(leaves(tree)) == set(chain(block, outside))
    assert len(set(chain(block, outside))) == len(block) + len(outside)
    full = (1 << (1 << len(block))) - 1
    inputs = {x: column(len(block), i) for i, x in enumerate(block)}
    out = []
    for v in range(1 << len(outside)):
        for i, x in enumerate(outside):
            inputs[x] = full if (v >> i) & 1 else 0
        out.append(evaluate(tree, inputs, full))
    return out
