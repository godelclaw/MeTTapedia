"""Evaluate the public game rules directly for all 512 binary tests on three colors."""
from functools import cache
from itertools import product

ANY, ALL = 1, 2
nodes = [(0, i) for i in range(3)]


@cache
def node(mode, children):
    assert children
    nodes.append((mode, children))
    return len(nodes) - 1


def reduce_bits(mode, values):
    it = iter(values)
    value = next(it)
    for x in it:
        value = value | x if mode == ANY else value & x
    return value


# A bit is set for every terminal test the controller can enforce.
@cache
def wins(g):
    mode, kids = nodes[g]
    if not mode:
        return sum(1 << p for p in range(8) if p >> kids & 1)
    return reduce_bits(mode, map(wins, kids))


@cache
def joint(g, h):
    a, left = nodes[g]
    b, right = nodes[h]
    if not (a or b):
        return sum(1 << r for r in range(512) if r >> (3 * left + right) & 1)
    out = 0
    if a:
        out |= reduce_bits(a, (joint(i, h) for i in left))
    if b:
        out |= reduce_bits(b, (joint(g, j) for j in right))
    return out


def subsets(n):
    return [s for s in range(1 << n)]


def minimal(family):
    return [x for x in family if not any(y != x and y & x == y for y in family)]


def members(s, n=3):
    return tuple(i for i in range(n) if s >> i & 1)


def dual(p):
    return {i for i in subsets(3) if i ^ 7 not in p}


def normal(p, early):
    outer, inner = (ANY, ALL) if early else (ALL, ANY)
    return node(outer, tuple(node(inner, members(s))
                             for s in minimal(p if early else dual(p))))


def envelopes():
    ps = [{i for i in subsets(3) if f >> i & 1} for f in range(0x80, 0x100, 2)]
    ps = [p for p in ps if all(i | j in p for i in p for j in subsets(3))]
    assert len(ps) == 18
    eq = 1 | (1 << 4) | (1 << 8)
    gaps = 0
    for p in ps:
        a, b = normal(p, True), normal(p, False)
        assert wins(a) == wins(b) == sum(1 << i for i in p)
        pure = len(minimal(p)) == 1 or len(minimal(dual(p))) == 1
        assert bool(joint(a, normal(dual(p), True)) >> eq & 1) == pure
        for q in ps:
            lower = joint(a, normal(q, True))
            upper = joint(b, normal(q, False))
            assert not lower & ~upper
            gaps += (upper ^ lower).bit_count()
            for r in range(512):
                rows = [r >> (3 * i) & 7 for i in range(3)]
                cols = [sum((rows[i] >> j & 1) << i for i in range(3)) for j in range(3)]
                left = sum(1 << i for i in range(3) if rows[i] in q)
                right = sum(1 << j for j in range(3) if cols[j] in p)
                crosses = all(any(rows[i] & v for i in members(u))
                              for u, v in product(minimal(dual(p)), minimal(dual(q))))
                assert (left in p or right in q) == bool(lower >> r & 1)
                assert crosses == bool(upper >> r & 1)
    print("profile pairs and tests", len(ps)**2 * 512, "ambiguous", gaps)


@cache
def reverse(g):
    mode, kids = nodes[g]
    return g if not mode else node(3 - mode, tuple(map(reverse, kids)))


@cache
def level(i, a):
    if i == 0:
        return a
    x = node(ALL, tuple(level(i - 1, b) for b in range(3) if a != b))
    return node(ANY, (a, x))


def table(n, marks):
    parts = [node(ALL, (level(i + 1, 0), level(n + 1 - i, 1))) for i in range(n + 1)]
    rows = [reverse(x) for x in parts[1:]]
    cols = [node(ANY, (parts[0],) + tuple(parts[i + 1] for i in members(s, n)))
            for s in marks]
    profile = sum(1 << s for s in subsets(3) if s.bit_count() >= 2)
    assert all(wins(g) == profile for g in rows + cols)
    eq = 1 | (1 << 4) | (1 << 8)
    for s, h in zip(marks, cols):
        got = sum(1 << i for i, g in enumerate(rows) if joint(g, h) >> eq & 1)
        assert s == got
    return rows, cols


def basis(roots):
    seen, todo = set(), list(roots)
    while todo:
        g = todo.pop()
        if g not in seen:
            seen.add(g)
            mode, kids = nodes[g]
            if mode:
                todo.extend(kids)
    return sorted(g for g in seen if nodes[g][0] != ALL)


def concepts(n):
    rows, cols = table(n, [s ^ ((1 << n) - 1) for s in (1 << i for i in range(n))])
    left, right = basis(rows), basis(cols)
    eq = 1 | (1 << 4) | (1 << 8)
    attributes = [sum(1 << i for i, g in enumerate(left) if joint(g, h) >> eq & 1)
                  for h in right]
    top = (1 << len(left)) - 1
    extents = {top}
    for a in attributes:
        extents.update([x & a for x in extents])
    assert 2**n <= len(extents) <= 2**min(len(left), len(right))
    print("off diagonal", n, "basis", len(left), len(right), "concepts", len(extents))


if __name__ == "__main__":
    envelopes()
    table(8, subsets(8))
    for n in range(2, 11):
        concepts(n)
