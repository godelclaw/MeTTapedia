"""Two ways to coordinate switches on the exterior of three pentagons.

Run with Python 3 and assertions enabled. All examples include the
three deleted vertices when the embedding and degrees are checked.
"""

from collections import Counter
from itertools import combinations, permutations

from triangle_contacts import (build, check_separators, check_sphere, component,
                               contacts, fills, moves, proper, reroute, switch)


START = (("23", "21323"), ("11111", "03201"))
TIPS = (0, 2, 4)


def exterior(layers, pole, degrees):
    faces, c = build(layers, pole)
    closed = check_sphere(faces, degrees)
    check_separators(closed)
    g = {v: closed[v].intersection(range(len(c))) for v in range(len(c))}
    assert proper(g, c) and not fills(c)
    contacts(g, c)
    return closed, g, c


def completes(closed, c, patch):
    assert patch in fills(c)
    assert proper(closed, c + patch)


def split(g, c):
    return all(j not in component(g, c, i, a)
               for a in (2, 3) for i, j in combinations(TIPS, 2))


def touching(g, c):
    for i, j in permutations(TIPS, 2):
        for a, b in ((2, 3), (3, 2)):
            x = component(g, c, i, a)
            y = component(g, c, j, b)
            if not any(c[u] == a and c[v] == b for u in x for v in g[u] & y):
                return False
    return True


def frozen(c, g):
    # All switches leaving the exact set of sites coloured 1 unchanged.
    fixed = {v for v in g if c[v] == 1}
    seen = {c}
    todo = [c]
    while todo:
        for d in moves(g, todo.pop()):
            if d not in seen and {v for v in g if d[v] == 1} == fixed:
                assert not fills(d)
                seen.add(d)
                todo.append(d)
    states = Counter(d[0:6:2] for d in seen)
    assert len(seen) == 42 and len(states) == 21
    assert all(n == 2 and len(set(t)) < 3 for t, n in states.items())


def frames(g, c):
    # After deleting colour 1 there are three edge-connected groups
    # of triangles. Their initial palettes determine the colour roles
    # of every vertex, up to one permutation per group.
    live = {v for v in g if c[v] != 1}
    triangles = {frozenset((i, j, k)) for i in live for j in g[i] & live
                 for k in g[i] & g[j] & live}
    groups = []
    for t, x, y in ((0, 6, 8), (2, 11, 13), (4, 16, 18)):
        assert g[t] & live == {x, y} and (c[x], c[y]) == (2, 3)
        block = set(next(r for r in triangles if x in r))
        while True:
            new = block.union(*(r for r in triangles if len(r & block) >= 2))
            if new == block:
                break
            block = new
        assert y in block and t not in block
        groups.append(block | {t})
    assert sum(map(len, groups)) == len(live)
    assert set.union(*groups) == live
    for a, b in combinations(groups, 2):
        assert {(c[u], c[v]) for u in a for v in g[u] & b} == {(2, 3), (3, 2)}


def barrier():
    closed, g, c = exterior(START + (("01101", "203"),), "1",
                            {5: 21, 6: 21, 7: 6, 9: 1})
    frames(g, c)
    frozen(c, g)
    d, changed = switch(g, c, 21, 1)
    assert changed == {21, 34, 35} and d[:6] == c[:6]
    u, v = component(g, d, 0, 2), component(g, d, 2, 3)
    assert u == {0, 6} and v == {2, 10, 13, 26, 27, 29, 40, 41}
    assert not any(d[x] == 2 and d[y] == 3 for x in u for y in g[x] & v)
    # A shorter way out changes the frozen class and links two tips.
    d, changed = switch(g, c, 37, 1)
    assert changed == {37, 40, 43, 45} and 2 in component(g, d, 0, 2)
    e, _ = switch(g, d, 1, 2)
    completes(closed, e, (1, 2, 3))
    print("49 vertices, exactly 42 frozen fields, two switches suffice with all colours")


def walls():
    closed, g, c = exterior(START + (("01111", "2013"), ("1011", "032")), "1",
                            {5: 24, 6: 27, 7: 9, 9: 1})
    frozen(c, g)
    d, changed = switch(g, c, 21, 1)
    assert changed == {21, 34, 35, 45, 46} and d[:6] == c[:6]
    assert split(g, d) and not touching(g, d)
    assert component(g, d, 0, 2) == {0, 6}
    assert component(g, d, 4, 3) == {4, 18} and 18 not in g[6]
    e, _ = switch(g, d, 0, 2)
    f, _ = switch(g, e, 2, 3)
    completes(closed, f, (0, 2, 3))
    print("61 vertices, separated tips, a directed contact disappears")


def together():
    layers = START + (("11111", "32032"), ("11111", "10320"),
                      ("10110", "321"), ("111", "213"))
    closed, g, c = exterior(layers, "0", {5: 27, 6: 48, 7: 12, 9: 1})
    assert split(g, c)
    for d in moves(g, c):
        if d[:6] == c[:6]:
            assert split(g, d)
    d, x = switch(g, c, 51, 0)
    e, y = switch(g, d, 68, 0)
    assert x == {51, 52, 65} and y == {68} and e[:6] == c[:6]
    assert y == component(g, c, 68, 0)
    path = (0, 6, 21, 37, 38, 54, 68, 67, 51, 50, 34, 33, 48, 47, 31, 16, 4)
    assert all(v in g[u] and e[u] ^ e[v] == 2 for u, v in zip(path, path[1:]))
    assert touching(g, e)
    f, _ = switch(g, e, 1, 3)
    completes(closed, f, (1, 2, 3))
    print("88 vertices, two off-rim components needed to join tips, all contacts retained")


def limit():
    # The previously checked three-move example has exactly one
    # off-rim component over all six pairs. It just swaps 2 and 3.
    g, c = reroute()
    fixed = [d for d in moves(g, c) if d[:6] == c[:6]]
    assert fixed == [tuple(u ^ 1 if u >= 2 else u for u in c)]
    assert all(split(g, d) and touching(g, d) for d in (c, fixed[0]))
    print("64 vertices, neither criterion can start here")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions for the replay")
    barrier()
    walls()
    together()
    limit()
