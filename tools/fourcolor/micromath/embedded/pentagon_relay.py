"""An exchange across an arbitrarily distant chain of eight pentagons.

The sphere has 61 + 18*k vertices. Repeat the indicated two rows k
extra times. The final row and the three remaining labels shift by 18*k,
as does the preceding row at its last appearance. At the near end
the edge joining the last two vertices is the only conflict.
"""

from argparse import ArgumentParser

from double_return import component, proper, switch
from port_surface import sphere
from readback import require
from weave_tube import FIRST, OTHER, WALK, tube


def bundle(k):
    """Fold back across the ordinary band between rows 3 and 4."""
    require(k >= 0, "negative repeat count")
    fold = list(range(40))
    fold += (list(range(40, 49)) + list(range(31, 40))) * k + list(range(40, 61))
    n = len(fold)
    edges = set()
    base = tube()

    def last(i):
        return i+18*k if i >= 40 else i

    for u, v in base:
        if 31 <= u < 40 <= v < 49:
            for j in range(2*k+1):
                i = 9*j
                edges.add((u+i, v+i) if j % 2 == 0 else (v-9+i, u+9+i))
        else:
            edges.add((last(u), last(v)))
            if 31 <= u < v < 40:
                for j in range(1, 2*k+1):
                    edges.add((u+9*j, v+9*j))
    require(all(tuple(sorted((fold[i], fold[j]))) in base for i, j in edges), "fold")
    adj = sphere(n, edges)
    return edges, adj, fold


def exchange(edges, fold):
    """Each inverse image is a union of current components."""
    base = [(i, j) for i, j in tube() if j < 59]
    outside = [(i, j) for i, j in edges if j < len(fold)-2]
    p = dict(enumerate(map(int, FIRST)))
    q = {i: p[x] for i, x in enumerate(fold[:-2])}
    counts = []
    for d, z in WALK:
        selected = component(base, p, d, z)
        p = switch(p, d, selected)
        waiting = {i for i in q if fold[i] in selected}
        count = 0
        while waiting:
            take = component(outside, q, d, min(waiting))
            require(take <= waiting, "partial component")
            q = switch(q, d, take)
            proper(outside, q)
            waiting -= take
            count += 1
        counts.append(count)
        require(all(q[i] == p[fold[i]] for i in q), "switch transport")
    require(all((2, 3, 1, 0)[q[i]] == int(OTHER[fold[i]]) for i in q), "second start")
    return counts


def quick(edges, fold):
    """Allow the high bits to move. The final switch has just four sites."""
    x, y = len(fold)-2, len(fold)-1
    opened = edges - {(x, y)}
    old = dict(enumerate(map(int, FIRST+"33")))
    selected = component(tube() - {(59, 60)}, old, 3, 0)
    p = {i: old[v] for i, v in enumerate(fold)}
    proper(opened, p)
    waiting = {i for i in p if fold[i] in selected}
    while waiting:
        take = component(opened, p, 3, min(waiting))
        require(take <= waiting, "folded initial switch")
        p = switch(p, 3, take)
        proper(opened, p)
        waiting -= take
    require(p[x] == p[y] == 0, "conflict moved to colour zero")
    finish = component(opened, p, 2, y)
    require(finish == {5, 6, 7, y}, "second switch")
    proper(edges, switch(p, 2, finish))


def one(k):
    edges, g, fold = bundle(k)
    n = len(g)
    d = 18*k
    x, y = n-2, n-1
    counts = exchange(edges, fold)
    quick(edges, fold)

    def start(field, other):
        p = [int((field+"33")[i]) for i in fold]
        require([(a, b) for a, b in edges if p[a] == p[b]] == [(x, y)], "one conflict")
        l = [int(c in (other, 3)) for c in p]
        kept = {i: l[i] for i in range(n) if len(g[i]) != 5}
        return l, kept

    def force(t, v, a, b):
        require(v not in t and {a, b} <= g[v] and a in g[b] and t[a] == t[b], "triangle")
        t[v] = 1-t[a]

    def odd(t, order):
        require(len(order) % 2 and len(set(order)) == len(order), "odd cycle")
        require(all(t[i] == 1 and order[j-1] in g[i] for j, i in enumerate(order)), "locked")

    # The first start fails for either available companion. Even the
    # excluded split using the flank colour fails by a triangle.
    _, t = start(FIRST, 0)
    force(t, x, 1, 2)
    force(t, y, 4, 5)
    odd(t, [3, x, y])
    _, t = start(FIRST, 1)
    force(t, 0, 1, 6)
    force(t, x, 2, 3)
    force(t, y, 0, 5)
    odd(t, [x, 1, 6, 15, 14, 4, y])
    _, t = start(FIRST, 2)
    force(t, 0, 5, 6)
    force(t, 11, 20, 21)
    force(t, 12, 3, 4)
    force(t, x, 0, 1)
    force(t, y, 3, 4)
    odd(t, [x, 2, 10, 11, 12, 13, 14, 5, y])

    l, t = start(OTHER, 1)
    for v, a, b in [(7, 8, 17), (9, 2, 8), (12, 3, 4), (11, 12, 21),
                    (50+d, 40+d, 41+d), (x, 2, 3), (0, 1, x), (y, 3, 4)]:
        force(t, v, a, b)

    # If 49 is one, 51 and 52 cannot be one by the two odd cycles.
    # But they cannot both be zero on the triangle with 42.
    first, last, pole = 49+d, 51+d, 58+d
    u = t | {first: 1}
    odd(u | {last: 1}, [40+d, 41+d, last, pole, first])
    odd(u | {52+d: 1}, [1, x, y, 5, 14, 23, *range(32, 42+d, 9), 40+d,
                         first, pole, 52+d, *range(43+d, 33, -9), 25, 16, 7])
    trial = u | {last: 0}
    force(trial, 52+d, last, 42+d)
    require(trial[52+d] == 1, "triangle forces a forbidden one")
    t[first] = 0
    force(t, 57+d, 48+d, first)
    for j in range(56, 50, -1):
        a = 58 if t[j+1+d] else j-9
        force(t, j+d, j+1+d, a+d)

    chain = [first, *range(57+d, 50+d, -1)]
    require(set(t) == set(range(n)) and {i for i in t if t[i] != l[i]} == set(chain),
            "forced set")
    require(all(g[v] & set(chain) == set(chain[max(i-1, 0):i]+chain[i+1:i+2])
                for i, v in enumerate(chain)), "induced path")
    distance = {x: 0, y: 0}
    todo = [x, y]
    for v in todo:
        for i in g[v]:
            if i not in distance:
                distance[i] = distance[v]+1
                todo.append(i)
    reach = min(distance[i] for i in chain)
    require(reach == 6+2*k, "distant chain")

    def part(i):
        reached = {i}
        queue = [i]
        for j in queue:
            for a in g[j]:
                if l[a] and a != first and a not in reached and {j, a} != {x, y}:
                    reached.add(a)
                    queue.append(a)
        return reached

    left, right = part(x), part(y)
    posts = {i for i in g[last] if l[i] and i not in chain}
    require(posts == {41+d, pole} and pole in left and 41+d in right and not left & right,
            "anchored comparisons")
    require(OTHER[41] != OTHER[58] and l[41+d] == l[pole], "opposite old shades")
    out = "2102" + "030323101" + "212101023" + "030323231"
    out += ("212101010" + "130323232") * (k+1) + "021210101" + "331"
    require(len(out) == n and all((int(out[i]) & 1) == t[i] for i in t), "final palette")
    proper(edges, dict(enumerate(map(int, out))))
    print(n, "vertices, distance", reach, "eight changes, component counts", *counts)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("repeats", nargs="*", type=int, default=[0, 1, 2])
    for number in parser.parse_args().repeats:
        one(number)
