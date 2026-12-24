"""An exit from a closed four-port class by a directed face permutation.

Use the same mark throughout. The final change is a three-cycle on
face colours and is outside the earlier two-colour exchange relation.
"""

from itertools import permutations

from four_port import (FIRST, SECOND, RETURN, TRAPPED, Opening, chart, check,
                       compare_lean, count_named, dual, inputs, nx, packed,
                       rotation_fields)


def read_faces(g):
    labels = rotation_fields(g, (FIRST, SECOND))[5:8]
    d = nx.Graph()
    for i in g:
        for j in g[i]:
            a = (labels[sorted(g[i]).index(j)] >> (5*i)) & 31
            b = (labels[sorted(g[j]).index(i)] >> (5*j)) & 31
            check(a != b)
            d.add_edge(a, b, primal=tuple(sorted((i, j))))
    check(len(d) == 28 and d.size() == g.size())
    return d


def integrate(d, op, t):
    x, y = sorted(next((i, j) for i, j, e in d.edges(data=True) if e["primal"] == op.mark))
    fields = dict(zip(op.edges, t, strict=True))
    fields[op.mark] = 0
    p, todo = {x: 0}, [x]
    for i in todo:
        for j in d[i]:
            value = p[i] ^ fields[d[i][j]["primal"]]
            if j not in p:
                todo.append(j)
                p[j] = value
            check(p[j] == value)
    check(len(p) == len(d) and p[y] == 0)
    return x, y, p


def closure(d, p, x, perm):
    todo = [x]
    for i in todo:
        for j in d[i]:
            if p[j] == perm[p[i]] and j not in todo:
                todo.append(j)
    return set(todo)


def replay():
    g = dual(RETURN)
    mark = (1, 3)
    chart(g, mark, [5, 5])
    op = Opening(g, mark)
    t = op.start(*inputs(g, TRAPPED))
    steps, states, arcs = count_named(op, t)
    check(steps is None and len(states) == 36 and arcs == 168)
    d = read_faces(g)
    x, y, p = integrate(d, op, t)
    check(all(y in closure(d, p, x, a) for a in permutations(range(4)) if a[0]))
    check(all(x in closure(d, p, y, a) for a in permutations(range(4)) if a[0]))
    rows, tags, heights = [op.slots(t)], [], []
    for fixed in (3, 1):
        name, depth = op.labels(t, fixed)
        tags.append(name)
        heights.append(depth)
        part, = (c for c in op.physical(t, fixed)
                 if 0 in {i for k in c for i in op.edges[k]})
        t = op.replay(t, fixed, part)
        check(t in states and not op.verify(t))
        rows.append(op.slots(t))
    x, y, p = integrate(d, op, t)
    turn = (2, 1, 3, 0)
    chosen = closure(d, p, x, turn)
    check(y not in chosen and len(chosen) == 4)
    q = {i: turn[p[i]] if i in chosen else p[i] for i in d}
    result = {e["primal"]: q[i] ^ q[j] for i, j, e in d.edges(data=True)}
    check(all({result[tuple(sorted((i, j)))] for j in g[i]} == {1, 2, 3} for i in g))
    for k in chosen:
        partial = {i: q[i] if i != k else p[i] for i in d}
        check(any(partial[i] == partial[j] for i, j in d.edges))
    print("gap", x, y, "changed", sorted(chosen), "before", [p[i] for i in sorted(chosen)])
    return rows + tags + heights + [packed(p[i] for i in range(len(d))),
                                    sum(1 << j for j in chosen)]


if __name__ == "__main__":
    compare_lean("LocalPortPushReturn", replay())
