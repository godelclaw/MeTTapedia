"""Reconstruct colourings using triangle equations and a common residue motion."""

from itertools import combinations, product

import networkx as nx

from augment import check
from phase_halo import chain, small_rings
from phase_island import triangles
from phase_jump_cover import recognize
from phase_odd_moves import SITES, dual


def add(x, y, a=1):
    return tuple((i+a*j) % 3 for i, j in zip(x, y))


def value(x, y):
    return sum(i*j for i, j in zip(x, y)) % 3


def norm(x):
    return min(x, tuple(-i % 3 for i in x))


class Rows:
    """Forward elimination over F3. Free columns parametrize every motion."""

    def __init__(self, n):
        self.n = n
        self.pivots = {}

    def reduce(self, x):
        for i, r in sorted(self.pivots.items()):
            if x[i]:
                x = add(x, r, -x[i])
        return norm(x)

    def push(self, x):
        row = self.reduce(x)
        if any(row):
            self.pivots[row.index(1)] = row

    def lift(self, x):
        y = list(x)
        for i, r in sorted(self.pivots.items(), reverse=True):
            y[i] = 0
            y[i] = -value(r, y) % 3
        check(all(value(r, y) == 0 for r in self.pivots.values()))
        return tuple(y)

    def direction(self, f):
        r = self.reduce(f)
        if any(r):
            return self.lift(tuple(int(i == r.index(1)) for i in range(self.n)))
        return None


def tighten(g):
    vs = sorted(g)
    rows = Rows(len(vs))
    for tri in sorted(triangles(g)):
        rows.push(tuple(int(i in tri) for i in vs))
    edges = [tuple((int(i == u)-int(i == v)) % 3 for i in vs) for u, v in g.edges()]
    initial = len({rows.reduce(f) for f in edges})
    while True:
        forms = {rows.reduce(f) for f in edges}
        if (0,)*rows.n in forms:
            return rows, initial, None
        before = len(rows.pivots)
        for x, y in combinations(sorted(forms), 2):
            for a in (1, -1):
                # If x, ay and -(x+ay) must be units, all three agree.
                if norm(add(x, y, a)) in forms:
                    rows.push(add(x, y, -a))
        if len(rows.pivots) == before:
            return rows, initial, sorted(forms)


def sweep(forms):
    # In the free coordinates, annihilate every other demand.
    for width in (1, 2):
        for drop in combinations(forms, width):
            keep = [r for r in forms if r not in drop]
            rows = Rows(len(forms[0]))
            for r in keep:
                rows.push(r)
            p = rows.direction(drop[0])
            if p is not None and all(value(r, p) for r in drop):
                check(not any(value(r, p) for r in keep))
                return keep, p
    raise ValueError("no one- or two-group move")


def solve(rows, forms, limit=6):
    check(limit in (6, 8))
    todo = forms
    moves = []
    while len(todo) > limit:
        keep, p = sweep(todo)
        moves.append((todo, keep, p))
        todo = keep
    # The counting proof supplies existence. Recover a witness by
    # setting the independent row values, up to global reversal.
    base = Rows(rows.n)
    independent = []
    for r in todo:
        if any(base.reduce(r)):
            independent.append(r)
            base.push(r)
    for signs in product((1, 2), repeat=max(0, len(independent)-1)):
        equations = Rows(rows.n+1)
        for r, a in zip(independent, (1, *signs)):
            equations.push((*r, -a % 3))
        check(rows.n not in equations.pivots)
        z = equations.lift([0]*rows.n + [1])[:-1]
        if all(value(r, z) for r in todo):
            break
    else:
        raise ValueError("terminal demands are inconsistent")
    for active, keep, p in reversed(moves):
        old = z
        choices = (add(old, p, k) for k in range(3))
        z = next(x for x in choices if all(value(r, x) for r in active))
        check(all(value(r, z) == value(r, old) for r in keep))
    return rows.lift(z), len(todo), len(moves)


def groups(g):
    # Each free edge is linked to the other two edges of every
    # incident blank triangle. A free edge can also stand alone.
    h = nx.Graph()
    h.add_nodes_from(tuple(sorted(e)) for e in g.edges())
    for tri in triangles(g):
        h.add_edges_from(combinations(combinations(sorted(tri), 2), 2))
    return nx.number_connected_components(h)


def replay(t, marks, expected=None, blocked=False):
    check(marks <= set(t) and t.subgraph(marks).size() == 0)
    g = t.subgraph(set(t)-marks)
    size = groups(g)
    rows, initial, forms = tighten(g)
    if blocked:
        check(forms is None)
        print(len(t), "forced zero on the fixed marking")
        return
    check(forms is not None)
    if expected is not None:
        check(size == expected)
    w, last, moves = solve(rows, forms)
    paint = dict(zip(sorted(g), w))
    check(all(sum(paint[i] for i in f) % 3 == 0 for f in triangles(g)))
    paint.update(dict.fromkeys(marks, 3))
    check(set(t) == set(paint) and all(paint[i] != paint[j] for i, j in t.edges()))
    check({i for i in t if paint[i] == 3} == marks)
    print(len(t), "marks", len(marks), "groups", size, "linear", initial,
          "stable", len(forms), "last", last, "moves", moves, "edges", t.size())


def main():
    maps = [recognize(dual(rows))[0] for rows, *_ in SITES]
    check(len(maps) == 4)
    for t, marks, n in zip(maps, [{0, 5, 9, 17, 25, 26}, {2, 4, 16, 19, 24},
                                  {0, 8, 11, 21, 26}, {5, 7, 10, 23, 28}], [6, 4, 5, 3]):
        replay(t, marks, n)
    replay(maps[0], {0, 5, 8, 14, 20, 23})
    replay(maps[2], {0, 8, 11, 13, 24, 25})
    t, maximum, _ = chain(7, 1)
    small_rings(t)
    replay(t, maximum, blocked=True)
    replay(t, {1, 3, 6, 14, 16, 19, 24, 35, 37, 40, 46, 59, 63, 64, 67, 68, 69, 80})


if __name__ == "__main__":
    main()
