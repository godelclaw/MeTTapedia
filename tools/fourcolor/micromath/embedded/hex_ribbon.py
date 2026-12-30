"""Rolling a window of three hexagons along a zigzag of triangles.

Each chart is a free completion of an ordered path in which vertices
one or two places apart are adjacent. A digit gives the prescribed
degree of a centre. Rows list the centres meeting successive sites
on the boundary. All joint states are generated here. No input tables
or graph samples are used. This is a finite program check.
"""

import json
from functools import cache
from itertools import product
from pathlib import Path

import numpy as np


if not __debug__:
    raise RuntimeError("Enable assertions for the finite check.")


# Consecutive rows in each chart share the centre of their incident triangle.
CHARTS = {
    "66": ("01", "0", "0", "0", "01", "1", "1", "1"),
    "566": ("2", "2", "02", "0", "01", "1", "1", "12"),
    "665": ("2", "02", "0", "0", "01", "1", "1", "12"),
    "666": ("2", "2", "02", "0", "0", "01", "1", "1", "12"),
    "5565": ("23", "2", "02", "0", "01", "13", "3"),
    "55665": ("4", "24", "02", "0", "01", "13", "3", "34"),
    "55666": ("4", "4", "24", "02", "0", "01", "13", "3", "34"),
    "6666": ("23", "2", "02", "0", "0", "01", "1", "13", "3", "3"),
    "6665": ("23", "2", "02", "0", "0", "01", "1", "13", "3"),
}

# In the input chart the centres are numbered first, then the boundary.
# The list gives the new boundary in that numbering after a partial fill.
# The retained centres form the indicated consecutive subpath.
START = ("55666", "666", 2, (5, 6, 7, 8, 0, 1, 11, 12, 13))
BACK = ("6666", "666", 0, (4, 5, 6, 7, 8, 9, 10, 11, 3))
FORWARD = ("6666", "666", 1, (13, 12, 11, 10, 9, 0, 6, 5, 4))
END = ("6665", "666", 0, (4, 5, 6, 7, 8, 9, 10, 11, 3))
LEFT = ("566", "66", 1, (0, 7, 8, 9, 10, 3, 4, 5))
RIGHT = ("665", "66", 0, (7, 6, 5, 4, 2, 10, 9, 8))


def cycle(k):
    return [(i, (i + 1) % k) for i in range(k)]


def chart(name):
    n = len(name)
    rim = CHARTS[name]
    graph = [set() for _ in range(n + len(rim))]

    def edge(i, j):
        assert i != j and j not in graph[i]
        graph[i].add(j)
        graph[j].add(i)

    for i in range(n):
        for j in range(max(0, i - 2), i):
            edge(i, j)
    for i, j in cycle(len(rim)):
        edge(n + i, n + j)
        for label in rim[i]:
            edge(n + i, int(label))
        assert len(set(rim[i]) & set(rim[j])) == 1
    for i, d in enumerate(name):
        assert len(graph[i]) == int(d)
        # Each link around a centre is one chordless cycle.
        link = graph[i]
        assert all(len(graph[j] & link) == 2 for j in link)
        seen = {min(link)}
        for _ in link:
            seen |= set().union(*(graph[j] & link for j in seen))
        assert seen == link
    return graph


def attachments(name, free):
    n = len(name)
    return tuple((v, j) for v, ns in enumerate(chart(name)[:n]) if v in free
                 for j in ns if j >= n or (j in free and j < v))


def fills(name, free, edges, w):
    n = len(name)
    for colours in product(range(4), repeat=len(free)):
        p = [-1] * n
        for v, c in zip(free, colours):
            p[v] = c
        p.extend(w)
        if all(p[i] != p[j] for i, j in edges):
            yield p


def rings(n, w=(0,)):
    if n == len(w):
        if w[-1] != 0:
            yield w
        return
    for c in range(4):
        if c != w[-1]:
            yield from rings(n, w + (c,))


@cache
def pairings(turns):
    """Match the first turn and recurse on the two separate intervals."""
    if not turns:
        return ((),)
    return tuple(((turns[0], turns[j]),) + inside + outside
                 for j in range(1, len(turns), 2)
                 for inside in pairings(turns[1:j])
                 for outside in pairings(turns[j + 1:]))


@cache
def diagrams(turns):
    """Generate all selectable masks, up to simultaneous translation."""
    assert len(turns) % 2 == 0
    diagrams = []
    for matching in pairings(turns):
        masks = [0]
        for i, j in matching:
            interval = (1 << (j + 1)) - (1 << (i + 1))
            masks += [s ^ interval for s in masks]
        diagrams.append(tuple(sorted(masks)))
    return diagrams


def choices(w, a):
    turns = tuple(i for i, j in cycle(len(w)) if w[i] ^ w[j] != a)
    return diagrams(turns)


def painted(w, a, mask):
    return tuple((x ^ a) if (mask >> i) & 1 else x for i, x in enumerate(w))


def permitted(name):
    """Remove fillings and words lost under switches at one difference."""
    free = range(len(name))
    edges = attachments(name, free)
    ws = {w for w in rings(len(CHARTS[name])) if not any(fills(name, free, edges, w))}
    table = {}
    for w in sorted(ws):
        row = []
        for a in range(1, 4):
            keep = {}
            for d in choices(w, a):
                orbit = tuple(painted(w, a, m) for m in d)
                if ws.issuperset(orbit):
                    keep[d] = orbit
            row.append(keep)
        table[w] = row
    while True:
        old = len(table)
        present = table.keys()
        new = {}
        for w, row in table.items():
            r = [{d: orbit for d, orbit in c.items() if all(v in present for v in orbit)}
                 for c in row]
            if all(r):
                new[w] = r
        table = new
        if old == len(table):
            return table


class States:
    def __init__(self, name):
        self.name = name
        self.table = permitted(name)
        self.index = {}
        groups = {}
        orbit = []
        columns = []
        for w, row in self.table.items():
            for a, cuts in enumerate(row, 1):
                for d, reachable in cuts.items():
                    tag = (w, a, d)
                    self.index[tag] = len(orbit)
                    key = (min(reachable), a, d)
                    orbit.append(groups.setdefault(key, len(groups)))
            for triple in product(*row):
                columns.append(tuple(self.index[w, a, d] for a, d in enumerate(triple, 1)))
        self.columns = np.asarray(columns, dtype=np.int32)
        self.orbit = np.asarray(orbit, dtype=np.int32)
        self.ngroups = len(groups)
        self.top = np.ones(len(columns), dtype=bool)

    def close(self, candidate):
        """Keep all three diagrams on one field. A switch fixes just its own."""
        while True:
            used = np.zeros(len(self.index), dtype=bool)
            used[self.columns[candidate]] = True
            broken = np.zeros(self.ngroups, dtype=bool)
            broken[self.orbit[~used]] = True
            lost = broken[self.orbit]
            if not np.any(lost & used):
                return candidate
            candidate = candidate & ~np.any(lost[self.columns], axis=1)


@cache
def project(n, free, same, rim, d):
    """Project the masks by allowing every choice at restored sites."""
    result = set()
    for m in d:
        for t in range(1 << len(free)):
            mask = (m << n) | sum(((t >> i) & 1) << v for i, v in enumerate(free))
            if all(((mask >> i) ^ (mask >> j)) & 1 == 0 for i, j in same):
                b = (mask >> rim[0]) & 1
                result.add(sum((b ^ ((mask >> v) & 1)) << j for j, v in enumerate(rim)))
    return tuple(sorted(result))


class Fill:
    def __init__(self, source, target, recipe):
        name, smaller, start, rim = recipe
        assert (name, smaller) == (source.name, target.name)
        n = len(name)
        size = len(smaller)
        keep = tuple(range(start, start + size))
        free = tuple(i for i in range(n) if i not in keep)
        points = keep + rim
        assert len(set(points)) == len(points)
        assert all(i in rim for i in free)
        g, h = chart(name), chart(smaller)
        for i in range(size):
            assert {points[j] for j in h[i]} == g[points[i]]
        for i, j in cycle(len(rim)):
            assert rim[i] in g[rim[j]]
        edges = attachments(name, free)
        lookup = {tuple(c): i for i, c in enumerate(target.columns)}
        # For each placement retain all possible fills with the same word.
        lost = set()
        pairs = []
        offset = 0
        for w, row in source.table.items():
            count = np.prod([len(c) for c in row])
            for p in fills(name, free, edges, w):
                v = tuple(p[i] ^ p[rim[0]] for i in rim)
                options = []
                for a, cuts in enumerate(row, 1):
                    same = tuple((i, j) for i, j in edges if p[i] ^ p[j] == a)
                    ds = [project(n, free, same, rim, d) for d in cuts]
                    assert set(ds) <= set(choices(v, a))
                    options.append([target.index.get((v, a, d), -1) for d in ds])
                for i, col in enumerate(product(*options), offset):
                    if -1 in col:
                        lost.add(i)
                    else:
                        pairs.append((i, lookup[col]))
            offset += count
        assert offset == len(source.top)
        self.good = source.top.copy()
        self.good[list(lost)] = False
        assert not lost, "A projection escaped the window state space."
        self.src, self.dst = np.asarray(pairs, dtype=np.int32).T
        self.target = target

    def restrict(self, required):
        fits = self.good.copy()
        fits[self.src[~required[self.dst]]] = False
        return fits

    def image(self, possible):
        assert not np.any(possible & ~self.good)
        out = np.zeros_like(self.target.top)
        out[self.dst[possible[self.src]]] = True
        return out


def readback():
    """Compare the literal rotations and both frame maps to the Lean sources."""
    package = Path(__file__).resolve().parents[4] / "lean/fourcolor-classical/MettapediaFourColor"

    def read(which):
        return (package / f"LocalPortRolling{which}.lean").read_text(encoding="utf-8")

    labels = {"one": "5565", "two": "55665", "seed": "55666", "move": "6666", "stop": "6665"}
    charts = read("Charts") + read("Short")
    for label, code in labels.items():
        field = charts.split(f"abbrev {label} : Plate where\n")[1].split("  positive :=")[0]
        n = len(code)
        assert field.startswith(f"  n := {n}\n  k := {len(CHARTS[code])}\n")
        rows = json.loads(field.split("row := !")[1])
        assert len(rows) == n
        for row, links in zip(rows, chart(code)):
            assert len(row) == len(links) and set(row) == links

    joins = read("Ribbon")
    for label, recipe in (("start", START), ("before", BACK), ("after", FORWARD), ("finish", END)):
        code, _, lower, rim = recipe
        n = len(code)
        name = next(k for k, v in labels.items() if v == code)
        block = joins.split(f"def {label} : Frame {name} {n-3} where\n")[1].split("\n\n")[0]
        leave = list(range(lower, lower + 3))
        pick = [i for i in range(n) if i not in leave]
        tags = [f".inl {i - n}" if i >= n else f".inr {pick.index(i)}" for i in rim]
        text = f"leave := !{leave} pick := !{pick} output := ![{', '.join(tags)}]"
        assert " ".join(block.split()) == text
    assert "def PeriodFour := ribbon.Test 7 4" in joins
    print("All five patches and four joins agree with the Lean literals.")


def control():
    middle, left, right = map(States, ("66", "566", "665"))
    x = Fill(left, middle, LEFT)
    y = Fill(right, middle, RIGHT)
    state = middle.close(x.image(left.close(x.good)))
    assert np.any(right.close(y.restrict(state)))
    print("The diamond passes the two-end compatibility test.")


def forget(middle, s):
    active = np.zeros(len(middle.index), dtype=bool)
    active[middle.columns[s]] = True
    return np.all(active[middle.columns], axis=1)


def independent(middle, step, end, before, after, last, initial):
    # Relax only the demand that the three switch diagrams be
    # jointly attainable on each shared triple.
    relaxed = initial
    for i in range(12):
        relaxed = forget(middle, relaxed)
        survives = end.close(last.restrict(relaxed)).sum()
        if survives:
            print("Separate diagrams leave", survives, "terminal states at length", i + 3)
            return
        kept = step.close(before.restrict(relaxed))
        relaxed = middle.close(after.image(kept))
    raise AssertionError("Expected the independent projection to lose information.")


def solve():
    for name in ("5565", "55665"):
        assert not permitted(name)
        print(name, "no consistent words")
    seed, middle, step, end = map(States, ("55666", "666", "6666", "6665"))
    for patch in (seed, middle, step, end):
        print(patch.name, len(patch.table), "words,", len(patch.top), "joint states")
    first = Fill(seed, middle, START)
    before = Fill(step, middle, BACK)
    after = Fill(step, middle, FORWARD)
    last = Fill(end, middle, END)
    initial = middle.close(first.image(seed.close(first.good)))
    previous = []
    current = initial
    while True:
        match = next((i for i, x in enumerate(previous) if np.array_equal(x, current)), None)
        if match is not None:
            print("repeat", len(previous), "=", match)
            assert (len(previous), match) == (11, 7)
            break
        assert len(previous) < 12 and np.any(current)
        assert not np.any(end.close(last.restrict(current)))
        print("length", 3 + len(previous), "states", current.sum(), "terminal states", 0)
        previous.append(current)
        kept = step.close(before.restrict(current) & after.good)
        current = middle.close(after.image(kept))
    independent(middle, step, end, before, after, last, initial)


if __name__ == "__main__":
    readback()
    control()
    solve()
