"""One widened sphere, two visits to six successive binary rim words.

The repeated choices close. A different first choice fills both missing
sites. The final test uses a complete colouring of the same sphere.
"""

from itertools import combinations

from port_surface import sphere
from readback import require

# Site i carries twelve bits in order from the low bit up.
LABELS = (0, 3575, 130, 2600, 1430, 3835, 2936, 131, 195, 1398,
          3629, 3541, 1666, 2856, 3543, 45, 2902, 2906, 3821, 1408)
LINKS = (
    (0, 1), (0, 5), (0, 16), (0, 17), (0, 18), (1, 2), (1, 12), (1, 13),
    (1, 15), (1, 17), (2, 3), (2, 6), (2, 11), (2, 13), (2, 14), (3, 4),
    (3, 7), (3, 8), (3, 9), (3, 11), (4, 5), (4, 6), (4, 8), (4, 15),
    (5, 15), (5, 16), (6, 7), (6, 8), (6, 10), (6, 11), (6, 12), (6, 14),
    (6, 15), (7, 9), (7, 10), (7, 11), (8, 9), (8, 10), (9, 10), (12, 13),
    (12, 14), (12, 15), (13, 14), (15, 16), (15, 17), (15, 19), (16, 18),
    (16, 19), (17, 18), (17, 19), (18, 19),
)
CENTRES = (20, 21)
BORDER = ((0, 1, 2, 3), (3, 4, 5, 0))
EDGES = {*LINKS, CENTRES, *((i, v) for v, arc in zip(CENTRES, BORDER) for i in arc)}
CUT = {6, 10, 12, 15, 19}
WORDS = ("010001", "011011", "010010", "000101", "010011", "010101")
TURNS = ((0, 5), (0, 2), (0, 4), (2, 3), (0, 1), (3, 4))


def proper(edges, field):
    require(all(field[i] != field[j] for i, j in edges), "improper edge")


def ends(u, v):
    return min(u, v), max(u, v)


def widen(edges, cut, field):
    """Apply the same linear formula to every bit and all common paths."""
    new, out = edges.copy(), field.copy()
    tips = {}
    number = 1 + max(max(edge) for edge in edges)

    def fresh(value):
        nonlocal number
        out[number] = value
        number += 1
        return number - 1

    for u, v in sorted(edges):
        if (u in cut) == (v in cut):
            continue
        i, j = fresh(field[v]), fresh(field[u])
        tips[u, v], tips[v, u] = i, j
        new.remove((u, v))
        new.update((ends(u, i), ends(i, j), ends(j, v)))
    panels = 0
    for tri in combinations(sorted(field), 3):
        if not (set(tri) & cut and set(tri) - cut):
            continue
        if not set(combinations(tri, 2)) <= edges:
            continue
        a, b, t = sorted(tri, key=lambda x: sum((x in cut) != (j in cut) for j in tri))
        rim = (a, b, tips[b, t], tips[t, b], t, tips[t, a], tips[a, t])
        x, y, z = field[a], field[b], field[t]
        f = x ^ y ^ z
        row = [fresh(c) for c in (f, x, f, x, y, f, y)]
        hub = fresh(z)
        for k, w in enumerate(row):
            new.update(ends(w, i) for i in (rim[k], rim[(k+1) % 7], row[k-1], hub))
        panels += 1
    require(2*panels == len(tips), "both sides filled")
    return new, out


def component(edges, values, diff, v):
    adjacent = {i: set() for i in values}
    for i, j in edges:
        if values[i] ^ values[j] == diff:
            adjacent[i].add(j)
            adjacent[j].add(i)
    part, todo = {v}, [v]
    while todo:
        extra = adjacent[todo.pop()] - part
        todo.extend(extra)
        part.update(extra)
    return part


def switch(field, name, change):
    return {i: v ^ (name if i in change else 0) for i, v in field.items()}


def fill(field):
    x, y = [set(range(4)) - {field[v] for v in arc} for arc in BORDER]
    return [(u, v) for u in sorted(x) for v in sorted(y) if u != v]


def pairs(edges, labels):
    def bit(i):
        return {v: (x >> (i % 12)) & 1 for v, x in labels.items()}

    paints = []
    for i in range(12):
        x, y = bit(i), bit(i+1)
        require("".join(str(x[j]) for j in range(6)) == WORDS[i % 6], "named rim")
        a, b = TURNS[i % 6]
        require(x[a] != x[a+1] and (b+1) % 6 in component(edges, x, 0, a)
                and b in component(edges, x, 0, a+1), "both paths")
        paint = {v: (x[v] << (1-i % 2)) | (y[v] << (i % 2)) for v in x}
        proper(edges, paint)
        require(not fill(paint), "no immediate fill on this tour")
        paints.append(paint)
    for i in range(12):
        p, q = paints[i-1], paints[i]
        change = {v for v in p if p[v] != q[v]}
        name = 1 << (i % 2)
        require(change and switch(p, name, change) == q, "one direction")
        require(all(p[u] ^ p[v] != name or (u in change) == (v in change)
                    for u, v in edges), "whole components")
    for i in range(6):
        require(any((paints[i][u] ^ paints[i][v]) != (paints[i+6][u] ^ paints[i+6][v])
                    for u, v in edges), "the second visit changes the interior")
    print("Twelve phases, all required paths, same boundary after six, same field after twelve")
    return paints[0]


def exit_tour(edges, start):
    # Keep the xor of the two bits. A name-3 exchange keeps that bit fixed.
    for i in range(6):
        changed = component(edges, start, 3, i)
        end = switch(start, 3, changed)
        if fill(end):
            proper(edges, end)
            return changed, end
    raise ValueError("no one-component exit")


def detach(edges):
    p = dict(enumerate((2, 0, 2, 0, 2, 0, 0, 1, 1, 2, 3, 3, 2, 1, 3, 1, 3, 3, 0, 2, 3, 1)))
    proper(EDGES, p)
    check, out = widen(EDGES, CUT, p)
    require(check == edges, "same sphere")
    proper(edges, out)
    for v in sorted(set(out) - set(p)):
        first = component(edges, out, 3, v)
        if not first.isdisjoint(p):
            continue
        mid = switch(out, 3, first)
        proper(edges, mid)
        second = component(edges, mid, 2, 18)
        if 19 in second:
            continue
        end = switch(mid, 2, second)
        proper(edges, end)
        require(all(mid[i] == p[i] for i in p) and end[18] == end[19], "old edge")
        print("Hidden component at", v, "of size", len(first),
              "then at 18 of size", len(second), "frees old edge 18-19")
        return
    raise ValueError("no hidden component")


def review(edges, field, size):
    require(len(field) == size-2, "widened exterior")
    adjacent = sphere(size, sorted(edges))
    for x, y, arc in zip(CENTRES, reversed(CENTRES), BORDER, strict=True):
        require(adjacent[x] == {y, *arc}, "contact")
    exterior = {e for e in edges if not set(e).intersection(CENTRES)}
    start = pairs(exterior, field)
    changed, end = exit_tour(exterior, start)
    end.update(zip(CENTRES, fill(end)[0], strict=True))
    proper(edges, end)
    print("One other component of size", len(changed), "restores both centres")


def main():
    edges, field = widen(EDGES, CUT, dict(enumerate(LABELS)))
    review(edges, field, 222)
    detach(edges)
    # The last vertex is the hub of one of the new panels.
    nested, more = widen(edges, {max(field)}, field)
    review(nested, more, 292)


if __name__ == "__main__":
    main()
