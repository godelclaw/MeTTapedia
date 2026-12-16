"""Recognize switched capped cylinders from arbitrary labelled cyclic links."""

import json
from collections import Counter
from pathlib import Path

from paired import check


def links(n, faces):
    """Recover a single cyclic link at every vertex from oriented triangles."""
    step = [{} for _ in range(n)]
    for a, b, c in faces:
        check(len({a, b, c}) == 3)
        for u, v, w in ((a, b, c), (b, c, a), (c, a, b)):
            check(v not in step[u])
            step[u][v] = w
    result = []
    for row in step:
        check(row and set(row) == set(row.values()))
        r = [min(row)]
        while row[r[-1]] != r[0]:
            r.append(row[r[-1]])
        check(len(row) == len(r))
        result.append(r)
    validate(result)
    return result


def validate(rows):
    n = len(rows)
    check(sum(map(len, rows)) == 6 * n - 12)
    for u, r in enumerate(rows):
        check(len(r) == len(set(r)) >= 3 and u not in r)
        for v, w in zip(r, r[1:] + r[:1]):
            check(0 <= v < n and u in rows[v] and rows[v][rows[v].index(u) - 1] == w)
    seen, work = {0}, [0]
    while work:
        for v in rows[work.pop()]:
            if v not in seen:
                seen.add(v)
                work.append(v)
    check(len(seen) == n)


def cylinder(width, h, chosen, ear=False):
    """Rows 0..h. Poles 0,1. A selected horizontal owns the two adjacent faces."""
    check(width >= 6 and width % 2 == 0 and h >= 1)
    check(all(0 < r < h and 0 <= i < width for r, i in chosen))

    def v(r, i):
        return 2 + r * width + i % width

    colours = [2, 2 * ((h + 1) % 2)] + [
        2 * (r % 2) + (i % 2) for r in range(h + 1) for i in range(width)
    ]
    n = len(colours)
    faces = []
    for i in range(width):
        j = i + 1
        faces.extend(
            [
                (0, v(0, i), v(0, j)),
                (1, v(h, j), v(h, i)),
                (v(0, j), v(0, i), v(1, i)),
                (v(h - 1, j), v(h, i), v(h, j)),
            ]
        )
        for r in range(1, h):
            x, z, y, w = v(r - 1, j), v(r, i), v(r + 1, i), v(r, j)
            check(len({colours[t] for t in (x, z, y, w)}) == 4)
            if (r, i) in chosen:
                faces.extend([(x, z, y), (x, y, w)])
            else:
                faces.extend([(x, z, w), (w, z, y)])
    rows = links(n, faces)
    if ear:
        a, b, c = v(h - 1, 0), v(h, -1), v(h, 0)
        check([len(rows[i]) for i in (a, b, c)] == [7, 5, 5])
        faces.remove((a, b, c))
        faces.extend([(a, b, n), (b, c, n), (c, a, n)])
        parent = links(n + 1, faces)
        check(sum(map(len, parent)) == sum(map(len, rows)) + 6)
        check([[u for u in row if u != n] for row in parent[:n]] == rows)
        rows = parent
        colours.append(colours[a] ^ colours[b] ^ colours[c])
    check(all(colours[i] != colours[j] for i, row in enumerate(rows) for j in row))
    return rows, colours


def chart(source, target):
    """A dart and a global orientation determine at most one isomorphism."""
    if Counter(map(len, source)) != Counter(map(len, target)):
        return None
    n = len(source)
    for a, row in enumerate(target):
        if len(row) != len(source[0]):
            continue
        for b in row:
            for step in (1, -1):
                f = {0: a, source[0][0]: b}
                inverse = {v: u for u, v in f.items()}
                queue = [(0, source[0][0])]
                done = set()
                while queue:
                    u, root = queue.pop()
                    if u in done:
                        continue
                    done.add(u)
                    src, dst = source[u], target[f[u]]
                    if len(src) != len(dst):
                        break
                    offset = dst.index(f[root]) - step * src.index(root)
                    for i, v in enumerate(src):
                        w = dst[(offset + step * i) % len(dst)]
                        if f.setdefault(v, w) != w or inverse.setdefault(w, v) != v:
                            break
                        if v not in done:
                            queue.append((v, u))
                    else:
                        continue
                    break
                else:
                    check(len(done) == len(f) == len(inverse) == n)
                    return f, step
    return None


def recognize(rows):
    """Test the full and shortened width-six strips and the attached ear."""
    validate(rows)
    ear = any(len(r) == 3 for r in rows)
    bands, rem = divmod(len(rows) - 2 - int(ear), 6)
    if rem or bands < 3:
        return None
    h = bands - 1
    for short in (False, True):
        if (ear and not short) or (short and h < 3):
            continue
        model, witness = cylinder(6, h, {(r, 0) for r in range(1, h - short)}, ear)
        result = chart(model, rows)
        if result is None:
            continue
        f, orientation = result
        field = [0] * len(rows)
        for i, j in f.items():
            field[j] = witness[i]
        check(all(field[u] != field[v] for u, row in enumerate(rows) for v in row))
        return h, short, ear, orientation, field
    return None


def straight(rows, width=5):
    """Follow opposite darts. Recover straight cycles of length five or six."""
    check(width in (5, 6))
    validate(rows)
    found = {}
    for u, row in enumerate(rows):
        if len(row) != 6:
            continue
        for v in row:
            path = [v, u]
            for _ in range(width):
                x, y = path[-2:]
                if len(rows[y]) != 6:
                    break
                path.append(rows[y][(rows[y].index(x) + 3) % 6])
            if (
                len(path) == width + 2
                and path[:2] == path[-2:]
                and len(set(path[:width])) == width
            ):
                found[frozenset(path[:width])] = tuple(path[:width])
    return list(found.values())


def pentagonal(h):
    """Positive control with h bands, hence h-1 straight pentagons."""

    def v(r, i):
        return 2 + r * 5 + i % 5

    faces = []
    for i in range(5):
        faces.extend([(0, v(0, i), v(0, i + 1)), (1, v(h, i + 1), v(h, i))])
        for r in range(h):
            faces.extend(
                [
                    (v(r, i + 1), v(r, i), v(r + 1, i)),
                    (v(r, i + 1), v(r + 1, i), v(r + 1, i + 1)),
                ]
            )
    return links(2 + 5 * (h + 1), faces)


def test():
    for height in (1, 2, 3, 11, 40):
        for width, rows in [
            (5, pentagonal(height)),
            (6, cylinder(6, height, set())[0]),
        ]:
            expected = {
                frozenset(range(2 + r * width, 2 + (r + 1) * width))
                for r in range(1, height)
            }
            for rotation in (rows, [r[::-1] for r in rows]):
                check(set(map(frozenset, straight(rotation, width))) == expected)
    for h in (2, 3, 11, 40):
        for short, ear in ((False, False), (True, False), (True, True)):
            if short and h < 3:
                continue
            rows, _ = cylinder(6, h, {(r, 0) for r in range(1, h - short)}, ear)
            deg = Counter(map(len, rows))
            check(deg[5] == (11 if ear else 12 + short))
            check(deg[7] == short - ear and deg[8] == deg[3] == ear)
            n = len(rows)
            # Relabel, reverse and change the starting dart independently at each vertex.
            target = [[n - 1 - v for v in reversed(row)] for row in reversed(rows)]
            target = [r[i % len(r) :] + r[: i % len(r)] for i, r in enumerate(target)]
            check(recognize(target)[:3] == (h, short, ear))
            original, _ = cylinder(6, h, set())
            check(chart(original, rows) is None)
    cylinder(8, 7, {(r, i) for r in range(1, 7) for i in range(8)})
    fixtures = json.loads(Path(__file__).with_name("hinge_packings.json").read_text())
    for name, data in fixtures.items():
        result = recognize(data["rows"])
        rings = straight(data["rows"])
        hexagons = straight(data["rows"], 6)
        check(not rings and not hexagons)
        print(
            name,
            "straight pentagons",
            len(rings),
            "straight hexagons",
            len(hexagons),
            result[:3] if result else "outside the two strip templates",
        )
    broken = [r[:] for r in rows]
    broken[0].reverse()
    try:
        recognize(broken)
    except ValueError:
        return
    raise AssertionError("accepted one locally reversed star")


if __name__ == "__main__":
    test()
