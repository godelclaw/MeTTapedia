"""An exchange obstruction and its release at two contacts of one sphere.

The rotation was selected with Brinkmann and McKay's plantri.
Only the supplied rotation and Python's standard library are needed.
"""

from ast import literal_eval
from collections import deque
from itertools import combinations
from pathlib import Path
import re

from straight_return import check, edges, sphere


LINKS = ("bcdef afghc abhijd acjkle adlmf aemgb bfmnoh bgoic chopj "
         "cipkd djpql dkqnme elngf gmlqo gnqpih ioqkj kponl").split()
ROTATION = {chr(97+i): row for i, row in enumerate(LINKS)}
LEAN = Path(__file__).resolve().parents[3] / "lean/fourcolor-classical/MettapediaFourColor"


def source():
    triples = [(v, x, y) for v, row in ROTATION.items() for x, y in edges(row)]
    faces = {min((v, x, y), (x, y, v), (y, v, x)) for v, x, y in triples}
    check(len(triples) == 3*len(faces) == len(set(triples)), "oriented faces")
    g = sphere(faces)
    check(all(set(ROTATION[v]) == g[v] for v in g), "rotation")
    return g


def contact(g, y):
    row = ROTATION[y]
    check(len(g["a"]) == 5 and len(row) == 6 and row[0] == "a", "contact")
    _, u, j, b, k, v = row
    e = {t: g[t] - {"a", y} for t in sorted(g) if t not in ("a", y)}
    label = dict(zip(e, e, strict=True))
    label[u] = label[v] = "a"
    label[j] = label[k] = y
    h = {t: set() for t in sorted(set(label.values()))}
    for t, adj in e.items():
        h[label[t]].update(label[x] for x in adj)
    for t, adj in h.items():
        check(t not in adj, "loop after identification")
    full = label | {"a": "a", y: y}
    check(all({full[x] for x in g[t]} - {full[t]} <= h[full[t]] for t in g),
          "same quotient from both closed stars")
    return e, h, label, (u, v), (j, k)


def vector(text, key):
    # Read the finite Lean input vectors as data, without executing them.
    chunk = text.split("def " + key + " :", 1)[1].split("!", 1)[1].split("\n\n", 1)[0]
    return literal_eval(chunk.strip())


def match_lean(e, h, label, q, first, last):
    data = (LEAN / "StraightExample.lean").read_text()
    steps = (LEAN / "StraightUnfold.lean").read_text()
    for graph, name in [(e, "outsideRows"), (h, "foldedRows")]:
        vs = list(graph)
        check(vector(data, name) == [[vs.index(t) for t in sorted(graph[v])] for v in vs], name)
    check(vector(data, "label") == [list(h).index(label[t]) for t in e], "projection")
    rim = data.split("def rim :", 1)[1].split("\n\n", 1)[0]
    ix = dict(re.findall(r"^  ([ujbkvzw]) := (\d+)$", rim, re.M))
    check("".join(list(e)[int(ix[t])] for t in "ujbkvzw") == "bhijdef", "oriented rim")
    for doc, name, p in [(data, "field", q), (steps, "first", first), (steps, "last", last)]:
        check(vector(doc, name) == [divmod(p[t], 2) for t in sorted(p)], name)


def proper(g, p):
    check(set(g) == set(p) and set(p.values()) <= set(range(4)), "domain")
    check(all(p[v] != p[t] for v in g for t in g[v]), "edge")


def components(g, p):
    for i, j in combinations(range(4), 2):
        left = {t for t in g if p[t] in (i, j)}
        while left:
            todo = [min(left)]
            seen = set()
            while todo:
                t = todo.pop()
                if t not in seen:
                    seen.add(t)
                    todo.extend((g[t] & left) - seen)
            yield i, j, "".join(sorted(seen))
            left -= seen


def swap(g, p, move):
    check(move in components(g, p), "must exchange a whole component")
    i, j, part = move
    q = {v: x ^ (i ^ j) if v in part else x for v, x in p.items()}
    proper(g, q)
    return q


def fill(g, p, y):
    a_options = set(range(4)) - {p[x] for x in g["a"] if x != y}
    y_options = set(range(4)) - {p[x] for x in g[y] if x != "a"}
    for x in sorted(a_options):
        for z in sorted(y_options - {x}):
            ans = p | {"a": x, y: z}
            proper(g, ans)
            return "".join(str(ans[v]) for v in sorted(g))
    return None


def tip_masks(g, y, e, p, near, far):
    """Check all simultaneous requests on the original exterior."""
    u, v = near
    j, k = far
    b = ROTATION[y][3]
    c, d, a = p[u], p[j], p[b]
    check(c == p[v] and d == p[k] and len({c, d, a}) == 3, "three colours")
    tips = (u, v, j, k)
    for diff, size in [(c ^ a, 16), (c ^ d, 4), (d ^ a, 8)]:
        parts = [m for m in components(e, p) if m[0] ^ m[1] == diff]
        check(len(parts) == (4 if diff == c ^ a else 3), "tight component count")
        outcomes = set()
        for subset in range(1 << len(parts)):
            q = p
            for i, move in enumerate(parts):
                if subset >> i & 1:
                    q = swap(e, q, move)
            check(fill(g, q, y) is None, "one split cannot finish")
            outcomes.add(tuple(q[t] != p[t] for t in tips))
        expected = set()
        for mask in range(16):
            bits = tuple(bool(mask >> i & 1) for i in range(4))
            if diff == c ^ d and bits[:2] != bits[2:]:
                continue
            if diff == d ^ a and bits[2] != bits[3]:
                continue
            expected.add(bits)
        check(outcomes == expected and len(outcomes) == size, "exact tip masks")


def distance(g, y, e, p, keep=None):
    """Shortest walk up to global palette permutations, retaining named witnesses."""
    todo = deque([(p, 0)])
    seen = set()
    while todo:
        q, n = todo.popleft()
        names = {}
        key = tuple(names.setdefault(q[v], len(names)) for v in e)
        if key in seen:
            continue
        seen.add(key)
        if fill(g, q, y):
            return n
        for move in components(e, q):
            r = swap(e, q, move)
            if keep is None or r[keep[0]] == r[keep[1]]:
                todo.append((r, n+1))
    return None


def replay():
    g = source()
    for y, raw in [("c", "0212113230301"), ("d", "0122323110103")]:
        e, h, label, near, far = contact(g, y)
        q = dict(zip(h, map(int, raw), strict=True))
        proper(h, q)
        check(len(set(q.values())) == 4 and len(list(components(h, q))) == 6, "frozen")
        p = {v: q[label[v]] for v in e}
        proper(e, p)
        check(fill(g, p, y) is None, "both centres demand the same colour")
        tip_masks(g, y, e, p, near, far)
        if y == "c":
            first = swap(e, p, (0, 2, "bfh"))
            last = swap(e, first, (1, 2, "bg"))
            match_lean(e, h, label, q, first, last)
            result = fill(g, last, y)
            check(result == "21301020123230301" and distance(g, y, e, p) == 2, "repair")
            print("ac, quotient frozen, two exchanges after opening,", result)
        else:
            lengths = [distance(g, y, e, p, x) for x in (None, near, far)]
            check(lengths == [3, None, 4], "second contact")
            print("ad, quotient frozen, shortest unrestricted / near tied / far tied", lengths)


if __name__ == "__main__":
    replay()
