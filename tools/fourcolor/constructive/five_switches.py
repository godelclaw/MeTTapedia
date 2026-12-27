"""Two five-six contacts testing the number and order of Kempe switches.

The rotations were selected with Brinkmann and McKay's plantri.
Only the supplied rotations and Python's standard library are needed.
"""

from collections import deque
from itertools import product

from three_paths import check, components, edges, proper, sphere, swap


THREE = ("bcdef afghc abhid acijke adklf aelmgb bfmnh bgnoic chojd diopk "
         "djpqle ekqmf flqng gmqpoh hnpji jonqk kpnml", "i", "d", "3210210313210")
RETURN = ("bcdef afghijc abjkd acklme admnf aenogb bfoph bgpqi bhqrsj biskc cjsld "
          "dksrtm dltune emuof fnupg goutqh hptri iqtls irlkj lrqpum mtpon",
          "k", "d", "21203031032121230")


def source(text, a, y, field):
    rotation = {chr(97+i): row for i, row in enumerate(text.split())}
    triples = [(v, x, z) for v, row in rotation.items() for x, z in edges(row)]
    faces = {min((v, x, z), (x, z, v), (z, v, x)) for v, x, z in triples}
    check(len(triples) == 3*len(faces) == len(set(triples)), "oriented faces")
    g = sphere(faces)
    check(all(set(rotation[v]) == g[v] for v in g), "rotation")
    row = rotation[y]
    check(len(row) == 6 and len(g[a]) == 5 and a in row, "contact")
    i = row.index(a)
    _, u, j, b, k, v = row[i:] + row[:i]
    z, = (g[a] & g[v]) - {y}
    w, = (g[a] & g[u]) - {y}
    rim = u+j+b+k+v+z+w
    check(len(set(rim)) == 7 and all(t in g[r] for r, t in edges(rim)), "rim")
    check(g[a] == set(u+v+z+w+y) and g[y] == set(rim[:5]+a), "centre links")
    e = {t: g[t] - {a, y} for t in sorted(g) if t not in (a, y)}
    label = {t: t for t in e}
    label[u] = label[v] = a
    label[j] = label[k] = y
    h = {t: set() for t in sorted(set(label.values()))}
    for t, adj in e.items():
        h[label[t]].update(label[x] for x in adj)
    q = dict(zip(h, map(int, field), strict=True))
    proper(h, q)
    check(len(list(components(h, q))) == 6 and len(set(q.values())) == 4, "stationary")
    p = {t: q[label[t]] for t in e}
    if p[b] != p[z]:
        rim = v+k+b+j+u+w+z
    names = [p[u], p[b], p[j], 6 - p[u] - p[b] - p[j]]
    p = {t: names.index(x) for t, x in p.items()}
    proper(e, p)
    check(word(p, rim) == "0212012", "normal form")
    return g, e, h, label, rim, p


def word(p, rim):
    return "".join(str(p[t]) for t in rim)


def fill(g, p):
    a, y = sorted(set(g)-set(p), key=lambda t: len(g[t]))
    for x, z in product(range(4), repeat=2):
        if x != z and all(x != p[t] for t in g[a]-{y}) and all(z != p[t] for t in g[y]-{a}):
            f = p | {a: x, y: z}
            proper(g, f)
            return f
    return None


def step(e, p, root, pair):
    return next(m for m in components(e, p) if m[:2] == pair and root in m[2])


def script(g, e, p, rim):
    u, j, b, k, v, z, w = rim
    choices = [(b, z, (1, 3), v, (0, 2)), (z, u, (0, 1), w, (2, 3)),
               (v, u, (0, 2), b, (1, 3)), (w, v, (2, 3), z, (0, 1)),
               (b, w, (1, 3), v, (0, 2))]
    rows = ["0210212", "0210213", "0230213", "0230203", "0232023"]
    start, moves = p, []
    for (r, t, pair, s, other), expected in zip(choices, rows, strict=True):
        trial = step(e, p, r, pair)
        if t not in trial[2]:
            last = swap(e, p, trial)
            check(fill(g, last) is not None, "completion")
            return last, moves + [trial]
        move = step(e, p, s, other)
        moves.append(move)
        p = swap(e, p, move)
        check(word(p, rim) == expected, "separated move")
    back = p
    for move in reversed(moves):
        back = swap(e, back, move)
    check(back == start, "exact rewind")
    return p, moves


def stages(e, p):
    """One stage may switch any union of components of a single colour split."""
    parts = list(components(e, p))
    for d in (1, 2, 3):
        group = [m for m in parts if m[0] ^ m[1] == d]
        for mask in range(1, 1 << len(group)):
            q = p
            for i, move in enumerate(group):
                if mask >> i & 1:
                    q = swap(e, q, move)
            yield q


def key(p):
    # Every permutation of four colours preserves the set of the three splits.
    ids = {}
    return tuple(ids.setdefault(p[t], len(ids)) for t in sorted(p))


def shortest(e, p, done, many=False):
    todo = deque([(p, 0)])
    seen = {key(p)}
    while todo:
        q, n = todo.popleft()
        if done(q):
            return n
        neighbours = stages(e, q) if many else (swap(e, q, m) for m in components(e, q))
        for r in neighbours:
            code = key(r)
            if code not in seen:
                todo.append((r, n+1))
                seen.add(code)
    return None


def paired_counts(e, p, rim):
    """Count the two readings in the exterior orbit, up to palette symmetry."""
    u, j, b, k, v, z, w = rim
    counts = [0, 0]
    queue = [p]
    seen = {key(p)}
    for f in queue:
        if f[u] == f[v] and f[j] == f[k] and f[b] != f[u]:
            # Normalize three distinct colours. The omitted one is forced.
            names = [f[u], f[b], f[j], 6 - f[u] - f[b] - f[j]]
            row = "".join(str(names.index(f[t])) for t in rim)
            counts[0] += row == "0212012"
            counts[1] += row == "0212021"
        for m in components(e, f):
            q = swap(e, f, m)
            code = key(q)
            if code not in seen:
                queue.append(q)
                seen.add(code)
    return len(queue), counts


def replay(example, expected):
    g, e, h, label, rim, p = source(*example)
    after, moves = script(g, e, p, rim)

    def complete(f):
        return fill(g, f) is not None

    depth = shortest(e, p, complete)
    levels = shortest(e, p, complete, many=True)
    total, counts = paired_counts(e, p, rim)
    check((depth, levels, total, counts) == expected, "distances and paired readings")
    check(len(moves) == 5, "takes all five switches")
    print(len(g), rim, depth, levels, total, counts, moves, word(after, rim))
    if example == THREE:
        check(complete(after), "fifth exit")
        return
    check(not complete(after) and word(after, rim) == "0232023", "opposite reading")
    q = {label[t]: after[t] for t in e}
    proper(h, q)

    def unfold(r):
        return {t: r[label[t]] for t in e}

    check(unfold(q) == after, "same quotient")
    check(len(list(components(h, q))) == 7, "mobile quotient")
    check(shortest(h, q, lambda r: complete(unfold(r))) is None, "quotient still trapped")
    check(shortest(e, after, complete) == 3, "reopen after return")
    check(shortest(e, after, complete, many=True) == 2, "two stages after return")


if __name__ == "__main__":
    replay(THREE, (3, 3, 112, [1, 2]))
    replay(RETURN, (3, 2, 317, [7, 1]))
