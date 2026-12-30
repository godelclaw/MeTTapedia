"""Combine three whole exterior colourings, and test a proposed extremum.

The small example uses the cyclic orders produced by Brinkmann and McKay's
plantri 5.8 (-c5a 18). The seven rows give a direct upper bound without
searching over colourings. Vertex labels start at zero and the hole is 0.
"""

from collections import Counter
from itertools import product

from loom import edge
from port_surface import sphere
from readback import require
from spin import parts, switch

ORDERS = ("bcdef,afghc,abhid,acijke,adklmnf,aengb,bfnoh,bgopic,chpjd,"
          "dipqk,djqle,ekqrm,elron,emogf,gnmrph,horqji,jprlk,lqpom")
RIM = (5, 1, 2, 3, 4)
FLIP = (10, 16, 9, 3, 4, 11, 17, 15, 8, 2, 0, 5, 13, 12, 14, 7, 1, 6)
WEIGHTS = {
    0: {6: 4, 8: 5, 9: -1, 10: 4, 11: -2, 12: 3, 13: 1, 16: 2, 17: 4},
    1: dict.fromkeys((4, 8, 9, 17), 1),
    2: dict.fromkeys((4, 6, 9, 17), 1),
    5: {8: 1},
    6: dict.fromkeys((4, 8, 9, 17), 1),
    8: {0: 2, 1: 1, 4: 1, 6: 2, 10: 2, 12: 1, 13: 1, 16: 1, 17: 2},
    12: {8: 1},
}


def cyclic(u, v, w):
    return min((u, v, w), (v, w, u), (w, u, v))


def check_disk():
    rows = [tuple(ord(c)-97 for c in r) for r in ORDERS.split(",")]
    full = {edge(i, j) for i, t in enumerate(rows) for j in t}
    g = sphere(len(rows), sorted(full))
    require(list(map(set, rows)) == g, "rows give the same graph")
    count = Counter(cyclic(i, u, v) for i, t in enumerate(rows)
                    for u, v in zip(t, t[1:] + t[:1]))
    faces = set(count)
    require(len(faces) == 32 and set(count.values()) == {3}, "consistent orientation")
    require(rows[0] == RIM[1:] + RIM[:1], "rim order")
    require({FLIP[i] for i in FLIP} == set(FLIP) == set(range(18)) and
            {edge(FLIP[i], FLIP[j]) for i, j in full} == full, "symmetry")
    require(set(WEIGHTS) | {FLIP[i] for i in WEIGHTS} ==
            {i for i in range(18) if len(g[i]) == 5}, "all vacancies")
    return g, full, faces


def extreme(g, faces):
    """Cover counts from the minority chirality, for a score of at least 19."""
    for x, row in WEIGHTS.items():
        interior = set(range(len(g))) - {x} - g[x]
        six = {i for i in interior if len(g[i]) == 6}
        sites = interior - six
        require(set(row) <= sites, "only interior defects receive weights")
        for i in interior:
            away = len(sites - g[i] - {i})
            require(away >= {5: 1, 6: 4, 7: 0}[len(g[i])], "at most four minority triangles")
        f = {t: sum(row.get(i, 0) for i in t)
             for t in faces if x not in t and not six.intersection(t)}
        cap = max(f.values())
        need = sum(w*((-len(g[i])) % 3) for i, w in row.items())
        require(cap >= 0 and need >= 4*cap, "weighted cover")
        if x == 0:
            require(need == 4*cap == 20, "four tight triangles")
            tight = {t for t, w in f.items() if w == cap}
            require(len(tight) == 4, "unique support")
        else:
            require(need > 4*cap, "excluded vacancy")
    return tight


def spin(p, t):
    i, j, k = t
    return ((p[i] ^ p[j]) - (p[j] ^ p[k])) % 3


def score(p, disk):
    signs = [spin(p, t) for t in disk]
    require(0 not in signs, "nonzero signs")
    return abs(signs.count(1) - signs.count(2))


def norm(p, shift):
    m = {p[j]: (0, 2, 0, 1, 3)[(i-shift) % 5] for i, j in enumerate(RIM)}
    require(set(m) == set(m.values()) == set(range(4)), "permutation")
    q = tuple(m[c] for c in p)
    require(all(q[j] == (0, 2, 0, 1, 3)[(i-shift) % 5]
                for i, j in enumerate(RIM)), "normal form")
    return q


def clashes(fields, disk):
    return sum(len({spin(p, t) for p in fields}) == 1 for t in disk)


def restore(n, full, fields, disk):
    for p, k in zip(fields, (0, 2, 3), strict=True):
        require(norm(p, k) == p, "canonical field")
        require(all(p[u] != p[v] for u, v in full if u), "proper off 0")
    require(not clashes(fields, disk), "no unanimous triangle")
    c = {0: 0}
    links = [[] for _ in range(n)]
    for u, v in full:
        t = ((1, 0, 2, 2)[fields[2][v]] if not u else
             sum(p[u] ^ p[v] for p in fields) % 3)
        for i, j in ((u, v), (v, u)):
            links[i].append((j, t or 3))
    queue = [0]
    for i in queue:
        for j, d in links[i]:
            if j not in c:
                c[j] = c[i] ^ d
                queue.append(j)
            require(c[i] ^ c[j] == d, "edge readback")
    require(len(c) == n and all(c[u] != c[v] for u, v in full), "complete witness")
    return "".join(str(c[i]) for i in range(n))


def run():
    g, full, faces = check_disk()
    exterior = sorted(e for e in full if e[0])
    disk = {t for t in faces if 0 not in t}
    p = tuple(map(int, "020130313020120213"))
    require(all(p[i] != p[j] for i, j in exterior), "start")
    require(extreme(g, faces) == {t for t in disk if spin(p, t) == 1}, "attainment")
    for d in (1, 2, 3):
        for part, _ in parts(p, exterior, d):
            y = switch(p, part, d)
            require(len({y[i] for i in RIM}) == 4, "no immediate exit")

    def change(a, b, d):
        require(any(k == b for k, _ in parts(a, exterior, d)), "actual component")
        return switch(a, b, d)

    q, r = change(p, {2, 8, 9}, 3), change(p, {5}, 1)
    y = change(r, {2, 8, 9}, 3)
    require(all(y[i] != y[j] for i, j in full), "restored at 0")
    require([score(t, disk) for t in (p, r, y)] == [19, 17, 7], "score drop")
    print("Maximum 19, then 17 and 7. Sum", restore(len(g), full,
          (p, norm(q, 2), norm(r, 3)), disk))

    a, b, c = [tuple(map(int, s)) for s in
               ("020130313202012031", "030201021031321320", "013020202313013102")]
    require(all(t[i] != t[j] for i, j in exterior for t in (a, b, c)), "three inputs")
    require(clashes((a, b, c), disk) == 4, "four unanimous triangles")
    for d in (1, 2, 3):
        free = sorted((k for k, _ in parts(a, exterior, d) if not k.intersection(RIM)), key=min)
        require(free == ([{9, 10, 11, 12, 14, 15}, {16, 17}] if d == 2 else []),
                "components free of the rim")
        for bits in product((0, 1), repeat=len(free)):
            changed = set().union(*(s for s, bit in zip(free, bits) if bit))
            t = switch(a, changed, d)
            damage = clashes((t, b, c), disk)
            require(damage == {(0, 0): 4, (1, 0): 4, (0, 1): 8, (1, 1): 0, (): 4}[bits],
                    "joint choice")
            if not damage:
                print("Both components required. Sum", restore(len(g), full, (t, b, c), disk))


if __name__ == "__main__":
    run()
