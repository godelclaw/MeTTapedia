"""A return through a chain of touching pentagons.

Index 0 has neighbours 1,2,3,8,9 in rim order. Across 2,3 the
lateral exit 6 returns to 0 through the chain. The selected
opening is 2--4. Each extra block lengthens the chain by two.
"""

from itertools import pairwise
import sys

from double_return import component, ends, proper, switch
from port_surface import sphere
from readback import require


START = ("230301020102132302101323231320130213230210310203012031301230302"
         "10213102312032103102323010201201212102102021020121021021010123")
FINISH = ("213001231032132320101232321320130213230310210302013031301230302"
          "10213102313032102103232010201201212102102021020121021021010123")
SPOKES = ((2,), (2, 3), (3,), (3,), (3, 0), (0, 1), (1,), (1, 2))


def surface(k):
    """Attach four annuli. A step of length w has w+1 neighbours above it."""
    require(k >= 0, "negative repetition count")
    edges = {(0, 1), (0, 2), (0, 3), (1, 2), (2, 3)}
    edges.update((i, j) for j, arc in enumerate(SPOKES, 4) for i in arc)

    def hoop(start, n):
        ring = list(range(start, start + n))
        edges.update(ends(ring[t-1], v) for t, v in enumerate(ring))
        return ring

    def add(ring, step):
        outer = hoop(ring[-1]+1, sum(step))
        t = 0
        for v, width in zip(ring, step, strict=True):
            edges.update((v, outer[d % len(outer)]) for d in range(t, t+width+1))
            t += width
        return outer

    def lower(ring, v):
        return sum((u, v) in edges for u in range(ring[0]))

    a = [3+2*k, 2, 1, 3, 2, 2, 1, 2]
    first = add(hoop(4, 8), a)
    path = [0, 1, 10] + first[sum(a[:-1]):] + first[:sum(a[:2])+1] + [6]
    second = add(first, [(2 if v in path else 4) - lower(first, v) for v in first])
    third = add(second, [max(1, 3 - lower(second, v)) for v in second])
    last = add(third, [1]*len(third))
    pole = last[-1] + 1
    edges.update((v, pole) for v in last)
    return edges, path, sphere(pole+1, edges)


def field(word, k):
    for pos, pair in ((90, "01"), (54, "32"), (30, "10"), (15, "32")):
        word = word[:pos] + pair*k + word[pos:]
    return dict(enumerate(map(int, word)))


def extends(adj, outside):
    """Search the erased vertices only, always using the same outside field."""
    q = outside.copy()
    todo = set(range(len(adj))) - q.keys()

    def visit():
        if not todo:
            return True
        options = {v: {0, 1, 2, 3} - {q[u] for u in adj[v] if u in q} for v in todo}
        v = min(todo, key=lambda x: (len(options[x]), x))
        if not options[v]:
            return False
        todo.remove(v)
        for t in options[v]:
            q[v] = t
            if visit():
                return True
        todo.add(v)
        del q[v]
        return False

    return visit()


def replay(k):
    edges, path, adj = surface(k)
    require(len(adj) == 125+8*k and len(path) == 12+2*k, "surface size")
    require(len(set(path)) == len(path), "repeated pentagon")
    require(all(len(adj[i]) == 5 for i in path), "degree on return")
    require(all(ends(i, j) in edges for i, j in pairwise(path)), "pentagon contact")
    for v, rim in ((0, [1, 2, 3, 8, 9]), (2, [1, 0, 3, 5, 4, 11]), (3, [0, 2, 5, 6, 7, 8])):
        require(adj[v] == set(rim), "spokes")
        require(all(ends(rim[t-1], i) in edges for t, i in enumerate(rim)), "rim order")
    require(path[0] == 0 and path[-1] == 6, "lateral exit")
    p, q = field(START, k), field(FINISH, k)
    require(set(p) == set(q) == set(range(len(adj))), "total fields")
    require({e for e in edges if p[e[0]] == p[e[1]]} == {(2, 4)}, "prescribed opening")
    holes = set(path) | {2, 3}
    ext = {(i, j) for i, j in edges if i not in holes and j not in holes}
    outside = {i: v for i, v in p.items() if i not in holes}
    require(not extends(adj, outside), "direct fill")
    tested = 0
    for diff in (1, 2, 3):
        used = set()
        for v in outside:
            if v not in used:
                part = component(ext, outside, diff, v)
                used.update(part)
                require(not extends(adj, switch(outside, diff, part)), "one exchange")
                tested += 1
    sizes = []
    for v in (7, 8):
        part = component(ext, outside, 1, v)
        sizes.append(len(part))
        outside = switch(outside, 1, part)
    require(all(q[i] == v for i, v in outside.items()), "one common exterior")
    proper(edges, q)
    print(len(path), "pentagons,", tested, "single moves excluded, restored using", sizes)


if __name__ == "__main__":
    for size in map(int, sys.argv[1:] or (0, 1, 4)):
        replay(size)
