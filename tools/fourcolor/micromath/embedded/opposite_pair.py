"""An actual two-opening conflict and a component repair on the same sphere."""

from port_surface import sphere
from paired_ribbon import EDGES
from readback import require


# Centres, first triple a,b,c and opposite triple i,j,k.
# The shared site 5 is c in the first opening and a in the second.
CELLS = [((20, 21), (3, 1, 5), (0, 4, 2)), ((11, 6), (5, 12, 1), (7, 0, 18))]


def extract(graph, text):
    field = {i: int(c) for i, c in enumerate(text) if c != "-"}
    require(len(text) == len(graph) and set(range(len(graph))) - field.keys() == {6, 11, 20, 21},
            "exterior")
    require(all(field[x] != field[y] for x, y in EDGES if x in field and y in field), "outside")
    for (x, y), (a, b, c), (i, j, k) in CELLS:
        require(graph[x] == {y, a, b, i, k} and graph[y] == {x, a, c, i, j},
                "complete neighbour lists")
        rim = [a, k, b, i, c, j]
        require(all(v in graph[rim[t-1]] and field[v] % 2 == t % 2 for t, v in enumerate(rim)),
                "alternating rim")
    return field


def positions(field, side):
    out = []
    for cell in CELLS:
        x, y, z = (field[v] for v in cell[1+side])
        out.append({i for i, u in [(0, y), (2, z)] if u == x})
    return out


def flip(g, p, source):
    same, todo = {source}, [source]
    while todo:
        for i in g[todo.pop()]:
            if i in p and i not in same and p[i] % 2 == p[source] % 2:
                same.add(i)
                todo.append(i)
    return {i: t ^ (2 if i in same else 0) for i, t in p.items()}


def blocked(g):
    p = extract(g, "101012-1232-03010312--")
    # These paths stay in the even palette. Their parities persist
    # for every choice of the second bit compatible with the exterior.
    for path in [[3, 10, 16, 5], [1, 8, 14, 19, 12]]:
        require(all(p[x] % 2 == 0 for x in path) and
                all(x in g[y] for x, y in zip(path, path[1:])), "parity path")
    require(positions(p, 0) == [{0}, set()] and positions(flip(g, p, 3), 0) == [set(), {0, 2}],
            "separate witnesses")
    require(all(positions(p, 1)), "other palette")
    # 3 and 5 must differ, 1 and 12 must agree. Each of the two
    # comparisons would force one of 3 and 5 to agree with 1.
    for a in range(2):
        for b in range(2):
            c, d = 1-a, b
            require(not ((a == b or a == c) and (c == d or c == b)), "no joint choice")
    print("Both openings individually feasible, fixed palettes incompatible")


def solved(g):
    p = extract(g, "101010-3202-21313210--")
    p = flip(g, flip(g, p, 4), 18)
    require(positions(p, 0) == [{0, 2}, {2}] and positions(p, 1) == [{2}, {0}],
            "disagreement")
    q = flip(g, p, 18)
    require([i for i in q if p[i] != q[i]] == [18], "isolated opposite corner")
    require(all(2 in row for s in range(2) for row in positions(q, s)), "agreement")
    for (x, y), (a, _, _), (i, _, _) in CELLS:
        q[x], q[y] = q[i] ^ 2, q[a] ^ 2
    require(all(q[x] in range(4) for x in range(len(g))) and
            all(q[x] != q[y] for x, y in EDGES), "complete witness")
    print("A single component flip reconciles both openings.", "".join(str(q[i]) for i in range(len(g))))


if __name__ == "__main__":
    graph = sphere(22, sorted(EDGES))
    blocked(graph)
    solved(graph)
