"""Turn an exchange both ways on a punctured 52-vertex cubic map.

The two original fields do not suffice pointwise. Recolour whole
connected components, place the two changed colours and use the
boundary equalities to put back the missing centres.
"""

import networkx as nx

from phase_layer_pivot import BOTTOM, P, Q, TOP, Z, check, check_geometry, ones, read, status


def piece(h, p, i):
    same = [j for j in h if (p[j] ^ p[i]) & 1 == 0]
    return nx.node_connected_component(h.subgraph(same), i)


def proper(h, p):
    check(set(h) == set(p) and set(p.values()) <= set(range(4)))
    check(all(p[i] != p[j] for i, j in h.edges()))


def align(h, p, i, j):
    if p[i] == p[j]:
        return
    region = piece(h, p, i)
    check(j not in region and p[i] ^ p[j] == 2)
    for vertex in region:
        p[vertex] ^= 2
    proper(h, p)


def close(d, h, field):
    for (i, j), (u, v) in (((0, 2), (3, 5)), ((0, 4), (1, 3))):
        pairs = [(Z[i], Z[j]), (Z[u], Z[v])]
        if any(field[x] != field[y] and y in piece(h, field, x) for x, y in pairs):
            continue
        p = dict(field)
        for x, y in pairs:
            align(h, p, x, y)
        check(all(p[x] == p[y] for x, y in pairs))
        top, bottom = (i, u) if j == 2 else (u, i)
        p[TOP], p[BOTTOM] = p[Z[top]] ^ 2, p[Z[bottom]] ^ 2
        proper(d, p)
        return "".join(str(p[i]) for i in range(len(d)))
    raise AssertionError("no compatible pair")


def bend(d, h, ring, t, last):
    x, y = 2, 5
    k, s, u, m, o, w = ring
    for hub, row in ((x, (*ring, y)), (k, (x, y, t, last, s))):
        check(hub not in Z and set(h[hub]) == set(row))
        check(all(h.has_edge(row[i-1], j) for i, j in enumerate(row)))
    p, q = read(P, h), read(Q, h)
    if p[k] % 2 == 0:
        p, q = q, p
    a = p[x] % 2
    check((q[x] % 2, p[y] % 2, q[y] % 2) == (1-a, 1-a, a))
    check(ones(h, p) ^ ones(h, q) == {x, y})
    check(status(h, ones(h, p)) == ("left", "right")[a])
    check(status(h, ones(h, q)) == ("right", "left")[a])

    def triple(bit):
        return [Z[(3*bit + 2*i) % 6] for i in range(3)]

    for field, arms, corners in ((q, (s, m, w), triple(a)), (p, (k, u, o), triple(1-a))):
        sites = [piece(h, field, j) for j in arms]
        check(all(len(region.intersection(corners)) == 1 for region in sites))
        check(all(sites[i].isdisjoint(sites[i-1]) for i in range(3)))

    align(h, p, u, y)
    align(h, p, o, y)
    align(h, q, s, t)
    field = {i: q[i] if p[i] % 2 == a else p[i] for i in h}
    field[x], field[k] = p[k], q[s] ^ 2
    proper(h, field)
    check(ones(h, field) ^ ones(h, p) == {x, k})
    check(ones(h, field) ^ ones(h, q) == {y, k})

    corners = triple(1-a)
    changed = [j for j in corners if j in piece(h, p, k)]
    check(len(changed) == 1)
    for j in corners:
        arm = k if j in changed else u
        check(field[j] ^ q[j] == p[arm] ^ q[arm])
    offers = [field[corners[0]] == field[j] for j in corners[1:]]
    where = corners.index(changed[0])
    check(offers == [where in (0, 1), where in (0, 2)])
    print("pentagon", k, "exceptional terminal", Z.index(changed[0]),
          "complete dual colouring", close(d, h, field))


def main():
    d, h = check_geometry()
    bend(d, h, (1, 0, 7, 11, 12, 9), 4, 3)
    bend(d, h, (9, 12, 11, 7, 0, 1), 10, 19)


if __name__ == "__main__":
    main()
