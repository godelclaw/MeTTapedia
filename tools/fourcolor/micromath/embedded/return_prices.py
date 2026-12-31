"""Audit the cost of overlap on two openings at a pentagon.

With z a complete Tait colouring, normalize the mark to binary 11.
w is the bitwise difference with the opened field. Each alternating
circuit can add a different constant to w. Thus the cheapest overlap
on that circuit is the least of the four frequencies. Enumerate the
shifts separately to test the stronger connectedness restriction.
"""

from itertools import permutations, product

from four_port import chart, dual, edge, nx
from port_pressure import opening, proper, stars
from sign_subsets import CASES, ROWS, check


def mask(bits):
    return sum(1 << i for i, yes in enumerate(bits) if yes)


def components(nbr, todo):
    count = 0
    while todo:
        count += 1
        queue = todo & -todo
        while queue:
            s = queue & -queue
            todo ^= s
            queue = (queue | nbr[s.bit_length()-1]) & todo
    return count


def prices(g, tips, raw, edges, solutions):
    mark = edges.index(tips)
    f = opening(g, edges, tips, [(int(c)-int(raw[mark])) % 3 for c in raw])
    base = [0 if e == tips else 3-f[e] if f[e] else 3 for e in edges]
    cycle = nx.Graph(e for e in edges if f[e])
    check(set(cycle) == set(g)-set(tips) and all(cycle.degree[v] == 2 for v in cycle),
          "circuit cover")
    indices = [[i for i, (x, y) in enumerate(edges) if x in part and f[(x, y)]]
               for part in nx.connected_components(cycle)]
    group = [sum(1 << i for i in ring) for ring in indices]
    rows = stars(g, edges)
    inc = [sum(1 << i for i in row) for row in rows]
    nbr = [(inc[u] | inc[v]) ^ (1 << i) for i, (u, v) in enumerate(edges)]

    def changes(code, bit):
        return sum(m for m, k in zip(group, code, strict=True) if k & bit)

    shifts = [(changes(code, 1), changes(code, 2))
              for code in product(range(4), repeat=len(indices))]
    optimum = {}
    direct = []
    for solution in solutions:
        for palette in permutations((1, 2, 3)):
            if palette[solution[mark]] != 3:
                continue
            z = tuple(palette[c] for c in solution)
            w = tuple(c ^ b for c, b in zip(z, base, strict=True))
            check(w[mark] == 3 and all(w[i] != 3 for i, v in enumerate(base) if v == 3),
                  "mark and gaps")
            check(all(w[i] ^ w[j] ^ w[k] == 0 for i, j, k in rows), "even at every vertex")
            low = sum(min(sum(w[i] == c for i in ring) for c in range(4)) for ring in indices)
            direct.append(w.count(3)-1)
            a, b = [mask(v & bit for v in w) for bit in (1, 2)]
            least = len(edges)
            for x, y in shifts:
                d, u = a ^ x, b ^ y
                shared = (d & u).bit_count()-1
                least = min(least, shared)
                count = components(nbr, d) + components(nbr, u)
                for key in ("any", "two") if count == 2 else ("any",):
                    witness = (shared, count, (d | u).bit_count(), d, u, z)
                    optimum[key] = min(witness, optimum.get(key, witness))
            check(least == low, "minimum from four frequencies")
    check(len(direct) == 2*len(solutions) and min(direct) == 4, "direct extra overlap")
    print(tips, "least extra overlap without the final circuit shifts", min(direct))
    for key in ("any", "two"):
        shared, count, length, d, u, z = optimum[key]
        check(all((r & d).bit_count() % 2 == (r & u).bit_count() % 2 == 0 for r in inc),
              "two even subgraphs")
        check((d & u) >> mark & 1, "both cross")
        delta = [((d >> i) & 1) + 2*((u >> i) & 1) for i in range(len(edges))]
        check(all(delta[i] != 3 for i, v in enumerate(base) if v == 3), "admissible overlap")
        paint = [v ^ t for v, t in zip(base, delta, strict=True)]
        check(all(paint[i] == z[i] for i, v in enumerate(base) if v == 3), "same gap colours")
        check(all(len({paint[i] ^ z[i] for i in ring}) == 1 for ring in indices), "one shift")
        check(all({z[i] for i in r} == {1, 2, 3} for r in rows), "finished")
        print(tips, key, "extra overlap", shared, "cycles", count, "size", length,
              "edge masks", hex(d), hex(u), "solution", "".join(map(str, z)))
    return {k: v[:3] for k, v in optimum.items()}


def replay():
    g = dual(ROWS)
    edges = sorted(edge(*e) for e in g.edges)
    solutions = list(proper(g, edges))
    check(len(solutions) == 951, "global colour orbits")
    expected = [{"any": (1, 2, 40), "two": (1, 2, 40)},
                {"any": (1, 3, 52), "two": (2, 2, 55)}]
    for i, (tips, raw, _, _) in enumerate(CASES):
        chart(g, tips, [5, 5+i])
        check(prices(g, tips, raw, edges, solutions) == expected[i], "overlap prices")


if __name__ == "__main__":
    replay()
