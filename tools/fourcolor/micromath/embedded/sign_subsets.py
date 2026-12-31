"""Two obstructions for the signed subset problem, with a successful reconstruction."""

from collections import Counter
from itertools import permutations, product

from four_port import chart, dual, edge, nx
from phase_overlap import ROWS


def check(ok, label):
    if not ok:
        raise ValueError(label)


def relaxed():
    """A space satisfying the edge equations without actual graph incidence."""
    def forms(a, b, c, d, e):
        return tuple(v % 3 for v in (-b, -c, -a, d, -e, c+d, e-a, a-d, -b-d-e,
                                      a+b-d, -a+b+c, a-c+d+e))

    contacts = {(0, 2), (0, 4), (0, 11), (1, 2), (1, 6), (1, 8), (2, 10),
                (3, 6), (3, 8), (3, 9), (4, 7), (4, 10), (5, 7), (5, 8),
                (5, 9), (6, 10), (7, 11), (9, 11)}
    g = nx.Graph(sorted(contacts))
    check(nx.is_connected(g) and set(g) == set(range(12)) and
          all(g.degree[v] == 3 for v in g), "connected cubic")
    check(not nx.check_planarity(g)[0], "scope of the example")
    exposed = set()
    counts = Counter()
    for choice in product(range(3), repeat=5):
        row = forms(*choice)
        holes = tuple(i for i, t in enumerate(row) if not t)
        counts[len(holes)] += 1
        check(len(holes) >= 2, "fewer than two holes")
        if holes in contacts:
            check((row.count(1)-row.count(2)) % 4 == 0, "phase")
            exposed.add(holes)
    check(exposed == contacts, "edge supply")
    witness = forms(1, 0, 0, 2, 2)
    check(witness[:2] == (0, 0) and all(witness[2:]) and {0, 1} <= set(g[2]),
          "two holes share a neighbour")
    print("relaxation", len(exposed), "edges, zero counts", dict(sorted(counts.items())))


# Ternary edge labels in increasing lexicographic order on unordered edges.
# Each row gives the start on an edge, an actual destination, and the junctions.
CASES = (
    ((28, 34),
     "021211010022200212112001122022010100120120011201002220120012002112012110121021020",
     "021211010022200212112010210022110100202211011221001202211122001110022010021022210",
     (14, 23, 33, 51)),
    ((17, 31),
     "102022121100100121220002201010100121202201211002210000211120210210120221202102101",
     "102021212200011022010021100012012121202201211012210020011120210210120221202102101",
     (9, 12, 14, 16)),
)


def local_search(stars, tips, f, budget):
    """Exhaust rooted updates with at most budget nonzero constant stars.

    On either tip the increment must be a permutation. Away from the tips,
    an increment that works is a translate of the old star or a constant.
    On a known nonzero edge these two possibilities have unique offsets.
    Components not reached from the tips can be set to zero.
    """
    def extend(data, seen, left):
        todo = next(((u, i) for u, row in enumerate(stars) if u not in seen
                     for i in row if data.get(i, 0)), None)
        if todo is None:
            return tuple(data.get(i, 0) for i in range(len(f)))
        v, entry = todo
        for constant in range(1 + int(left > 0)):
            new = data.copy()
            for i in stars[v]:
                value = (data[entry] + (0 if constant else f[i] - f[entry])) % 3
                if new.setdefault(i, value) != value:
                    break
            else:
                found = extend(new, seen | {v}, left-constant)
                if found is not None:
                    return found
        return None

    for a, b in product(permutations(range(3)), repeat=2):
        data = dict(zip(stars[tips[0]], a, strict=True))
        if all(data.setdefault(i, x) == x for i, x in zip(stars[tips[1]], b, strict=True)):
            found = extend(data, set(tips), budget)
            if found is not None:
                return found
    return None


def replay():
    g = dual(ROWS)
    edges = sorted(edge(*e) for e in g.edges)
    planar, order = nx.check_planarity(g)
    check(planar and len(g) == 54, "sphere")
    order.check_structure()
    rim = [28, 34, 31, 17, 16]
    check(order.traverse_face(*rim[:2]) == rim or
          order.traverse_face(rim[1], rim[0]) == [rim[1], rim[0], *rim[:1:-1]], "pentagon")
    stars = [tuple(edges.index(edge(v, w)) for w in order.neighbors_cw_order(v))
             for v in range(len(g))]
    faces = []
    visited = set()
    for d in order.edges:
        if d not in visited:
            faces.append(order.traverse_face(*d, visited))
    check(len(faces) == len(edges)-len(stars)+2, "Euler")

    def read(w):
        check(len(w) == len(edges) and set(w) == {0, 1, 2}, "ternary alphabet")
        check(all((w[i]+w[j]+w[k]) % 3 == 0 for i, j, k in stars), "balance")
        z = [(w[j]-w[i]) % 3 for i, j, k in stars]
        check(all(sum(z[i] for i in face) % 3 == 0 for face in faces), "face law")
        return z

    for t, (tips, raw, target, branches) in enumerate(CASES):
        check(tips == edge(*rim[2*t:2*t+2]), "disjoint edges")
        chart(g, tips, [5, 5+t])
        f, k = tuple(map(int, raw)), tuple(map(int, target))
        x, dest = read(f), read(k)
        i, j = tips
        check([v for v, a in enumerate(x) if not a] == [i, j], "exposed pair")
        check(all(dest) and dest[i] == dest[j], "successful update")
        # Orient both input and output to give +1 at the two final tips.
        if dest[i] == 2:
            f, k = tuple(-a % 3 for a in f), tuple(-a % 3 for a in k)
            x, dest = read(f), read(k)
        y = [(b-a) % 3 for a, b in zip(f, k, strict=True)]
        u = read(y)
        check(all(not a or b in (0, a) for a, b in zip(x, u, strict=True)), "pivot")
        junctions = tuple(v for v, row in enumerate(stars) if not u[v] and y[row[0]])
        check(junctions == branches, "junctions")
        selected = {v for v, a in enumerate(x) if a and a != dest[v]}
        check(len(selected) % 2, "odd")
        for a in faces:
            check((sum(x[v] for v in a if v in selected)+a.count(i)+a.count(j)) % 3 == 0,
                  "face target")
        check(local_search(stars, tips, f, 3) is None, "three junctions suffice")
        witness = local_search(stars, tips, f, 4)
        check(witness is not None, "positive search control")
        check(all(read([(a+b) % 3 for a, b in zip(f, witness, strict=True)])), "control colour")
        print(tips, "minimum junctions", len(junctions), "odd subset size", len(selected))


if __name__ == "__main__":
    relaxed()
    replay()
