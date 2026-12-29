"""One opposite-pair rule for a six-step circuit of binary fields.

The statement tests all assignments on the actual exterior. It requires
proper consecutive pairs and concludes a zero boundary sum. The two
proofs share a statement and use the same cancellation on interior edges.
"""

from argparse import ArgumentParser
from collections import Counter
from itertools import combinations
from pathlib import Path
from struct import iter_unpack, unpack_from
import subprocess

from circuit import AND, FALSE, LEFT, NOT, RIGHT, TRUE, Terms
from forest_frames import CENTER, EDGES, RIM, START
from port_surface import sphere
from readback import require
from replay import produce, rejected, verify

OR, IMPL = 11, 12
SITES = sorted(set(range(28)) - CENTER)
EDGES_OUT = [e for e in EDGES if not set(e) & CENTER]
FACES = [t for t in combinations(SITES, 3) if all(e in EDGES_OUT for e in combinations(t, 2))]
LONG = ("010001", "011011", "010010", "000101", "010011", "010101")
# Bit i is the value at vertex i. Two erased vertices carry no constraint.
RETURN = (187971970, 223761618, 194818722, 154491074, 223745426, 161321698)


def pairs(t):
    return [tuple(sorted(e)) for e in zip(t, t[1:] + t[:1], strict=True)]


def geometry():
    g = sphere(28, EDGES)
    require(g[0] == {3, *RIM[:4]} and g[3] == {0, 2, *RIM[3:]}, "patch")
    inc = Counter(e for t in FACES for e in pairs(t))
    require(len(FACES) == 44 and len(EDGES_OUT) == 69, "triangulated disk")
    require(inc == {e: 2 - (e in pairs(RIM)) for e in EDGES_OUT}, "boundary chain")


def make(base, folder):
    t = Terms(base, capacity=10)
    wires = list(t.inputs.values())
    bits = {v: wires[6*i:6*i+6] for i, v in enumerate(SITES)}

    def con(x, y):
        return t.define(AND, x, y)

    def dis(x, y):
        return t.define(OR, x, y)

    def plus(x, y):
        return con(dis(x, y), t.neg(con(x, y)))

    def compare(i):
        u = bits[i]
        a, b, c = [plus(u[j], u[j+3]) for j in range(3)]
        return plus(a, b), plus(b, c)

    def tag(edge):
        (a, b), (c, d) = map(compare, edge)
        return con(plus(a, c), dis(con(t.neg(a), b), con(a, d)))

    def good(edge):
        diff = list(map(plus, *map(bits.get, edge)))
        q = list(map(dis, diff, diff[1:]+diff[:1]))
        g = q[0]
        for v in q[1:]:
            g = con(g, v)
        return g

    guard = TRUE
    with (folder / "wires").open("w") as f:
        print(len(FACES), file=f)
        for tri in FACES:
            print(*(i for v in tri for i in bits[v]), file=f)
            a, b, c = pairs(tri)
            guard = con(guard, con(con(good(a), good(b)), good(c)))

    # Boundary edges in order of appearance, independent of the eliminator.
    boundary = [e for tri in FACES for e in pairs(tri) if e in pairs(RIM)]
    goals = []
    for omit in (None, (1, 2)):
        acc = FALSE
        for edge in boundary:
            if edge != omit:
                acc = plus(acc, tag(edge))
        goals.append(t.define(IMPL, guard, t.neg(acc)))
    return t, [t.dump(goal) for goal in goals]


def inspect(t, raw, omitted):
    """Parse the snapshot without using the generator's wire numbers or goal."""
    end, size = unpack_from("<QQ", raw, 8)
    mark = 24 + 32*size
    require(raw[:8] == b"MiMATH\0\4" and raw[24:24+len(t.base)] == t.base, "foundation")
    require(end == size-4, "signature")
    truth, false, goal = unpack_from("<QQQ", raw, mark)
    require((truth, false) == (TRUE, FALSE), "roles")
    data, names = {}, {}
    for k, (v, op, x, y) in enumerate(iter_unpack("<4Q", raw[24+len(t.base):mark]), 19):
        require(k == v and max(x, y) < v, "definition order")
        data[v] = op, x, y
        names[op, x, y] = v

    def leaves(root, n):
        if n == 1:
            return [root]
        return (leaves(names[LEFT, root, root], (n+1)//2)
                + leaves(names[RIGHT, root, root], n//2))

    inputs = leaves(0, 83) + leaves(1, 82)
    require(len(set(inputs)) == len(inputs), "independent inputs")
    rows = {v: inputs[6*i:6*i+6] for i, v in enumerate(SITES)}

    def split(u, op):
        a, x, y = data[u]
        require(a == op, "operator")
        return x, y

    def neg(u):
        x, y = split(u, NOT)
        require(x == y, "negation")
        return x

    def add(u):
        a, b = split(u, AND)
        pair = split(a, OR)
        require(pair == split(neg(b), AND), "xor")
        return pair

    def unpack(u, n, op):
        result = []
        for _ in range(n):
            u, v = op(u)
            result.append(v)
        return u, result[::-1]

    def edge_test(x, y, gate):
        head, rest = unpack(gate, 5, lambda u: split(u, AND))
        diff = [(a, b) for a, b in zip(rows[x], rows[y], strict=True)]
        for i, u in enumerate([head, *rest]):
            a, b = split(u, OR)
            require((add(a), add(b)) == (diff[i], diff[(i+1) % 6]), "cyclic neighbours")

    def label(v, x, y):
        a, b = add(x)
        b1, c = add(y)
        require(b == b1 and list(map(add, (a, b, c))) ==
                list(zip(rows[v][:3], rows[v][3:], strict=True)), "opposites")

    def tag(i, j, gate):
        f, g = split(gate, AND)
        x, u = add(f)
        l, r = split(g, OR)
        a, y = split(l, AND)
        b, v = split(r, AND)
        require(neg(a) == b == x, "read the side with first bit zero")
        label(i, x, y)
        label(j, u, v)

    guard, conclusion = split(goal, IMPL)
    front, faces = unpack(guard, 44, lambda u: split(u, AND))
    require(front == TRUE, "guard identity")
    for tri, face in zip(FACES, faces, strict=True):
        u, c = split(face, AND)
        a, b = split(u, AND)
        for (x, y), gate in zip(pairs(tri), (a, b, c), strict=True):
            edge_test(x, y, gate)
    boundary = [e for tri in FACES for e in pairs(tri) if e in pairs(RIM) and e != omitted]
    front, values = unpack(neg(conclusion), len(boundary), add)
    require(front == FALSE, "parity identity")
    for (x, y), gate in zip(boundary, values, strict=True):
        tag(x, y, gate)


def examples():
    """Check the forbidden detour, a repeated short circuit and a lost edge."""
    def test(b, edges):
        def label(v):
            a, c, d = (b[v][i] ^ b[v][i+3] for i in range(3))
            return a ^ c, c ^ d

        total = 0
        for i, j in edges:
            (a, x), (c, y) = label(i), label(j)
            if a != c:
                total ^= y if a else x
        return total

    def check(b):
        for u, v in EDGES_OUT:
            for i in range(6):
                require((b[u][i-1], b[u][i]) != (b[v][i-1], b[v][i]), "adjacent tests")
        require(test(b, pairs(RIM)) == 0, "even total")

    long = {v: tuple(int(w[i]) for w in LONG) for i, v in enumerate(RIM)}
    require(test(long, pairs(RIM)) == 1, "long circuit forbidden")
    loop = {v: tuple((x >> v) & 1 for x in RETURN) for v in SITES}
    check(loop)
    words = tuple("".join(str(loop[v][j]) for v in RIM) for j in range(6))
    require(words == (LONG[0], LONG[1], LONG[5])*2, "short circuit twice")
    require(all(any(loop[u][i] ^ loop[v][i] ^ loop[u][i+3] ^ loop[v][i+3]
                    for u, v in EDGES_OUT) for i in range(3)), "genuine changes")
    axes = (1, 2, 1, 2, 3, 2)
    counter = {v: tuple(int(START[v] not in (0, a)) ^ int(i == 2)
                        for i, a in enumerate(axes)) for v in SITES}
    check(counter)
    require(test(counter, [e for e in pairs(RIM) if e != (1, 2)]) == 1, "omitted edge")


def main(um, folder):
    geometry()
    examples()
    folder.mkdir(parents=True)
    here = Path(__file__).parent.resolve()
    subprocess.run(["make", "-s", "-f", "Makefile", "-f", here / "native.mk",
                    f"SRC={here}", f"OUT={folder}", folder / "six_column",
                    "build-axioms", "check-solution", "build/four-color/independent-check"],
                   cwd=um, check=True)
    subprocess.run([um / "build-axioms", "--fragment", "bool", folder / "base.umd"],
                   check=True)
    t, (raw, wrong) = make((folder / "base.umd").read_bytes(), folder)
    inspect(t, raw, None)
    inspect(t, wrong, (1, 2))
    broken = folder / "broken"
    broken.mkdir()
    (broken / "challenge.umd").write_bytes(wrong)
    (folder / "challenge.umd").write_bytes(raw)
    for flags, name in ((["--direct"], "direct"), ([], "opposite")):
        path = folder / (name+".ump")
        result = produce([folder / "six_column", folder / "challenge.umd",
                          folder / "wires", path, *flags])
        checks = verify(um, folder, path)
        rejected(um, broken, path)
        size = len(subprocess.check_output(["zstd", "-q", "-3", "-T1", "-c", path]))
        print(name, result, checks, size, "zstd bytes")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    for name in ("micromath", "output"):
        parser.add_argument(name, type=lambda s: Path(s).resolve())
    args = parser.parse_args()
    main(args.micromath, args.output)
