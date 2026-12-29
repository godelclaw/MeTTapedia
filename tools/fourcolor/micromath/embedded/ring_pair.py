"""Construct every colour on a ring with one exceptional gap.

The outer word is h x0 h x1 ... h d e. Its free slots are independent.
A pair of slots reads the incoming pin and emits a new pin. The last
three inner colours are e, the unused colour of h,d,e, and d.
"""

from argparse import ArgumentParser
from pathlib import Path
from struct import iter_unpack, unpack_from
import subprocess

from circuit import AND, FALSE, LEFT, NOT, RIGHT, TRUE, Terms
from readback import require
from replay import produce, rejected, verify

OR, IMPL = 11, 12


def make(base, folder, count):
    t = Terms(base, capacity=7)
    wires = list(t.inputs.values())[:6 + count*2]
    h, e, d, *free = zip(wires[::2], wires[1::2], strict=True)
    (folder / "wires").write_text(f"{count}\n" + " ".join(map(str, wires)) + "\n")

    def con(a, b):
        return t.define(AND, a, b)

    def dis(a, b):
        return t.define(OR, a, b)

    def add(a, b):
        return tuple(con(dis(i, j), t.neg(con(i, j))) for i, j in zip(a, b, strict=True))

    def apart(a, b):
        return dis(*add(a, b))

    def pin(a):
        return con(con(apart(h, e), apart(a, h)), apart(a, e))

    def choose(s, a, b):
        return tuple(dis(con(s, i), con(t.neg(s), j)) for i, j in zip(a, b, strict=True))

    def row(left, x):
        change = con(apart(x, h), apart(x, e))
        u = choose(change, e, add(r, left))
        v = choose(change, add(r, x), left)
        between = con(con(con(apart(u, h), apart(u, x)), apart(v, x)), con(apart(u, v), apart(u, left)))
        return con(between, pin(v)), v

    r = add(h, e)
    f = add(r, d)
    records = con(con(apart(f, h), apart(f, e)), apart(f, d))
    left = d
    for i in range(0, count, 2):
        a, middle = row(left, free[i])
        b, left = row(middle, free[i+1])
        records = con(records, con(a, b))
    yes = t.define(IMPL, pin(d), records)
    no = t.define(IMPL, pin(d), con(records, apart(left, d)))
    return t, t.dump(yes), t.dump(no)


def inspect(t, raw, count, broken):
    """Read each asserted inequality from the challenge and recover the ring."""
    end, size = unpack_from("<QQ", raw, 8)
    mark = 24 + 32*size
    require(raw[:8] == b"MiMATH\0\4" and raw[24:24+len(t.base)] == t.base, "foundation")
    require(end == size-4 and raw[mark+24:] == t.meta, "signature")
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

    # Seven labels yield 21 pair inputs and 35 triple inputs.
    wires = leaves(0, 28) + leaves(1, 28)
    require(len(set(wires)) == 56 and 6+2*count <= 56, "independent inputs")
    h, e, d, *free = zip(wires[::2], wires[1::2], strict=True)

    def split(u, op=AND):
        a, x, y = data[u]
        require(a == op, "operator")
        return x, y

    def xor(u):
        a, b = split(u)
        x, y = split(b, NOT)
        parts = split(x)
        require(x == y and split(a, OR) == parts, "xor")
        return parts

    def diff(u):
        a, b = split(u, OR)
        return tuple(zip(xor(a), xor(b), strict=True))

    def pin(u):
        a, b = split(u)
        c, f = split(a)
        v = diff(b)[0]
        require(diff(c) == (h, e) and diff(f) == (v, h) and diff(b) == (v, e), "pin")
        return v

    guard, records = split(goal, IMPL)
    require(pin(guard) == d, "start")
    if broken:
        records, bad = split(records)
    pairs = []
    for _ in range(count//2):
        records, pair = split(records)
        pairs.append(split(pair))
    a, b = split(records)
    c, j = split(a)
    f = diff(b)[0]
    require(tuple(map(diff, (c, j, b))) == ((f, h), (f, e), (f, d)), "cap")
    left = d
    for i, claim in enumerate(step for pair in reversed(pairs) for step in pair):
        row, stop = split(claim)
        v = pin(stop)
        a, b = split(row)
        c, j = split(a)
        w, k = split(c)
        r, s = split(b)
        x, u = free[i], diff(w)[0]
        require(tuple(map(diff, (w, k, j, r, s))) ==
                ((u, h), (u, x), (v, x), (u, v), (u, left)), "shared incidence")
        left = v
    if broken:
        require(diff(bad) == (left, d), "wrong pin")
        # If every free site equals e, every step passes d unchanged.
        values = {i: (c >> k) & 1 for v, c in [(h, 0), (e, 1), (d, 2),
                                              *((x, 1) for x in free)] for k, i in enumerate(v)}
        for v, (op, x, y) in data.items():
            if op in (LEFT, RIGHT):
                continue
            a, b = values[x], values[y]
            values[v] = {AND: a & b, OR: a | b, NOT: 1-a, IMPL: (1-a) | b}[op]
        require(values[guard] == values[records] == 1 and values[goal] == 0, "counterexample")


def main(um, folder):
    folder.mkdir(parents=True)
    here = Path(__file__).parent.resolve()
    subprocess.run(["make", "-s", "-f", "Makefile", "-f", here / "native.mk",
                    f"SRC={here}", f"OUT={folder}", folder / "ring_pair",
                    "build-axioms", "check-solution", "build/four-color/independent-check"],
                   cwd=um, check=True)
    subprocess.run([um / "build-axioms", "--fragment", "bool", folder / "base.umd"],
                   check=True)
    for count in (2, 12):
        out = folder / str(2*count+3)
        broken = out / "broken"
        broken.mkdir(parents=True)
        t, raw, wrong = make((folder / "base.umd").read_bytes(), out, count)
        inspect(t, raw, count, False)
        inspect(t, wrong, count, True)
        (out / "challenge.umd").write_bytes(raw)
        (broken / "challenge.umd").write_bytes(wrong)
        for flags, name in ((["--direct"], "double"), ([], "single")):
            path = out / (name+".ump")
            result = produce([folder / "ring_pair", out / "challenge.umd",
                              out / "wires", path, *flags])
            checks = verify(um, out, path)
            rejected(um, broken, path)
            size = len(subprocess.check_output(["zstd", "-q", "-3", "-T1", "-c", path]))
            print(name, result, checks, size, "zstd bytes")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    for name in ("micromath", "output"):
        parser.add_argument(name, type=lambda s: Path(s).resolve())
    args = parser.parse_args()
    main(args.micromath, args.output)
