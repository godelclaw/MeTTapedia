"""Reconstruct every edge of a fan after exchanging the initial run.

A free Boolean at each later side specifies 2 or 3 before the exchange.
The first 3 ends the run. The decision to switch a real component is
proved separately for all lengths in Lean.
"""
from argparse import ArgumentParser
from pathlib import Path
from struct import iter_unpack, unpack_from
import subprocess

from circuit import AND, FALSE, LEFT, NOT, RIGHT, TRUE, Terms
from readback import require
from replay import produce, rejected, verify

OR, IMPL = 11, 12


def make(base, folder, n):
    t = Terms(base, capacity=7)
    t.intern[NOT, FALSE, FALSE] = TRUE
    require(4 <= n <= 56 and n % 4 == 0, "groups of four")
    wires = list(t.inputs.values())[:n-1]
    require(len(wires) == n-1, "input count")
    (folder / "wires").write_text(f"{n}\n" + " ".join(map(str, wires)) + "\n")

    def con(a, b):
        return t.define(AND, a, b)

    def dis(a, b):
        return t.define(OR, a, b)

    def apart(a, b):
        return dis(*(con(dis(x, y), t.neg(con(x, y))) for x, y in zip(a, b, strict=True)))

    def edges(*pairs):
        acc = apart(*pairs[0])
        for pair in pairs[1:]:
            acc = con(acc, apart(*pair))
        return acc

    lo, hi = FALSE, TRUE
    l, h, first, m = (lo, lo), (lo, hi), (hi, lo), (hi, hi)
    r, a, left, run = l, m, l, hi
    top = edges((h, l), (h, m), (h, r), (l, m), (m, r), (l, a))
    for i, site in enumerate([lo] + wires):
        run = con(run, t.neg(site))
        x = (t.neg(run), dis(run, site))
        b = (run, t.neg(run))
        u = first if not i else l
        v = (hi, t.neg(site))
        block = edges((u, left), (u, a), (u, x), (u, v), (u, h), (v, x),
                      (v, b), (v, h), (a, x), (x, b))
        if i % 4:
            chunk = con(chunk, block)
        else:
            chunk = block
        if i % 4 == 3:
            top = con(top, chunk)
        left, a = v, b
    done = con(top, edges((left, r), (a, r)))
    yes = t.define(IMPL, TRUE, done)
    no = t.define(IMPL, TRUE, con(done, apart(a, h)))
    return t, t.dump(yes), t.dump(no)


def inspect(t, raw, n, broken):
    """Recover the fan from the challenge, checking all 10n+8 edges."""
    end, size = unpack_from("<QQ", raw, 8)
    mark = 24 + 32*size
    require(raw[:8] == b"MiMATH\0\4" and raw[24:24+len(t.base)] == t.base, "foundation")
    require(end == size-4 and raw[mark+24:] == t.meta, "signature")
    truth, false, goal = unpack_from("<QQQ", raw, mark)
    require((truth, false) == (TRUE, FALSE), "roles")
    data, names = {}, {(NOT, FALSE, FALSE): TRUE}
    for k, (v, op, x, y) in enumerate(iter_unpack("<4Q", raw[24+len(t.base):mark]), 19):
        require(k == v and max(x, y) < v, "definition order")
        data[v] = op, x, y
        names[op, x, y] = v

    def leaves(root, count):
        if count == 1:
            return [root]
        return (leaves(names[LEFT, root, root], (count+1)//2)
                + leaves(names[RIGHT, root, root], count//2))

    wires = leaves(0, 28) + leaves(1, 28)
    require(len(set(wires)) == 56 and 4 <= n <= 56 and n % 4 == 0, "inputs")

    def split(u, op=AND):
        a, x, y = data[u]
        require(a == op, "operator")
        return x, y

    def unroll(u, count):
        if count == 1:
            return [u]
        a, b = split(u)
        return unroll(a, count-1) + [b]

    def xor(u):
        a, b = split(u)
        x, y = split(b, NOT)
        parts = split(x)
        require(x == y and split(a, OR) == parts, "xor")
        return parts

    def pair(u):
        a, b = split(u, OR)
        return tuple(zip(xor(a), xor(b), strict=True))

    guard, records = split(goal, IMPL)
    require(guard == TRUE, "unconditional")
    if broken:
        records, bad = split(records)
    parts = unroll(records, n//4 + 2)
    cols = [b for x in parts[1:-1] for b in unroll(x, 4)]
    graph = unroll(parts[0], 6)
    for col in cols:
        graph += unroll(col, 10)
    graph += unroll(parts[-1], 2)
    # Give every site a distinct coordinate even for repeated colours.
    lo, hi = FALSE, TRUE
    value = {"H": (lo, hi), "L": (lo, lo), "R": (lo, lo), "M": (hi, hi), "A0": (hi, hi)}
    inside = ["L"]
    rim = ["L", "A0"]
    run = hi
    for i in range(1, n+1):
        wire = lo if i == 1 else wires[i-2]
        stop = names[NOT, wire, wire]
        run = names[AND, run, stop]
        past = names[NOT, run, run]
        value[f"X{i}"] = (past, names[OR, run, wire])
        value[f"A{i}"] = (run, past)
        value[f"U{i}"] = (hi if i == 1 else lo, lo)
        value[f"V{i}"] = (hi, stop)
        inside.extend([f"U{i}", f"V{i}"])
        rim.extend([f"X{i}", f"A{i}"])
    inside.extend(["R", "M"])
    rim.extend(["R", "M"])
    # The boundary cycle, hub wheel, and both edges to each outer interval.

    def cycle(row):
        return list(zip(row, row[1:] + row[:1], strict=True))

    expected = cycle(inside) + cycle(rim) + [("H", v) for v in inside]
    for i, v in enumerate(inside[1:-2], 1):
        expected.extend([(v, rim[i]), (v, rim[i+1])])
    expected = {tuple(sorted(v)) for v in expected}
    require(len(expected) == len(graph) == 10*n+8, "edges")

    def key(a, b):
        return tuple(sorted((a, b)))

    require(sorted(key(value[a], value[b]) for a, b in expected) ==
            sorted(key(*pair(u)) for u in graph), "edge equations")
    if broken:
        require(pair(bad) == (value[f"A{n}"], value["H"]), "extra constraint")
        values = {FALSE: 0, TRUE: 1, **{x: 1 for x in wires}}
        for v, (op, x, y) in data.items():
            if op in (LEFT, RIGHT):
                continue
            a, b = values[x], values[y]
            values[v] = {AND: a & b, OR: a | b, NOT: 1-a, IMPL: (1-a) | b}[op]
        require(values[records] == 1 and values[goal] == 0, "all free sides equal 3")


def main(um, folder):
    folder.mkdir(parents=True)
    here = Path(__file__).parent.resolve()
    subprocess.run(["make", "-s", "-f", "Makefile", "-f", here / "native.mk",
                    f"SRC={here}", f"OUT={folder}", folder / "mixed_fan",
                    "build-axioms", "check-solution", "build/four-color/independent-check"],
                   cwd=um, check=True)
    subprocess.run([um / "build-axioms", "--fragment", "bool", folder / "base.umd"],
                   check=True)
    for count in (4, 24, 56):
        out = folder / str(count)
        broken = out / "broken"
        broken.mkdir(parents=True)
        t, raw, wrong = make((folder / "base.umd").read_bytes(), out, count)
        inspect(t, raw, count, False)
        inspect(t, wrong, count, True)
        (out / "challenge.umd").write_bytes(raw)
        (broken / "challenge.umd").write_bytes(wrong)
        for flags, name in ((["--direct"], "groups"), ([], "columns")):
            path = out / (name+".ump")
            result = produce([folder / "mixed_fan", out / "challenge.umd",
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
