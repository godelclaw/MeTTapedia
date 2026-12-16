"""Rebase the selected proof rows and use their equation on Boolean patch choices."""

import hashlib
import struct
import subprocess as sp
from argparse import ArgumentParser
from pathlib import Path

X, Y, AND, PAIR, FST, SND, TRUE, OR, COMP, EQ = 0, 1, 3, 4, 5, 6, 8, 11, 20, 52


def nums(*a):
    return struct.pack("<" + "Q" * len(a), *a)


def enc(n):
    return bytes([n]) if n < 128 else bytes([128 + (n % 128)]) + enc(n >> 7)


def need(p):
    if not p:
        raise ValueError("unexpected proof shape")


def build(folder, tree):
    HERE = folder.parent
    folder.mkdir(exist_ok=True)
    base = (HERE / "one-universe.umd").read_bytes()
    need(
        hashlib.sha256(base).hexdigest()
        == "a99c1b33aaab2a850b14e4cf2d19762f387782ef54f4969c4376e909e4210dd0"
    )
    need(
        hashlib.sha256((HERE / "slice.log").read_bytes()).hexdigest()
        == "f8d9f578fc4fa1e2577cb645072e36f5c84639d14c349e665a719ee28e6be7be"
    )
    need(base[:24] == b"MiMATH\x00\4" + nums(133, 169))
    need(struct.unpack_from("<QQQ", base, 24 + 32 * 169) == (8, 7, 0))
    metadata = base[24 + 32 * 169 + 32 :]
    defs = list(struct.iter_unpack("<4Q", base[24 : 24 + 32 * 169]))
    name = 133
    fresh = {}

    def new(f, x, y):
        nonlocal name
        if (f, x, y) in fresh:
            return fresh[f, x, y]
        name += 1
        fresh[f, x, y] = name, len(defs)
        defs.append((name, f, x, y))
        return fresh[f, x, y]

    # Leaves are projections of the same input. A pair of pairs gives
    # the four entries X00, X01, X10, X11. The second input is the context.
    def terms(t):
        if isinstance(t, int):
            if t < 2:
                return (5 + t, 26 if t == 0 else 23, 33 if t == 0 else 28)
            u = 5 + (t - 2) // 2
            p = new(5 + (t - 2) % 2, u, u)[0]
            return (p, *new(COMP, p, Y))
        op, left, right = t
        a, b = terms(left), terms(right)
        ab, k = new(op, a[0], b[0])
        uv, j = new(op, a[1], b[1])
        return (ab, uv, (k, j, a, b))

    a = terms(tree)
    lhs, il = new(COMP, a[0], Y)
    goal, ig = new(EQ, lhs, a[1])

    def dump(d):
        return (
            b"MiMATH\0\4"
            + nums(name, len(d))
            + b"".join(nums(*row) for row in d)
            + nums(8, 7, goal, len(metadata))
            + metadata
        )

    (folder / "challenge.umd").write_bytes(dump(defs))
    # Negative control changes the context on just one side of the equation.
    bad = defs.copy()
    ix = 28 if tree == (OR, 0, 1) else a[2][2][2][3][2]
    if ix < 169:
        # For the basic test, change only a new definition in the goal.
        ix = il
    need(ix >= 169 and bad[ix][1] == COMP and bad[ix][3] == Y)
    bad[ix] = (*bad[ix][:3], X)
    (folder / "mixed.umd").write_bytes(dump(bad))
    program = bytearray(b"MiPROOF\1")
    facts = list(defs)

    def emit(op, *w):
        nonlocal name
        if op == 2:
            name += 1
            w = (name, *w)
            z = w
        elif op == 3:
            z = (w[0], X, *w)
        elif op == 4:
            z = (w[1], Y, *w)
        elif op == 5:
            z = (w[0], w[0], X, Y)
        else:
            m, x, y, t = [facts[i] for i in w]
            need((m[2], m[3]) == (x[1], y[1]) and x[2:] == y[2:])
            if op == 6:
                need((m[0], *x[2:]) == t[1:])
                z = (t[0], m[1], x[0], y[0])
            else:
                need(op == 7 and (m[1], x[0], y[0]) == t[1:])
                z = (t[0], m[0], *x[2:])
        k = len(facts)
        facts.append(z)
        program.extend(bytes([op]) + b"".join(enc(n) for n in (*w, k)))
        return k

    def at(k):
        return facts[k][0]

    imap = dict(enumerate(range(169)))
    symbols = dict(enumerate(range(134)))
    for line in (HERE / "slice.log").read_text().splitlines()[1:]:
        n, op, a0, b, c, d = map(int, line.split())
        if op == 2:
            args = symbols[b], symbols[c], symbols[d]
            if args in fresh:
                idx = fresh[args][1]
            else:
                idx = emit(op, *args)
            symbols[a0] = at(idx)
        elif op in (3, 4):
            idx = emit(op, symbols[a0], symbols[b])
        elif op == 5:
            idx = emit(op, symbols[a0])
        else:
            idx = emit(op, *(imap[i] for i in [a0, b, c, d]))
        imap[n + 712] = idx

    def row(n):
        return imap[n + 712]

    need(facts[row(13577363)] == (symbols[4957], COMP, symbols[1587], Y))
    need(facts[row(332)] == (7, 7, 0, 0))
    base_steps = len(facts) - len(defs)

    # Use the same context at both children. Work in a pair of views
    # so each branch retains all choices for a fixed exterior.
    def app(t):
        if isinstance(t[2], int):
            return t[2]
        k, j, left, right = t[2]
        l, r = app(left), app(right)
        if facts[k][1] == OR:
            law, pre, post = row(13577363), row(3599), row(22249)
        else:
            law, pre, post = 32, 14, 34
        ax, bx = left[0], right[0]
        pair = emit(2, PAIR, ax, bx)
        p = at(pair)
        p0 = emit(3, p, Y)
        p1 = emit(4, p, Y)
        al = emit(6, 3, pair, pair, emit(3, ax, bx))
        bl = emit(6, 4, pair, pair, emit(4, ax, bx))
        aa = emit(7, 1, p0, p0, al)
        bb = emit(7, 2, p0, p0, bl)
        before = emit(7, pre, aa, bb, k)
        l2 = emit(7, 33, aa, p1, l)
        r2 = emit(7, 28, bb, p1, r)
        after = emit(7, post, l2, r2, j)
        return emit(6, law, before, p1, after)

    right = app(a)
    B = a[1]
    need(facts[right] == (B, COMP, a[0], Y))
    left = emit(7, il, emit(5, a[0]), emit(5, Y), right)
    bY = emit(4, B, Y)
    fby = emit(7, 6, bY, bY, 6)
    bX = emit(3, B, Y)
    fbb = emit(6, row(332), bX, bX, fby)
    tbb = emit(7, 7, fbb, fbb, 7)
    pr = emit(3, B, B)
    refl = emit(6, 67, pr, pr, tbb)
    end = emit(7, ig, left, emit(5, B), refl)
    need(facts[end] == (8, goal, 0, 1))
    program.append(0)
    (folder / "proof.ump").write_bytes(program)
    return {
        "steps": len(facts) - len(defs),
        "shared_prefix": base_steps,
        "proof_bytes": len(program),
        "new_definitions": len(defs) - 169,
        "sha256": hashlib.sha256(program).hexdigest(),
    }


def test(folder, UM):
    import tempfile

    with tempfile.TemporaryDirectory() as work:
        for bad in (False, True):
            (Path(work) / "challenge.umd").write_bytes(
                (folder / ("mixed.umd" if bad else "challenge.umd")).read_bytes()
            )
            for cmd in (
                [UM / "check-solution", "challenge.umd", folder / "proof.ump"],
                [UM / "build/four-color/independent-check"],
            ):
                proc = sp.run(
                    cmd,
                    check=False,
                    input=(folder / "proof.ump").read_bytes(),
                    cwd=work,
                    capture_output=True,
                )
                need(
                    proc.returncode >= 0
                    and (
                        (proc.returncode > 0)
                        if bad
                        else (
                            proc.returncode == 0 and b"challenge proven" in proc.stdout
                        )
                    )
                )


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("um", type=Path)
    parser.add_argument(
        "urban", type=Path, help="599,155,587-instruction uncompressed stream"
    )
    parser.add_argument("out", type=Path)
    args = parser.parse_args()
    um = args.um.resolve()
    here = args.out.resolve()
    here.mkdir()
    with args.urban.open("rb") as f:
        digest = hashlib.sha256()
        for chunk in iter(lambda: f.read(1 << 20), b""):
            digest.update(chunk)
        need(
            digest.hexdigest()
            == "bfcde34691c7f25f0673870ecb1d3134d923b0af2a8c620693fd5cfdcad10528"
        )
    sp.run(
        [
            "c++",
            "-std=c++17",
            "-O2",
            Path(__file__).with_name("urban_slice.cpp"),
            "-o",
            here / "slice",
        ],
        check=True,
    )
    with args.urban.open("rb") as f, (here / "slice.log").open("wb") as out:
        sp.run([here / "slice"], stdin=f, stdout=out, check=True)
    sp.run(
        [um / "build-axioms", "--universes", "1", here / "one-universe.umd"], check=True
    )
    # Four projections of a pair of pairs. Context substitution distributes
    # over both branches of (p AND folded) OR (q AND crossed).
    for label, tree in [
        ("alternatives", (OR, 0, 1)),
        ("joint", (OR, (AND, 2, 3), (AND, 4, 5))),
    ]:
        folder = here / label
        stats = build(folder, tree)
        test(folder, um)
        print(label, stats, "both checkers accepted and both controls rejected")


if __name__ == "__main__":
    main()
