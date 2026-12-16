"""Recheck guarded repair lemmas from Urban's proof on separately defined disks."""

import hashlib
import struct
import subprocess as sp
from argparse import ArgumentParser
from pathlib import Path

from hinge_context import need, nums, test
from hinge_disks import CHARTS, align
from hinge_disks import read as read_disks
from project_disk import colourings

# Stock no-candidate symbol, proof instruction and, where needed, a new
# contract list. The endpoints are vertex names in the six-disk definitions.
CASES = {
    "cf011": (113664, 28683848, ()),
    "cf015": (41903, 29633106, ()),
    "cf027": (144710, 34508380, ((95743, 95747), (95743, 37809), (95743, 95744))),
    "cf029": (129755, 34938244, ()),
    "cf035": (96672, 36309166, ((95745, 95751), (95745, 95749), (37792, 95745))),
    "cf040": (71874, 37352018, ()),
}


def read(path, sha):
    raw = path.read_bytes()
    need(hashlib.sha256(raw).hexdigest() == sha)
    need(raw[:8] == b"MiMATH\0\4")
    last, n = struct.unpack_from("<QQ", raw, 8)
    end = 24 + 32 * n
    rows = list(struct.iter_unpack("<4Q", raw[24:end]))
    need(struct.unpack_from("<QQ", raw, end) == (8, 7))
    return last, rows, raw[end + 24 :]


def decode(graph, source, edges):
    """Recover vertex names following the producer's two bit-tuple paths."""

    def paths(size):
        if size == 1:
            return [()]
        return [(0, *p) for p in paths((size + 1) // 2)] + [
            (1, *p) for p in paths(size // 2)
        ]

    def bits(i):
        if i == 7:
            return ()
        cons, h, t = source[i]
        need(cons == 303 and h in (7, 8))
        return (h - 7, *bits(t))

    ring = graph["ring"]
    inside = sorted(set(range(graph["vertices"])) - set(ring))

    def vertex(i):
        pair, tag, two = source[i]
        prod, x, y = source[two]
        need(pair == prod == 4 and tag in (7, 8))
        group = ring if tag == 8 else inside
        p = paths(2 * len(group))
        return group[list(zip(p[::2], p[1::2])).index((bits(x), bits(y)))]

    result = {tuple(sorted((vertex(i), vertex(j)))) for i, j in edges}
    need(len(result) == len(edges) and result <= set(graph["edges"]))
    return result


def obstruction(disks, marks):
    """This chart sends two unequal small endpoints to two equal large ones."""
    chart = CHARTS[0]
    align(disks, chart)
    lo, hi, (a, b, c), _, route = chart
    need((lo, hi, a, b, c) == (27, 35, 5, 7, 4))
    need(marks[27] == {(1, 8), (1, 12), (1, 2)})
    need(marks[35] == {(3, 9), (3, 5), (0, 3)})
    need(
        (a, b) not in marks[lo]
        and (3, route[a]) in marks[hi]
        and (3, route[b]) in marks[hi]
    )
    # The obstruction concerns a nonempty class of contracted inputs.
    for index in (lo, hi):
        graph = dict(disks[index], contract=sorted(marks[index]))
        need(next(colourings(graph, True), None) is not None)


def build(folder, stock, host, target, edges, graph):
    last, rows, metadata = host
    need(stock[:134] == rows[:134] and len(rows) == 713 and last == 677)
    source = {}
    for s, f, x, y in stock:
        if s > max(f, x, y):
            source.setdefault(s, (f, x, y))
    base = list(rows)
    table = {(f, x, y): s for s, f, x, y in base if s > max(f, x, y)}
    mapping = {i: i for i in range(107)}

    def new(f, x, y):
        nonlocal last
        if (f, x, y) not in table:
            last += 1
            base.append((last, f, x, y))
            table[f, x, y] = last
        return table[f, x, y]

    def copy(s):
        if s not in mapping:
            mapping[s] = new(*(copy(w) for w in source[s]))
        return mapping[s]

    # Only import definitions. No stock assumption or computed truth
    # crosses the boundary between the two challenges.
    neg, call, other = source[target]
    pred, args, var = source[call]
    pair, disk_code, tail = source[args]
    tag, marked, order = source[tail]
    need((neg, call, pred, var, pair, tag) == (2, other, 41901, 1, 4, 4))
    original = copy(target)
    if edges:
        need(source[marked] == (38848, 95754, 95754))
        contracts = 7
        for a, b in reversed(edges):
            contracts = new(copy(303), new(4, copy(a), copy(b)), contracts)
        marks = new(copy(38848), contracts, contracts)
        args = new(4, copy(disk_code), new(4, marks, copy(order)))
        body = new(copy(pred), args, 1)
        goal, control = new(2, body, body), original
    else:
        goal, control = original, copy(call)
    need(goal != control)
    for filename, symbol in [("challenge.umd", goal), ("mixed.umd", control)]:
        data = (
            b"MiMATH\0\4"
            + nums(last, len(base))
            + b"".join(nums(*r) for r in base)
            + nums(8, 7, symbol)
            + metadata
        )
        (folder / filename).write_bytes(data)

    return decode(graph, source, edges)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    for name in ("um", "urban", "stock", "output"):
        parser.add_argument(name, type=lambda s: Path(s).resolve())
    args = parser.parse_args()
    base = args.um / "definitions/four-color/www/challenge.umd"
    host = read(
        base, "5d09e0b08ebd1b2378d0f4221a9f8b5cbd2e676a8ac06746f5f70df3a55d052c"
    )
    _, stock, _ = read(
        args.stock, "9f3005354cbe2c8613985e98d75944328b9dc82bb8a8143596b7e0c3734a0e41"
    )
    args.output.mkdir()
    disks = read_disks(args.um)
    marks = {}
    for name, (goal, _, edges) in CASES.items():
        folder = args.output / name
        folder.mkdir()
        n = int(name[2:])
        marks[n] = build(folder, stock, host, goal, edges, disks[n])
    obstruction(disks, marks)
    program = args.output / "slice"
    sp.run(
        [
            "c++",
            "-O3",
            "-std=c++17",
            Path(__file__).with_name("urban_slice.cpp"),
            "-o",
            program,
        ],
        check=True,
    )
    for name, (_, row, _) in CASES.items():
        folder = args.output / name
        proof = folder / "proof.ump"
        with args.urban.open("rb") as src, proof.open("wb") as dst:
            replay = sp.run(
                [program, str(row), folder / "challenge.umd"],
                stdin=src,
                stdout=dst,
                stderr=sp.PIPE,
                check=True,
            )
        test(folder, args.um)
        print(
            name, row, replay.stderr.decode().strip(), proof.stat().st_size, flush=True
        )
