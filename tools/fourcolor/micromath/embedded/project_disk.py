"""Project checked Kempe choices along a boundary triangle, then export.

The source of the decisions is the larger disk's UMFLIP1 proof. The
smaller graph comes from the catalogue. Both Micromath checkers recheck
the resulting module. No source proof for the smaller disk is read.
"""

import hashlib
import json
import runpy
import subprocess as sp
import tempfile
from argparse import ArgumentParser
from functools import lru_cache
from pathlib import Path

from hinge_disks import CHARTS, align
from hinge_disks import read as read_disks

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def edge(a, b):
    return tuple(sorted((a, b)))


def shift(x, i):
    return x[i:] + x[:i]


def order(g):
    return list(dict.fromkeys([0] + g["ring"] + list(range(g["vertices"]))))


def valid(g, cs, contract):
    marked = set(g["contract"]) if contract else set()
    return all((cs[a] == cs[b]) == ((a, b) in marked) for a, b in g["edges"])


def colourings(g, contract):
    # First-appearance symmetry breaking in exporter order, up to 24 permutations.
    n = g["vertices"]
    m = set(g["contract"]) if contract else set()
    adj = [[] for _ in range(n)]
    for x, y in g["edges"]:
        adj[x].append((y, (x, y) in m))
        adj[y].append((x, (x, y) in m))
    seq = order(g)
    pos = {x: i for i, x in enumerate(seq)}
    earlier = [[(y, mark) for y, mark in adj[x] if pos[y] < pos[x]] for x in range(n)]
    cs = [-1] * n

    def dfs(i, k):
        if i == n:
            yield tuple(cs)
            return
        x = seq[i]
        active = (1 << min(4, k + 1)) - 1
        for y, eq in earlier[x]:
            bit = 1 << cs[y]
            active &= bit if eq else ~bit
        while active:
            bit = active & -active
            active -= bit
            cs[x] = bit.bit_length() - 1
            yield from dfs(i + 1, max(k, cs[x] + 1))

    yield from dfs(0, 0)


def canonical(s):
    m = {}
    w = "".join(str(m.setdefault(c, len(m))) for c in s)
    for c in range(4):
        m.setdefault(c, len(m))
    return w, tuple(m[c] ^ m[0] for c in range(4))


def word(g, c):
    return canonical(c[i] for i in g["ring"])[0]


def trace(w):
    x = tuple(map(int, w))
    return tuple(i ^ j for i, j in zip(x, shift(x, 1)))


@lru_cache(None)
def matchings(n):
    if n == 0:
        return ((),)
    return tuple(
        ((0, i),)
        + tuple((a + 1, b + 1) for a, b in l)
        + tuple((a + i + 1, b + i + 1) for a, b in r)
        for i in range(1, n, 2)
        for l in matchings(i - 1)
        for r in matchings(n - 1 - i)
    )


def agrees(mask, m):
    return all(((mask >> a) ^ (mask >> b)) & 1 == 0 for a, b in m)


@lru_cache(None)
def covers(n, mask):
    return sum(1 << j for j, m in enumerate(matchings(n)) if agrees(mask, m))


def allbits(n):
    return (1 << len(matchings(n))) - 1


def goodness(w, d, moves):
    n = sum(e != d for e in trace(w))
    assert n % 2 == 0 and 2 <= n <= 14 and d in (1, 2, 3)
    done = 0
    for m, p, u in moves:
        assert 0 <= m < (1 << n) and u != w
        assert transform(w, d, m, p) == u, (w, d, m, p, u, transform(w, d, m, p))
        done |= covers(n, m)
    assert done == allbits(n), (w, d, len(moves), n, done)
    return n


def flip(w, d, m):
    current = 0
    x = [0]
    for e in trace(w):
        if e != d:
            if m & 1:
                e ^= d
            m >>= 1
        current ^= e
        x.append(current)
    assert current == 0 and m == 0
    return x[:-1]


def transform(w, d, m, p):
    perm = tuple(p >> (2 * i) & 3 for i in range(4))
    assert perm[0] == 0 and sorted(perm) == [0, 1, 2, 3]
    return "".join(str(perm[t]) for t in flip(w, d, m))


def move(w, d, m):
    u, p = canonical(flip(w, d, m))
    return m, sum(c << (2 * i) for i, c in enumerate(p)), u


def read(f):
    lines = iter(f.read_text().splitlines())
    magic, width, total = next(lines).split()
    assert magic == "UMFLIP1"
    rows = {}
    roots = set()
    ranks = {}
    for _ in range(int(total)):
        w, rank, target, d, k, n = next(lines).split()
        d = int(d)
        assert w not in rows and len(w) == int(width) and 0 not in trace(w)
        assert w == canonical(map(int, w))[0]
        if int(target):
            roots.add(w)
        moves = []
        for _ in range(int(n)):
            m, p, u = next(lines).split()
            assert ranks[u] < int(rank)
            moves.append((int(m), int(p), u))
        if moves:
            assert goodness(w, d, moves) == 2 * int(k)
        else:
            assert int(rank) == int(k) == d == 0
        ranks[w] = int(rank)
        rows[w] = (d, tuple(moves))
    assert not list(lines)
    return rows, roots


class Split:
    def __init__(self, chart, lo, hi):
        _, _, (a, b, _), z, t = chart
        r = hi["ring"]
        s = [t[i] for i in lo["ring"]]
        self.indices = [r.index(i) for i in s]
        indices = {edge(x, y): i for i, (x, y) in enumerate(zip(r, shift(r, 1)))}
        self.by_edge = [
            (indices[edge(x, z)], indices[edge(z, y)])
            if (x, y) == (t[a], t[b])
            else (indices[edge(x, y)],)
            for x, y in zip(s, shift(s, 1))
        ]
        assert sorted(i for group in self.by_edge for i in group) == list(range(len(r)))
        self.checked = 0

    def project(self, W):
        return canonical(int(W[i]) for i in self.indices)

    def relation(self, W, D):
        w, sigma = self.project(W)
        d = sigma[D]
        l = trace(w)
        h = trace(W)
        assert 0 not in l
        pos = {e: k for k, e in enumerate(i for i, t in enumerate(h) if t != D)}
        ranks = []
        chord = []
        for v, group in zip(l, self.by_edge):
            active = [pos[i] for i in group if i in pos]
            if v == d:
                assert len(active) in (0, 2)
                chord.extend(active)
            else:
                assert len(active) == 1
                ranks.extend(active)
        n = len(ranks)
        assert sorted(chord + ranks) == list(range(len(pos)))
        # Every matching has one lift fixed before the choice of flip.
        for m in matchings(n):
            full = [edge(ranks[i], ranks[j]) for i, j in m]
            if chord:
                full.append(edge(*chord))
            assert tuple(sorted(full)) in matchings(len(pos))
            self.checked += 1
        return d, ranks, chord

    def lower(self, W, D, moves):
        w = self.project(W)[0]
        d, ranks, chord = self.relation(W, D)
        lower = []
        for M, _, U in moves:
            if chord and ((M >> chord[0]) ^ (M >> chord[1])) & 1:
                continue
            m = sum((M >> i & 1) << j for j, i in enumerate(ranks))
            x = move(w, d, m)
            assert x[2] == self.project(U)[0]
            if x not in lower:
                lower.append(x)
        goodness(w, d, lower)
        return d, tuple(lower)


def materialize(rows, roots, path):
    needed = set(roots)
    todo = sorted(roots)
    while todo:
        for _, _, u in rows[todo.pop()][1]:
            if u not in needed:
                needed.add(u)
                todo.append(u)
    lines = [f"UMFLIP1 {len(min(roots))} {len(needed)}"]
    processed = set()
    choices = seeds = 0
    for i, (w, (d, moves)) in enumerate(rows.items(), 1):
        if w not in needed:
            continue
        k = 0
        if d:
            k = goodness(w, d, moves) // 2
        else:
            seeds += 1
        assert all(u in processed for _, _, u in moves)
        lines.append(f"{w} {i if d else 0} {int(w in roots)} {d} {k} {len(moves)}")
        lines.extend(f"{m} {p} {u}" for m, p, u in moves)
        choices += len(moves)
        processed.add(w)
    assert processed == needed
    path.write_text("\n".join(lines) + "\n")
    assert read(path) == ({k: v for k, v in rows.items() if k in needed}, roots)
    return {
        "boundaries": len(needed),
        "seeds": seeds,
        "moves": choices,
        "sha256": digest(path),
    }


def project(disks, chart, source, path):
    small, large, _, _, t = chart
    align(disks, chart)
    lo, hi = disks[small], disks[large]
    roots = {word(lo, c) for c in colourings(lo, True)}
    bigroots = {word(hi, c) for c in colourings(hi, True)}
    split = Split(chart, lo, hi)
    parents, targets = read(source)
    assert targets <= bigroots and roots <= {split.project(x)[0] for x in bigroots}
    # Preserve complete witnesses, even when the exporter will pick a different
    # interior assignment for the very same boundary.
    direct = set()
    direct_hi = set()
    kept = bad = 0
    for y in colourings(hi, False):
        W = word(hi, y)
        direct_hi.add(W)
        x = tuple(y[j] for j in t)
        w = split.project(W)[0]
        assert w == word(lo, x) and valid(lo, x, False) == (0 not in trace(w))
        if valid(lo, x, False):
            kept += 1
            direct.add(w)
        else:
            bad += 1
    assert {W for W, (d, _) in parents.items() if not d} <= direct_hi
    # The producer may omit targets discharged by its direct colouring
    # check. Recover only those with an actual larger proper witness.
    assert bigroots - targets <= direct_hi
    omitted = bigroots - parents.keys()
    for W in sorted(omitted):
        parents[W] = (0, ())
    rows = {}
    used = 0
    for W, (D, choices) in parents.items():
        w = split.project(W)[0]
        if 0 in trace(w):
            continue
        used += 1
        if w in rows:
            continue
        if D:
            row = split.lower(W, D, choices)
            assert all(u in rows for _, _, u in row[1])
        else:
            assert w in direct
            row = (0, ())
        rows[w] = row
    stats = {
        "pair": [small, large],
        "roots": len(roots),
        "source_rows": len(parents) - len(omitted),
        "recovered_direct": len(omitted),
        "projectable_parent_rows": used,
        "unique_rows": len(rows),
        "projected_full_assignments": kept,
        "blocked_full_assignments": bad,
        "matchings_lifted": split.checked,
    }

    stats.update(materialize(rows, roots, path))
    return stats


def export(um, graph, folder):
    experiment = um / "prover/four-color/experiment"
    replay = runpy.run_path(str(experiment / "diagram-replay.py"))
    structure = runpy.run_path(str(experiment / "structure-input.py"))
    exporter = um / "build/four-color/flip-certificate"
    env = runpy.run_path(str(experiment / "bound-options.py"))["signed_environment"](
        integrated=True, native_only=True
    )
    env.update(
        UM4CT_COLLECT_TEMPORARIES="1",
        MICROMATH_PROOF_WINDOW_STEPS="32768",
        MICROMATH_PROOF_WINDOW_FACTS="16384",
    )
    spec = folder / "challenge.umd"
    witness = folder / "witness"
    data = folder / "structure"
    manifest = folder / "manifest"
    structure["write"](data, structure["witnesses"](graph))
    with tempfile.TemporaryDirectory(dir=folder) as temp:
        bundle, formula = replay["inputs"](graph, witness, Path(temp), native=True)
        lrat = folder / "lrat"
        r = sp.run(
            [
                um / "sat/cadical/build/cadical",
                "--quiet",
                "--lrat",
                "--no-binary",
                formula,
                lrat,
            ],
            stdout=sp.PIPE,
            check=False,
        )
        assert r.returncode == 20
        files = [witness, bundle, lrat, data]
        assert all(len(str(f).split()) == 1 for f in files)
        manifest.write_text(" ".join(map(str, files)) + "\n")
        sp.run(
            [exporter, "--build-exclusion-challenge", data, spec], check=True, env=env
        )
        sp.run(
            [
                exporter,
                "--batch-exclusions",
                manifest,
                folder / "proof",
                "--raw",
                "--challenge",
                spec,
                "--exclusion-fixture",
                data,
            ],
            check=True,
            env=env,
        )
        manifest.unlink()
    receipt = json.loads((folder / "proof.json").read_text())
    assert (
        receipt["admissions"] == 0
        and not (folder / "proof.fixed-assumptions").read_bytes()
    )
    proof = folder / "proof.ump"
    for cmd in (
        [um / "check-solution", spec, proof],
        [um / "build/four-color/independent-check"],
    ):
        with proof.open("rb") as f:
            p = sp.run(cmd, stdin=f, check=True, cwd=folder, stdout=sp.PIPE)
            assert b"challenge proven" in p.stdout
    return {
        "instructions": receipt["exported"],
        "challenge": digest(spec),
        "proof": digest(proof),
    }


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    for name in ("um", "larger_witness", "output"):
        parser.add_argument(name, type=lambda s: Path(s).resolve())
    parser.add_argument("--small", type=int, choices=[c[0] for c in CHARTS], default=27)
    parser.add_argument("--project-only", action="store_true")
    args = parser.parse_args()
    args.output.mkdir()
    disks = read_disks(args.um)
    chart = next(c for c in CHARTS if c[0] == args.small)
    stats = project(disks, chart, args.larger_witness, args.output / "witness")
    stats["source"] = digest(args.larger_witness)
    if not args.project_only:
        stats["export"] = export(args.um, disks[args.small], args.output)
    print(json.dumps(stats, indent=2))
