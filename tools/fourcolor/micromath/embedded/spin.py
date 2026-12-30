"""A family with a closed cycle of rim switches and a two-site escape."""

from argparse import ArgumentParser
from collections import Counter
from pathlib import Path
import re
import subprocess

from loom import component, edge, inspect, make
from port_surface import sphere
from readback import require
from replay import produce, rejected, verify

HERE = Path(__file__).parent.resolve()
LEAN = HERE.parents[3] / "lean/fourcolor-classical/MettapediaFourColor"
LIP = set(range(1, 6))


def rings(n):
    """Triangulate consecutive annuli by advances in the outer ring."""
    rules = [(2,), (2, 1), (2, 0, 1), (1, 1, 1)] + [(2, 1, 0), (1, 1, 1)]*(n+1)
    inner = list(range(1, 6))
    edges = {(0, i) for i in inner}

    def cycle(row):
        edges.update(edge(i, j) for i, j in zip(row, row[1:] + row[:1]))

    cycle(inner)
    for rule in rules:
        end = inner[-1]+1
        outer = list(range(end, end+5*sum(rule)))
        cycle(outer)
        j = -1
        require(len(inner) == 5*len(rule), "five equal sectors")
        for u, k in zip(inner, 5*rule):
            edges.update((u, outer[v % len(outer)]) for v in range(j, j+k+1))
            j += k
        require(j == len(outer)-1, "one turn")
        inner = outer
    edges.update((i, inner[-1]+1) for i in inner)
    edges.remove((1, 6))
    edges.add((7, 15))
    return edges


def turn(i, count):
    if i == 0 or i == count-1:
        return i
    start, width = (1, 1) if i < 6 else (6, 2) if i < 16 else (16, 3)
    return i + 3*width - (5*width if (i-start) % (5*width) >= 2*width else 0)


def read_graph(n):
    """Expand the orbit representatives used in the Lean theorem."""
    wires = (LEAN / "LocalPortSpinWires.lean").read_text()
    count = 92+30*n
    result = {(0, i) for i in LIP} | {(i, count-1) for i in range(count-16, count-1)}

    def panel(name, start, repeats):
        block = wires.split("def " + name + " :", 1)[1].split("[", 1)[1].split("]", 1)[0]
        for x, y in re.findall(r"\((\d+),\s*(\d+)\)", block):
            u, v = int(x)+start, int(y)+start
            for _ in range(repeats):
                result.add(edge(u, v))
                u, v = turn(u, count), turn(v, count)

    panel("core", 0, 5)
    panel("chosen", 0, 1)
    for k in range(n):
        panel("strip", 76+30*k, 5)
    require(result == rings(n), "Lean edges and annuli agree")
    return result


def fields(n):
    text = (LEAN / "LocalPortSpinPaint.lean").read_text()

    def rows(name, length):
        body = text.split("def " + name + " :", 1)[1].split("]", 1)[0]
        r = re.findall("0x([0-3]+)", body)
        require(len(r) == 4 and all(len(w) == length for w in r), "panel length")
        return r

    head, tail = rows("panel", 91), rows("repeatPanel", 30)
    steps = [tuple(map(int, a+b*n+"1")) for a, b in zip(head, tail)]
    for i in range(16):
        p = steps[i]
        steps.append(tuple(p[turn(j, len(p))] for j in range(len(p))))
    require(len(set(steps)) == 20, "period")
    return steps


def parts(p, exterior, d):
    """Equal decisions along each edge of either colour pair in direction d."""
    links = [set() for _ in p]
    for i, j in exterior:
        if p[i] ^ p[j] == d:
            links[i].add(j)
            links[j].add(i)
    left = set(range(1, len(p)))
    while left:
        group = component(links, min(left))
        left -= group
        edges = {(i, j) for i in group for j in links[i] if i < j}
        yield group, edges


def switch(p, group, d):
    return tuple(c ^ d if i in group else c for i, c in enumerate(p))


def replay(n):
    full = read_graph(n)
    rows = fields(n)
    adj = sphere(92+30*n, sorted(full))
    require(Counter(map(len, adj)) == {5: 38+10*n, 6: 36+10*n, 7: 17+10*n, 15: 1},
            "degrees")
    require(len(adj[1]) == len(adj[0]) == 5, "adjacent fives")
    for u, v in full:
        if len(adj[u]) == len(adj[v]) == 6:
            require(any(len(adj[w]) != 5 for w in adj[u] & adj[v]), "two degree-five tips")
    exterior = sorted(e for e in full if e[0] != 0)
    groups = []
    for t, p in enumerate(rows):
        require(all(p[u] != p[v] for u, v in exterior), "proper field")
        require({p[i] for i in LIP} == set(range(4)), "saturated")
        options = set()
        for d in (1, 2, 3):
            for part, bonds in parts(p, exterior, d):
                if t < 4 and bonds:
                    groups.append((part, bonds))
                if not LIP & part:
                    continue
                q = switch(p, part, d)
                require(len({q[i] for i in LIP}) == 4, "no immediate exit")
                if len(part & LIP) == 1:
                    options.add(q)
        require(options == {rows[t-1], rows[(t+1) % 20]}, "exactly the two turns")
        moved = {i for i, c in enumerate(p) if rows[(t+1) % 20][i] != c}
        require(moved & LIP == {1 + 3*t % 5}, "advance on the rim")
        require(len(moved) == (11 if t % 4 < 2 else 25+10*n), "length of the switch")
    require(sum(len(e) for _, e in groups) == 4*len(exterior), "each edge in each field")

    p = rows[0]
    for v, c in ((9, 3), (2, 1)):
        d = p[v] ^ c
        require(d and any(g == {v} for g, _ in parts(p, exterior, d)), "singleton")
        p = switch(p, {v}, d)
    p = (2,) + p[1:]
    require(all(p[u] != p[v] for u, v in full), "complete restoration")
    print(len(groups), "nontrivial parts, 20 turns, two singletons and restoration checked")
    return groups


def certify(um, folder, count, groups):
    out = folder / str(count)
    bad = out / "broken"
    bad.mkdir(parents=True)
    t, raw, wrong = make((folder / "base.umd").read_bytes(), out, count, groups)
    inspect(t, raw, count, groups, False)
    inspect(t, wrong, count, groups, True)
    (out / "challenge.umd").write_bytes(raw)
    (bad / "challenge.umd").write_bytes(wrong)
    for args, name in (([], "joined"), (["--flat"], "flat")):
        path = out / (name+".ump")
        numbers = produce([folder / "loom", out / "challenge.umd", out / "tree", path, *args])
        checks = verify(um, out, path)
        rejected(um, bad, path)
        size = len(subprocess.check_output(["zstd", "-q", "-3", "-T1", "-c", path]))
        print(count, name, numbers, checks, size, "zstd bytes")


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--proofs", nargs=2, metavar=("MICROMATH", "OUTPUT"),
                        type=lambda s: Path(s).resolve())
    args = parser.parse_args()
    if args.proofs:
        um, folder = args.proofs
        folder.mkdir(parents=True)
        subprocess.run(["make", "-s", "-f", "Makefile", "-f", HERE / "native.mk",
                        f"SRC={HERE}", f"OUT={folder}", folder / "loom",
                        "build-axioms", "check-solution", "build/four-color/independent-check"],
                       cwd=um, check=True)
        subprocess.run([um / "build-axioms", "--fragment", "bool", folder / "base.umd"],
                       check=True)
    for n in range(5):
        groups = replay(n)
        if args.proofs and n in (0, 4):
            certify(um, folder, 92+30*n, groups)


if __name__ == "__main__":
    main()
