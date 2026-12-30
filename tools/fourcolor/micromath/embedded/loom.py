"""One independent switch bit per connected part of the selected colour pairs.

The six patterns are ordered around the cycle of possible changes. The edge
between 4 and 12 is absent throughout the lock test. The two repairs free
one endpoint for precisely two switches and restore every edge.
"""
from argparse import ArgumentParser
from collections import Counter, deque
from itertools import combinations
from pathlib import Path
from struct import iter_unpack, unpack_from
import subprocess

from circuit import AND, FALSE, LEFT, NOT, RIGHT, TRUE, Terms
from port_surface import sphere
from readback import require
from replay import produce, rejected, verify

OR, IMPL = 11, 12
ROWS = (
    "012131303032321202130", "012132303032312102130",
    "012132323030310102132", "012132323030310101232",
    "012132303032312121030", "012131303032321212030",
)
# Cyclic neighbour orders on the starting triangulation, from plantri.
DISK = ("bcdefg,aghijc,abjkd,ackle,adlmf,aemng,afnhb,bgnopi,bhpqrj,birkc,"
        "cjrsld,dkstume,elunf,fmuohg,hnutp,hotqi,iptsr,iqskj,krqtl,lsqpou,ltonm")
SEAM = (4, 12)


def edge(i, j):
    return min(i, j), max(i, j)


def graph(m, n):
    spokes = [{ord(c)-97 for c in r} for r in DISK.split(",")]
    require(all(i in spokes[j] for i, adj in enumerate(spokes) for j in adj), "reciprocity")
    full = {edge(i, j) for i, adj in enumerate(spokes) for j in adj}
    old = list(range(21))
    for k, pole, pair in ((m, 10, [0, 2, 1, 9]), (n, 19, [13, 14, 7, 15])):
        for i, j in ((0, 2), (1, 2), (1, 3)):
            full.remove(edge(pair[i], pair[j]))
        strip = pair[:2]+list(range(len(old), len(old)+6*k))+pair[2:]
        old.extend([pair[2], pair[0], pair[1]]*(2*k))
        for i, v in enumerate(strip):
            full.add(edge(v, pole if i % 2 else 6))
            for u in strip[max(0, i-2):i]:
                full.add(edge(u, v))
    require(SEAM in full, "contact")
    return full, [tuple(int(r[i]) for i in old) for r in ROWS]


def component(parts, source):
    reached = {source}
    pending = deque([source])
    while pending:
        for i in parts[pending.popleft()]:
            if i not in reached:
                reached.add(i)
                pending.append(i)
    return reached


def normal(p):
    items = [p[v] for v in (0, 1, 2, 4)]
    require(len(set(items)) == 4, "four names")
    return tuple(items.index(c) for c in p)


def clauses(full, rows):
    """List each physical equality, retaining both pairs of a direction."""
    result = []
    for k, p in enumerate(rows):
        require({e for e in full if p[e[0]] == p[e[1]]} == {SEAM}, "unique conflict")
        targets = set()
        for d in (1, 2, 3):
            edges = {e for e in full if p[e[0]] ^ p[e[1]] == d}
            adj = [set() for _ in p]
            for i, j in edges:
                adj[i].add(j)
                adj[j].add(i)
            unseen = set(range(len(p)))
            while unseen:
                group = component(adj, min(unseen))
                unseen -= group
                q = normal(tuple(c ^ d if v in group else c for v, c in enumerate(p)))
                targets.add(rows.index(q))
                result.append((group, {e for e in edges if e[0] in group}))
        require(targets == {k, (k+1) % 6, (k-1) % 6}, "exact cycle")
    require(len(result) == 48, "six sets of eight parts")
    return result


def repair(full, rows, k, x, a, b):
    p = rows[k]
    for root, d in ((6, a), (5, b)):
        adj = [set() for _ in p]
        for i, j in full:
            if x not in (i, j) and p[i] ^ p[j] == d:
                adj[i].add(j)
                adj[j].add(i)
        part = component(adj, root)
        p = tuple(c ^ d if i in part else c for i, c in enumerate(p))
        require(all(p[i] != p[j] for i, j in full if x not in (i, j)), "proper exterior")
    require(all(p[i] != p[j] for i, j in full), "complete restoration")


def plan(group, edges, wires):
    # Repeated leaves on the same variable also include the cycle edges.
    root = min(group)
    children = {}
    seen = {root}
    pending = deque([root])
    left = set(edges)
    while pending:
        i = pending.popleft()
        children[i] = []
        for u, v in sorted(e for e in left if i in e):
            left.remove((u, v))
            j = v if u == i else u
            fresh = j not in seen
            children[i].append((j, fresh))
            if fresh:
                pending.append(j)
                seen.add(j)
    require(not left and seen == group, "connected part")
    recipe = []

    def step(v, expand):
        recipe.append((0, wires[v]))
        pos = len(recipe)
        if expand:
            for j, more in children[v]:
                peer = step(j, more)
                recipe.append((pos, peer))
                pos = len(recipe)
        return pos

    step(root, True)
    return recipe


def make(base, folder, count, groups):
    t = Terms(base, capacity=11)
    t.intern[NOT, FALSE, FALSE] = TRUE
    wires = list(t.inputs.values())[:count]
    require(len(wires) == count, "capacity")
    lines = [str(len(groups))]
    records = None
    other = None

    def con(x, y):
        return t.define(AND, x, y)

    def same(x, y):
        return con(t.define(IMPL, x, y), t.define(IMPL, y, x))

    def solid(x, yes, no):
        return t.define(OR, con(x, yes), con(t.neg(x), no))

    for i, (vertices, edges) in enumerate(groups):
        parts = [None]
        recipe = plan(vertices, edges, wires)
        lines.append(str(len(recipe)))
        for a, b in recipe:
            lines.append(f"{a} {b}")
            if not a:
                parts.append((b, TRUE, TRUE, TRUE))
                continue
            x, yes, no, left = parts[a]
            y, one, zero, right = parts[b]
            parts.append((x, con(yes, con(y, one)), con(no, con(t.neg(y), zero)),
                          con(left, con(same(x, y), right))))
        x, yes, no, edges_term = parts[-1]
        claim = same(edges_term, solid(x, yes, no))
        if not i:
            records = claim
            wrong = wires[min(set(range(count))-vertices)]
            other = same(edges_term, solid(wrong, yes, no))
        else:
            records, other = con(records, claim), con(other, claim)
    (folder / "tree").write_text("\n".join(lines)+"\n")
    goal, broken = (t.define(IMPL, TRUE, k) for k in (records, other))
    return t, t.dump(goal), t.dump(broken)


def inspect(t, raw, count, groups, broken):
    """Read both sides of every equivalence without consulting the proof recipe."""
    end, size = unpack_from("<QQ", raw, 8)
    pos = 24+32*size
    require(raw[:8] == b"MiMATH\0\4" and raw[24:24+len(t.base)] == t.base, "foundation")
    require(end == size-4 and raw[pos+24:] == t.meta, "signature")
    truth, false, goal = unpack_from("<QQQ", raw, pos)
    require((truth, false) == (TRUE, FALSE), "roles")
    data, names = {}, {(NOT, FALSE, FALSE): TRUE}
    for k, (v, op, x, y) in enumerate(iter_unpack("<4Q", raw[24+len(t.base):pos]), 19):
        require(k == v and max(x, y) < v, "definition order")
        data[v] = op, x, y
        names[op, x, y] = v

    def leaves(root, n):
        if n == 1:
            return [root]
        return (leaves(names[LEFT, root, root], (n+1)//2) +
                leaves(names[RIGHT, root, root], n//2))

    wires = leaves(0, 110)+leaves(1, 110)
    site = {v: i for i, v in enumerate(wires[:count])}
    require(len(site) == count, "site labels")

    def split(u, op):
        a, b, c = data[u]
        require(a == op, "operator")
        return b, c

    def equal(u):
        a, b = split(u, AND)
        x, y = split(a, IMPL)
        require(split(b, IMPL) == (y, x), "converse")
        return x, y

    def constraints(u):
        if u == TRUE:
            return []
        a, b = split(u, AND)
        if b in data and data[b][0] == IMPL:
            i, j = equal(u)
            return [edge(site[i], site[j])]
        return constraints(a)+constraints(b)

    def sites(u, negated):
        if u == TRUE:
            return []
        if not negated and u in site:
            return [site[u]]
        if negated and data[u][0] == NOT:
            a, b = split(u, NOT)
            require(a == b, "negation")
            return [site[a]]
        a, b = split(u, AND)
        return sites(a, negated)+sites(b, negated)

    guard, records = split(goal, IMPL)
    require(guard == TRUE, "unconditional statement")
    for k in reversed(range(len(groups))):
        vertices, edges = groups[k]
        if k:
            records, part = split(records, AND)
        else:
            part = records
        a, b = equal(part)
        require(Counter(constraints(a)) == Counter(sorted(edges)), "each active edge once")
        yes, no = split(b, OR)
        positive = sites(yes, False)
        require(Counter(positive) == Counter(sites(no, True)), "the same shared sites")
        if not k and broken:
            require(set(positive)-vertices and vertices.intersection(positive), "mixed groups")
        else:
            require(set(positive) == vertices, "all and only the sites in this part")
    # Set just the first component's bits to 1. The altered claim must fail.
    values = {FALSE: 0, TRUE: 1, **{w: int(i in groups[0][0]) for w, i in site.items()}}
    for v, (op, x, y) in data.items():
        if op in (LEFT, RIGHT):
            continue
        a, b = values[x], values[y]
        values[v] = {AND: a & b, OR: a | b, NOT: 1-a, IMPL: (1-a) | b}[op]
    require(values[goal] == int(not broken), "explicit disagreement")


def main(um, folder):
    folder.mkdir(parents=True)
    here = Path(__file__).parent.resolve()
    subprocess.run(["make", "-s", "-f", "Makefile", "-f", here / "native.mk",
                    f"SRC={here}", f"OUT={folder}", folder / "loom",
                    "build-axioms", "check-solution", "build/four-color/independent-check"],
                   cwd=um, check=True)
    subprocess.run([um / "build-axioms", "--fragment", "bool", folder / "base.umd"],
                   check=True)
    for m in range(4):
        for n in range(m, 4):
            full, rows = graph(m, n)
            sphere(len(rows[0]), sorted(full))
    for m, n in ((0, 0), (1, 1), (7, 19)):
        full, rows = graph(m, n)
        count = len(rows[0])
        if n >= 4:
            sphere(count, sorted(full))
        groups = clauses(full, rows)
        repair(full, rows, 0, 4, 2, 1)
        repair(full, rows, 3, 12, 1, 3)
        out = folder / str(count)
        bad = out / "broken"
        bad.mkdir(parents=True)
        t, raw, wrong = make((folder / "base.umd").read_bytes(), out, count, groups)
        inspect(t, raw, count, groups, False)
        inspect(t, wrong, count, groups, True)
        (out / "challenge.umd").write_bytes(raw)
        (bad / "challenge.umd").write_bytes(wrong)
        for args, name in (([], "joined"), (["--flat"], "flat")):
            if args and count > 33:
                continue
            path = out / (name+".ump")
            numbers = produce([folder / "loom", out / "challenge.umd",
                               out / "tree", path, *args])
            checks = verify(um, out, path)
            rejected(um, bad, path)
            size = len(subprocess.check_output(["zstd", "-q", "-3", "-T1", "-c", path]))
            print(count, name, numbers, checks, size, "zstd bytes")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    for name in ("micromath", "output"):
        parser.add_argument(name, type=lambda s: Path(s).resolve())
    args = parser.parse_args()
    main(args.micromath, args.output)
