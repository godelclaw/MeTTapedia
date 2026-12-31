"""Test the simultaneous sign equations on critical cubic graphs.

The optional inputs are the eight graph6 lists of A. B. Carneiro,
C. N. da Silva and B. McKay through order 32, available at
https://www.servidores.ufscar.br/candida/publications/critical-snarks/.
Without a directory, run the Petersen example. None of the input graphs
is used as an axiom or as a case in a coverage proof.
"""

import argparse
from collections import Counter
import hashlib
from pathlib import Path

import networkx as nx


FILES = {
    10: "7aec0fba73c081d7eebc551fc46b2484e73e58b2d36718dee105dbb6226e76aa",
    18: "f81c6c6b80fe23c914faaee64cca1b2b2d68db3ec9269b2ee32d7e6cb7bfaa61",
    20: "b9b0b37e1cdb073ad4391eeacfa77d4b71067b64d87e3cdfb01a1a42fbde2a7c",
    22: "20b8eb9f8e8f20cf9d042f86180110bad7675a1e67c93fa7e3e6a869d7cf195a",
    26: "a49f68e4a38c75106236b4b88ab87c31d6fe092f492eb4cdfbb6b4c755f495e1",
    28: "f03f67be646e93d385e4bbfc77a2665f01cb86c994be415959800d5c85044780",
    30: "4598bbae1866783287c50bf436a045c075e2c35b26eaab26fd9de0a212733f52",
    32: "204b634b6ef4abe88624110464bc74f4d66a5a86a9f2ebb4440a20efb25cc541",
}


def require(ok, message):
    if not ok:
        raise ValueError(message)


def edge(i, j):
    return min(i, j), max(i, j)


def search(g, holes=()):
    """Enumerate proper assignments or normalised equal openings.

    A hole denotes the edge with Klein value zero. At its two ends
    the other four edges all have the first nonzero colour. This
    restriction suffices for a negative witness to the sign equations.
    """
    es = [edge(i, j) for i, j in g.edges]
    index = {e: k for k, e in enumerate(es)}
    values = [None] * len(es)
    if holes:
        for i in holes:
            for j in g[i]:
                values[index[edge(i, j)]] = 1
        values[index[holes]] = 0
    else:
        root = min(g)
        for k, j in enumerate(sorted(g[root]), start=1):
            values[index[edge(root, j)]] = k
    live = {i: [index[edge(i, j)] for j in g[i]] for i in g if i not in holes}
    order = []
    fixed = {i for i, x in enumerate(values) if x is not None}
    while live:
        v = max(live, key=lambda x: sum(i in fixed for i in live[x]))
        row = sorted(live.pop(v), key=lambda k: k not in fixed)
        n = sum(k in fixed for k in row)
        require(n, "graph is disconnected")
        order.append((*row, n))
        fixed.update(row)

    def visit(pos):
        if pos == len(order):
            yield dict(zip(es, values, strict=True))
            return
        i, j, k, fixed = order[pos]
        a = values[i]
        if fixed == 1:
            values[j], values[k] = a % 3 + 1, (a + 1) % 3 + 1
            yield from visit(pos + 1)
            values[k], values[j] = values[j], values[k]
            yield from visit(pos + 1)
        elif a != values[j]:
            third = a ^ values[j]
            if fixed == 2:
                values[k] = third
            if values[k] == third:
                yield from visit(pos + 1)

    yield from visit(0)


def score(g, e, f):
    """Check the actual witness and recompute Chart.score in Z/4."""
    require(set(f) == {edge(i, j) for i, j in g.edges}, "domain")
    require(all((x == 0 if k == e else x in (1, 2, 3)) for k, x in f.items()), "zeros")
    total = 0
    for v in g:
        a, b, c = (f[edge(v, j)] for j in sorted(g[v]))
        require(a ^ b ^ c == 0, "flow")
        if v not in e:
            total += 3 if (b - a) % 3 == 1 else -3
    return total % 4


def circuit(g, openings, offset):
    """Propagate along a tree and produce the first failing closed walk."""
    root = min(g)
    paths = {root: [root]}
    val = {root: 0}
    for i, j in nx.bfs_edges(g, root):
        val[j] = (val[i] + offset + openings[edge(i, j)][0]) % 4
        paths[j] = paths[i] + [j]
    for (i, j), (q, _) in openings.items():
        if (val[i] + val[j] + q + offset) % 4:
            walk = paths[i] + paths[j][::-1]
            return [(i, j, openings[edge(i, j)][1]) for i, j in zip(walk, walk[1:])]
    return None


def verify(g, witness):
    # Recheck the contradiction directly. The vertices in the final
    # list have even multiplicity, even if a walk repeats an edge.
    require(len(witness) % 2 == 0, "unbalanced global offsets")
    degree = Counter()
    q = 0
    for i, j, f in witness:
        require(g.has_edge(i, j), "missing edge")
        degree.update((i, j))
        q += score(g, edge(i, j), f)
    require(all(d % 2 == 0 for d in degree.values()), "unpaired endpoint")
    require(q % 4 == 2, "no sign contradiction")


def test(g):
    require(all(d == 3 for _, d in g.degree) and nx.is_connected(g), "cubic input")
    require(next(search(g), None) is None, "Tait colouring exists")
    openings = {}
    mixed = None
    for i, j in g.edges:
        e = edge(i, j)
        for f in search(g, e):
            q = score(g, e, f)
            if q != openings.setdefault(e, (q, f))[0]:
                mixed = [(i, j, f), (j, i, openings[e][1])]
                break
        require(e in openings, "missing equal opening")
        if mixed:
            verify(g, mixed)
            return "one edge", mixed
    a, b = [circuit(g, openings, offset) for offset in (0, 2)]
    require(a and b, "a surviving offset needs investigation")
    witness = a if len(a) % 2 == 0 else b if len(b) % 2 == 0 else a + b
    # Remove repeated tree edges twice. Each carries the same assignment.
    edges = Counter(edge(i, j) for i, j, _ in witness)
    witness = [(i, j, openings[i, j][1]) for (i, j), n in sorted(edges.items()) if n % 2]
    verify(g, witness)
    return "joint", witness


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", nargs="?", type=Path)
    args = parser.parse_args()
    if args.directory is None:
        g = nx.petersen_graph()
        kind, witness = test(g)
        print(kind, "edges", sorted(edge(i, j) for i, j in g.edges))
        for i, j, f in witness:
            print(i, j, score(g, edge(i, j), f), "".join(str(f[e]) for e in sorted(f)))
        return
    total = Counter()
    for n, digest in FILES.items():
        data = (args.directory / f"4_edge_critical_snarks.{n}.g6").read_bytes()
        require(hashlib.sha256(data).hexdigest() == digest, "input checksum")
        counts = Counter(test(nx.from_graph6_bytes(line))[0] for line in data.splitlines())
        print(n, dict(counts))
        total.update(counts)
    require(total == {"one edge": 265, "joint": 29}, "unexpected total")
    print("verified", dict(total))


if __name__ == "__main__":
    main()
