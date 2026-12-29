"""A two-phase obstruction with every old component a tree touching the rim."""
from argparse import ArgumentParser
from itertools import combinations, product
from pathlib import Path

from edge_frames import CENTER, RIM, Row, inspect, outside, switched
from paired_path import prove_chain
from port_surface import sphere
from readback import require

START = tuple(map(int, "0120320332101210023022113103"))
END = tuple(map(int, "0123310130021210023022113103"))
OTHER = tuple(map(int, "0120320332101210033022313201"))
SHORT = tuple(map(int, "0121320332011210033021323102"))
EDGES = (
    (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (1, 4), (1, 6),
    (1, 8), (1, 9), (2, 3), (2, 6), (2, 7), (3, 5), (3, 7), (3, 10),
    (4, 5), (4, 9), (4, 11), (5, 10), (5, 11), (6, 7), (6, 8), (6, 12),
    (6, 13), (7, 10), (7, 13), (8, 9), (8, 12), (8, 14), (8, 15), (8, 20),
    (9, 11), (9, 14), (9, 18), (10, 11), (10, 13), (10, 24), (11, 18), (11, 23),
    (11, 24), (12, 13), (12, 15), (12, 16), (12, 17), (13, 16), (13, 24), (14, 18),
    (14, 19), (14, 20), (15, 17), (15, 20), (15, 22), (15, 27), (16, 17), (16, 24),
    (16, 25), (17, 25), (17, 27), (18, 19), (18, 21), (18, 23), (19, 20), (19, 21),
    (19, 22), (20, 22), (21, 22), (21, 23), (21, 26), (21, 27), (22, 27), (23, 24),
    (23, 26), (24, 25), (24, 26), (25, 26), (25, 27), (26, 27),
)
ODD = (
    (3, 7, 6, 8, 15, 27, 26, 24, 11, 4, 0),
    (1, 9, 14, 20, 22, 21, 23, 24, 10, 5, 0),
    (2, 3, 10, 13, 12, 8, 1),
    (3, 10, 11, 23, 26, 25, 16, 12, 6, 1, 0),
    (4, 5, 3, 7, 13, 24, 23, 18, 14, 8, 1),
    (2, 7, 10, 24, 25, 27, 21, 18, 9, 4, 0),
)


def components(adj, field, axis):
    labels = {}
    for i in RIM:
        if i in labels:
            continue
        label = len(set(labels.values()))
        labels[i] = label
        queue = [i]
        for j in queue:
            for k in adj[j] - CENTER:
                if k not in labels and field[k] ^ field[j] == axis:
                    labels[k] = label
                    queue.append(k)
    return labels


def table(adj):
    """Read each normalized bit assignment and eliminate it with one odd cycle."""
    for cycle in ODD:
        require(len(set(cycle)) == len(cycle) and len(cycle) % 2, "odd")
        require(all(v in adj[cycle[i-1]] for i, v in enumerate(cycle)), "actual cycle")
    pairs = [t for t in combinations(range(28), 3) if CENTER.intersection(t)
             and all(i in adj[j] for i, j in combinations(t, 2))]
    require(len(pairs) == 8, "eight incident triangles")
    survivors = []
    for a in range(1, 4):
        labels = components(adj, START, a)
        require(set(labels) == set(range(28)) - CENTER, "all components reach rim")
        require(set(labels.values()) == {0, 1, 2}, "three components")
        require(len(outside(a, EDGES, START)) == 26-3, "forest")
        print(a, "components", "".join(str(labels[v]) for v in RIM))
        for b, c, u, v in product(range(2), repeat=4):
            bit = {0: u, 3: v}
            for i, component in labels.items():
                parity = int(bool((START[i] ^ START[RIM[0]]) & (a & -a)))
                bit[i] = parity ^ (0, b, c)[component]
            require(all(bit[i] != bit[j] for i, j in outside(a, EDGES, START)), "split")

            def mono(cycle):
                return len({bit[i] for i in cycle}) == 1

            if any(map(mono, pairs)):
                continue
            hits = [j+1 for j, cycle in enumerate(ODD) if mono(cycle)]
            require(hits, "odd cycle witness")
            survivors.append((a, "".join(str(bit[i]) for i in RIM), u, v, hits[0]))
    require(len(survivors) == 8 and {t[-1] for t in survivors} == set(range(1, 7)), "rows")
    for row in survivors:
        print(*row)


def examples():
    adj = sphere(28, EDGES)
    require(adj[0] == {3, *RIM[:4]} and adj[3] == {0, 2, *RIM[3:]}, "patch")
    require(all(v in adj[RIM[i-1]] for i, v in enumerate(RIM)), "rim")
    table(adj)
    short = [(3, {21, 23, 25, 27}), (1, {10, 11})]
    long = [(2, {5, 9, 11}), (1, {5, 10}), (2, {7})]
    require(sum(a != b for a, b in zip(START, OTHER)) == 4, "four changes")
    for p, q, moves, count in ((START, END, long, 5), (OTHER, SHORT, short, 4)):
        require([(a, b) for a, b in EDGES if p[a] == p[b]] == [(0, 3)], "opening")
        require(all(q[a] != q[b] for a, b in EDGES), "complete field")
        require(tuple(p[v] for v in RIM) == (2, 1, 3)*2, "staggered")
        switched(adj, p, q, moves)
        for i in range(3):
            labels = components(adj, p, p[RIM[i]])
            require((labels[RIM[i]] == labels[RIM[i+3]]) == (i != 0), "opposite links")
        frames = set()
        for t in combinations(sorted(set(range(28)) - CENTER), 3):
            edges = list(combinations(t, 2))
            if all(e in EDGES for e in edges):
                frames.add(tuple(sorted((p[i] ^ p[j], q[i] ^ q[j]) for i, j in edges)))
        require(len(frames) == count, "relative frames")
        print(count, "frames", len(moves), "switches")


class Forest(Row):
    edges, start = EDGES, START


def certify(um, curriculum, dk, output):
    examples()
    prove_chain(um, curriculum, dk, output, Forest, 3, 56,
                lambda raw, cases: inspect(raw, cases, EDGES, START), capacity=8)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    for name in ("micromath", "curriculum", "dk", "output"):
        parser.add_argument(name, type=lambda s: Path(s).resolve())
    args = parser.parse_args()
    certify(args.micromath, args.curriculum, args.dk, args.output)
