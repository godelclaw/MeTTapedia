"""Replay a weighted obstruction on an orbit of twenty pentagon openings."""

from collections import Counter
from itertools import combinations
import re

from loom import edge
from port_surface import sphere
from readback import require
from spin import LEAN, LIP, parts, switch, turn

N = 227
ANNULI = "2 21 201 111 300 111 111 111 111 201 210 201 201 300 111".split()


def read(name, symbol):
    body = (LEAN / f"LocalPortSwirl{name}.lean").read_text()
    return body.split("def " + symbol + " :", 1)[1].split("[", 1)[1].split("]", 1)[0]


def orbit(u):
    for _ in range(5):
        yield u
        u = tuple(turn(i, N) for i in u)


def edges():
    """Compare the annulus construction with the actual graph used by Lean."""
    row = sorted(LIP)
    result = {(0, i) for i in row}
    for code in ANNULI:
        result.update(map(edge, row, row[1:] + row[:1]))
        start = row[-1]+1
        steps = list(map(int, code))*5
        require(len(steps) == len(row), "one step per site")
        outer = list(range(start, start+sum(steps)))
        j = -1
        for i, size in zip(row, steps):
            result.update((i, outer[k % len(outer)]) for k in range(j, j+size+1))
            j += size
        row = outer
    result.update(map(edge, row, row[1:] + row[:1]))
    result.update((i, N-1) for i in row)
    result.remove((1, 6))
    result.add((7, 15))

    def pairs(name):
        return [tuple(map(int, p)) for p in re.findall(r"\((\d+),(\d+)\)", read("Edges", name))]

    base = {(0, i) for i in LIP} | set(pairs("chosen"))
    base.update(edge(u, v) for p in pairs("reps") for u, v in orbit(p))
    require(base == result, "same edges as in Lean")
    return result


def fields():
    chunks = re.findall("0x([0-3]+)", read("Paint", "panel"))
    require(list(map(len, chunks)) == [75, 76, 76]*4, "four colourings")
    rows = [tuple(map(int, "".join(chunks[i:i+3]))) for i in range(0, 12, 3)]
    for i in range(16):
        rows.append(tuple(rows[i][turn(j, N)] for j in range(N)))
    require(len(set(rows)) == 20, "distinct times")
    return rows


def replay():
    full, rows = edges(), fields()
    adj = sphere(N, sorted(full))
    require(Counter(map(len, adj)) == {5: 78, 6: 106, 7: 27, 8: 15, 15: 1}, "degrees")
    require(adj[0] == LIP and len(adj[1]) == 5, "adjacent pentagons")
    for u, v in full:
        if len(adj[u]) == len(adj[v]) == 6:
            require(any(len(adj[w]) != 5 for w in adj[u] & adj[v]), "two degree-five tips")
    outer = sorted(e for e in full if e[0] != 0)
    for t, p in enumerate(rows):
        require(all(p[u] != p[v] for u, v in outer), "proper on the exterior")
        rim = [(p[1+(i+3*t) % 5]-t) % 4 for i in range(5)]
        require(rim == [0, 2, 0, 1, 3], "normalised rim")
        moves = set()
        for d in (1, 2, 3):
            for part, _ in parts(p, outer, d):
                q = switch(p, part, d)
                require(len({q[i] for i in LIP}) == 4, "no immediate exit")
                if len(part & LIP) == 1:
                    moves.add(q)
        require(moves == {rows[t-1], rows[(t+1) % 20]}, "exactly the two turns")
    p = rows[0]
    for v, c in ((9, 3), (2, 1)):
        d = p[v] ^ c
        require(d and any(g == {v} for g, _ in parts(p, outer, d)), "singleton")
        p = switch(p, {v}, d)
    p = (2,) + p[1:]
    require(all(p[i] != p[j] for i, j in full), "complete restoration")
    print("20 trapped turn positions, two off-orbit exchanges suffice")
    return full, rows


def matrix():
    full, rows = replay()
    reps = [tuple(map(int, p)) for p in
            re.findall(r"\((\d+),(\d+),(\d+)\)", read("Spots", "faces"))]
    profiles = re.findall("0x([012]+)", read("Table", "profile"))
    weights = list(map(int, re.findall(r"\d+", read("Table", "measure"))))
    require(len(reps) == len(profiles) == len(weights) == 20, "twenty samples")
    triangles = [f for p in reps for f in orbit(p)]
    require(len({tuple(sorted(f)) for f in triangles}) == 100, "distinct sampling sites")
    for f in triangles:
        require(all(edge(i, j) in full for i, j in combinations(f, 2)), "triangle")
    signs = [[] for _ in triangles]
    for t, p in enumerate(rows):
        def hue(i, j):
            i, j = edge(i, j)
            b = (p[j]-t) % 4
            if i == 0:
                return (2, 0, 2, 1)[b]
            return (((p[i]-t) % 4) ^ b) % 3

        for n, (i, j, k) in enumerate(triangles):
            a, b, c = hue(i, j), hue(j, k), hue(k, i)
            require((a+b+c) % 3 == 0, "conservation")
            s = (a-b) % 3
            require(s == int(profiles[n//5][(t+4*(n % 5)) % 20]), "physical sign")
            signs[n].append(s)
    return signs, [w for w in weights for _ in range(5)]


def check(signs, weights):
    require(sum(weights) % 3 == 2, "nonzero total weight")
    for i in range(20):
        for j in range(20):
            require(sum(w*s[i]*s[j] for w, s in zip(weights, signs)) % 3 == 0,
                    "weighted column products")
    print("100 triangles, total weight 2 modulo 3, 400 column products vanish")


if __name__ == "__main__":
    table, costs = matrix()
    check(table, costs)
    table[0][0] = 1
    try:
        check(table, costs)
    except ValueError:
        print("altered sign rejected")
    else:
        raise ValueError("missed altered sign")
