"""Replay a parity test at three open pentagons and a limit on clearing it."""

from itertools import product

import blink
import pulse
import spin
import swirl
from port_surface import sphere
from readback import require
from spin import parts, switch

RIM = {1, 2, 3, 4, 5}
SHORT = [(1, 2, 7), (2, 3, 9), (2, 7, 8), (2, 8, 9)]
FIRST = [(3, 10, 11), (4, 5, 13), (10, 11, 22), (11, 22, 23), (11, 23, 24),
         (13, 25, 26), (24, 25, 39), (25, 39, 40), (25, 26, 40)]
SECOND = [(3, 4, 11), (5, 14, 15), (11, 12, 24), (12, 24, 25), (14, 15, 29),
          (14, 27, 28), (14, 28, 29), (25, 26, 41), (26, 27, 41)]
FIELDS = [
    "02032101212103032030303232121211212121013030300301032020123122132101312312010203232030203231",
    "0021032310231201102321010303130031203132012023103120203231312232031031010103103123"
    "2032323200320310310101032131231232323210",
    "00210323102312011023210103031300301032312120231232101030313122301032023121200123103102303133"
    "01232023121202123013102030310301202313121232023131020303101130202131212023321310320101312202"
    "0210120201011032132132132033203203203203201",
]


def unique(p):
    return [i for i in sorted(RIM) if p[1:6].count(p[i]) == 1]


def triangles(g, p, k):
    return {(i, j, t) for i in range(1, len(g)) for j in g[i] if j > i
            for t in g[i] & g[j] if t > j and k not in (p[i], p[j], p[t])}


def no_link(g, p):
    """Saturate by ordinary two-known-corners propagation before using parity."""
    for j in unique(p):
        z = [*range(j, 6), *range(1, j)]
        rows = [set(t) for t in triangles(g, p, p[j])]
        for a, b, goal in ((1, 2, 4), (2, 3, 1), (2, 3, 4), (4, 3, 1)):
            seen = {z[a], z[b]}
            while True:
                new = seen.union(*(t for t in rows if len(t & seen) >= 2))
                if new == seen:
                    break
                seen = new
            require(z[goal] not in seen, "a link would have sufficed")


def signal(g, p, j, rows, expected):
    require(j in unique(p) and set(rows) <= triangles(g, p, p[j]), "allowed triangles")
    odd = set()
    for t in rows:
        odd.symmetric_difference_update(t)
    require(odd == expected and set() < odd <= RIM - {j}, "nonzero boundary")


def no_signal(g, p, j):
    """Eliminate all columns off the rim first, over the two-element field."""
    basis = {}
    for t in sorted(triangles(g, p, p[j])):
        row = sum(1 << i for i in t)
        while row:
            i = row.bit_length() - 1
            require(i > 5, "unexpected residue on the rim")
            if i not in basis:
                basis[i] = row
                break
            row ^= basis[i]


def start(g, code):
    p = tuple(map(int, code))
    edges = sorted((i, j) for i in range(1, len(g)) for j in g[i] if j > i)
    require(g[0] == RIM and all(i % 5 + 1 in g[i] for i in RIM), "pentagon")
    require(len(p) == len(g) and set(p) == set(p[1:6]) == set(range(4)), "field")
    require(all(p[u] != p[v] for u, v in edges), "proper exterior")
    require(all(len({p[t] for t in g[j] - {0}}) == 3 for j in RIM), "no free rim site")
    no_link(g, p)
    return edges, p


def finish(g, edges, p, moves):
    if len(moves) == 2:
        for d in (1, 2, 3):
            for group, _ in parts(p, edges, d):
                require(len(set(switch(p, group, d)[1:6])) == 4, "one switch suffices")
    words = []
    for d, vertex, size in moves:
        words.append("".join(map(str, p[1:6])))
        group, = (s for s, _ in parts(p, edges, d) if vertex in s)
        require(len(group) == size, "component size")
        p = switch(p, group, d)
        require(all(p[i] != p[j] for i, j in edges), "proper move")
    words.append("".join(map(str, p[1:6])))
    c, = set(range(4)) - set(p[1:6])
    rebuilt = (c, *p[1:])
    require(all(rebuilt[i] != rebuilt[j] for i in range(len(g)) for j in g[i]), "reinsertion")
    print(len(g), " -> ".join(words), "centre", c)


def prepare(g, code, size):
    edges, p = start(g, code)
    for j in unique(p):
        no_signal(g, p, j)
    k, d = p[4], 2
    corners = set().union(*SHORT)
    need = {i for i in corners if p[i] == k}
    veto = RIM | {i for i in corners if p[i] == k ^ d}
    change = set().union(*(s for s, _ in parts(p, edges, d) if s & need))
    require(need == {9} and len(change) == size and not change & veto, "coherent phase")
    q = switch(p, change, d)
    require(all(q[i] != q[j] for i, j in edges) and q[1:6] == p[1:6], "prepared exterior")
    signal(g, q, 4, SHORT, {1, 3})
    finish(g, edges, q, [(3, 2, 1)])


def control():
    g = sphere(92, sorted(spin.read_graph(0)))
    edges, p = start(g, blink.START)
    runs = 0
    for j in unique(p):
        k = p[j]
        for d in (1, 2, 3):
            # Switching the other pair cannot change the sites coloured k.
            free = [s for s, _ in parts(p, edges, d)
                    if not s & RIM and p[min(s)] in (k, k ^ d)]
            for choice in product((False, True), repeat=len(free)):
                change = set().union(*(s for s, b in zip(free, choice, strict=True) if b))
                no_signal(g, switch(p, change, d), j)
                runs += 1
    require(runs == 30, "all pinned choices, including identities")
    print(runs, "pinned tests with no parity witness")
    finish(g, edges, p, [(2, 1, 43), (3, 1, 5)])


def main():
    for g, field, rows, m, n in (
            (pulse.polygon(pulse.EXAMPLES[1][0], 92)[0], FIELDS[0], FIRST, 5, 24),
            (sphere(122, sorted(spin.read_graph(1))), FIELDS[1], SECOND, 28, 15),
            (sphere(swirl.N, sorted(swirl.edges())), FIELDS[2], SECOND, 27, 67)):
        edges, p = start(g, field)
        signal(g, p, 2, rows, {3, 4, 5})
        finish(g, edges, p, [(1, 1, m), (2, 2, n)])
    for (code, field), size in zip(pulse.EXAMPLES, [2, 18], strict=True):
        prepare(pulse.polygon(code, len(field))[0], field, size)
    control()


if __name__ == "__main__":
    main()
