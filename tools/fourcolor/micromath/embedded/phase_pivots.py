"""A ten-step return with successful alternatives on a facial pentagon.

Run with Python and NetworkX. Masks index cubic edges in sorted order.
A pair of matchings is a state. The pending mark is the other occupied
pentagon edge. A transition retains the exterior choice at the spoke
between these two marks.
"""

from collections import Counter, defaultdict

import networkx as nx

from augment import check, edge, geometry, perfect, remainder
from four_port import RETURN, chart, dual, inputs
import phase_exit
import phase_overlap


RIM = (43, 41, 44, 48, 53)
WALK = (
    1221409683063948508941388, 645824221561721118167201,
    176655537831742131432458, 718283032275736009544513,
    236810395773235949797556, 1556097007201309308248897,
    164730318649611938601994, 629435194973758209155905,
    538793394980279687152684, 717914098104400239268626,
)


def ring_edges(rim):
    return [edge(x, y) for x, y in zip(rim, rim[1:]+rim[:1], strict=True)]


def verify_return():
    g = dual(phase_overlap.ROWS)
    chart(g, phase_overlap.MARK, [5, 5])
    rim = ring_edges(RIM)
    d = geometry(g)
    check(any({d[v][u]["primal"] for u in d[v]} == set(rim) for v in d))
    walk = inputs(g, WALK)
    seen, exits = set(), []
    for i, current in enumerate(walk):
        before, after = walk[i-1], walk[(i+1) % 10]
        j = (2*i) % 5
        a, b = rim[j], rim[(j+2) % 5]
        check(nx.is_perfect_matching(g, current))
        check(current & before == {a} and current & after == {b})
        left = remainder(g, current)
        odd = {frozenset(edge(x, y) for x in part for y in left[x])
               for part in nx.connected_components(left) if len(part) % 2}
        check(len(odd) == 2 and not seen & odd)
        seen.update(odd)
        v = RIM[(j+4) % 5]
        z, = set(g[v]) - set(RIM)
        keep, = (e for e in before if z in e)
        choices = [m | {b} for m in perfect(left, set(g) - set(b)) if keep in m]
        check(after in choices)
        for alt in choices:
            check(nx.is_perfect_matching(g, alt) and current & alt == {b})
            if nx.is_bipartite(remainder(g, alt)):
                # Exhibit an actual disjoint perfect matching.
                third = next(perfect(remainder(g, alt), set(g)))
                check(not alt & third and nx.is_perfect_matching(g, third))
                exits.append(i)
    check(exits == [6, 7, 7, 9] and len(seen) == 20)
    print("ten-step return, distinct odd circuits", len(seen), "exits", exits)


def indices(mask):
    while mask:
        low = mask & -mask
        yield low.bit_length()-1
        mask ^= low


class Pivots:
    def __init__(self, g):
        self.edges = es = sorted(edge(*e) for e in g.edges)
        num = {e: 1 << j for j, e in enumerate(es)}
        self.at = [sum(num[edge(i, j)] for j in g[i]) for i in range(len(g))]
        self.masks = ms = sorted(sum(num[e] for e in m) for m in perfect(g, set(g)))
        self.where = where = [0]*len(es)
        for i, m in enumerate(ms):
            for j in indices(m):
                where[j] |= 1 << i
        self.done, self.one = set(), {}
        for m in ms:
            # Bit i survives in zero or one iff the ith matching has
            # that many edges in common with the processed part of m.
            zero, one = (1 << len(ms))-1, 0
            for j in indices(m):
                one = (one & ~where[j]) | (zero & where[j])
                zero &= ~where[j]
            if zero:
                self.done.add(m)
            elif one:
                self.one[m] = one
        for m in ms:
            fixed, = inputs(g, (m,))
            check((m in self.done) == nx.is_bipartite(remainder(g, fixed)))

    def measure(self, g, face):
        mask = sum(1 << i for i in face)
        rim = {x for i in face for x in self.edges[i]}
        outer = {}
        for x in rim:
            outer[x], = set(g[x]) - rim
        parents, starts, queue = defaultdict(list), set(), []
        for m, partners in self.one.items():
            sites = list(indices(mask & m))
            if not any(self.where[a] & partners for a in sites):
                continue
            check(len(sites) == 2)
            for a, b in (sites, sites[::-1]):
                v, = rim - set(self.edges[a]) - set(self.edges[b])
                z = outer[v]
                for i in indices(self.where[a] & partners):
                    old = self.masks[i]
                    if old in self.done:
                        continue
                    state = old, m
                    starts.add(state)
                    held, = indices(old & self.at[z])
                    choices = partners & self.where[b] & self.where[held]
                    check(choices)
                    finish = False
                    for j in indices(choices):
                        new = self.masks[j]
                        if new in self.done:
                            finish = True
                        else:
                            parents[m, new].append(state)
                    if finish:
                        queue.append(state)
        check(parents.keys() <= starts)
        distance = {s: 1 for s in queue}
        for s in queue:
            for t in parents[s]:
                if t not in distance:
                    distance[t] = distance[s]+1
                    queue.append(t)
        check(starts == distance.keys())
        return Counter(distance.values())


def replay(rows, mark, contact, expected):
    g = dual(rows)
    chart(g, mark, contact)
    d, p = geometry(g), Pivots(g)
    counts = Counter()
    for v in d:
        if len(d[v]) == 5:
            face = [p.edges.index(d[v][u]["primal"]) for u in d[v]]
            counts.update(p.measure(g, face))
    check((sum(counts.values()), max(counts)) == expected)
    print(len(g), "vertices, ordered starts", sum(counts.values()),
          "least steps", sorted(counts.items()))


if __name__ == "__main__":
    verify_return()
    replay(RETURN, (1, 3), [5, 5], (5192, 8))
    replay(phase_overlap.ROWS, phase_overlap.MARK, [5, 5], (9208, 10))
    replay(phase_exit.ROWS, phase_exit.MARK, [5, 6], (25230, 8))
