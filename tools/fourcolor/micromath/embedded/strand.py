"""Whole-component repair and a strict three-input obstruction.

Read the two successful caps from Lean. Rebuild a second sphere from annuli,
check the entire orbit of single-rim turns and reduce its three-input tests
to small linear subspaces over F3. No graph library or SAT solver is needed.
"""

from collections import Counter, defaultdict
from itertools import combinations
import re

from loom import edge
from port_surface import sphere
from readback import require
import spin
import swirl

CODES = "2 12 210 111 201 111 110".split()
FIRST = [
    "002013230123020102120301213130321313212320212130201030131303001313202010232132021313231013201020102013",
    "012013230123021012120301213031320313212320212031201030131303110313202010232032021313231013201020102013",
    "012023230123012012120302123031320313121310212031202030231303110323101010232031012323231013202010102013",
    "013023320123012013130302123031220212121310212031303030231303110232101010232031013232321013202010102013",
]


def small():
    """Grow one annulus per word. Rotation by three sectors is four turns."""
    n = 102
    rim = list(range(1, 6))
    edges = {(0, i) for i in rim}
    turn = {0: 0, n-1: n-1}
    for code in [*CODES, None]:
        edges.update(map(edge, rim, rim[1:]+rim[:1]))
        step = 3*len(rim)//5
        turn.update(zip(rim, rim[step:]+rim[:step]))
        if code is None:
            break
        advances = list(map(int, code))*5
        require(len(advances) == len(rim), "one advance per site")
        outer = list(range(rim[-1]+1, rim[-1]+1+sum(advances)))
        k = -1
        for i, d in zip(rim, advances):
            edges.update((i, outer[j % len(outer)]) for j in range(k, k+d+1))
            k += d
        rim = outer
    edges.update((i, n-1) for i in rim)
    adj = sphere(n, sorted(edges))
    require({edge(turn[i], turn[j]) for i, j in edges} == edges, "rotation")
    require(Counter(map(len, adj)) == {5: 41, 6: 35, 7: 25, 10: 1}, "degrees")
    double = [(i, j) for i, j in edges if len(adj[i]) == len(adj[j]) == 6 and
              all(len(adj[k]) == 5 for k in adj[i] & adj[j])]
    require(len(double) == 10, "ten opposite pairs of tips")
    rows = [tuple(map(int, s)) for s in FIRST]
    for t in range(16):
        rows.append(tuple(rows[t][turn[i]] for i in range(n)))
    require(len(set(rows)) == 20 and all(len(p) == n for p in rows), "period")
    exterior = sorted(e for e in edges if e[0] != 0)
    for t, p in enumerate(rows):
        require(all(p[u] != p[v] for u, v in exterior), "exterior colouring")
        require(rows[(t+4) % 20] == tuple(p[turn[i]] for i in range(n)), "four turns")
        moves = set()
        for d in (1, 2, 3):
            for part, _ in spin.parts(p, exterior, d):
                q = spin.switch(p, part, d)
                require(len(set(q[1:6])) == 4, "no direct exchange")
                if len(part & spin.LIP) == 1:
                    moves.add(q)
        require(moves == {rows[t-1], rows[(t+1) % 20]}, "exactly the two turns")
    return edges, rows, turn


class System:
    def __init__(self, edges, rows):
        self.edges = edges
        self.n = n = len(rows[0])
        adj = [set() for _ in range(n)]
        for i, j in edges:
            adj[i].add(j)
            adj[j].add(i)
        self.faces = [(0, 1+(j-1) % 5, 1+j) for j in range(5)]
        self.faces.extend((i, j, k) for i, j in sorted(edges) if i
                          for k in sorted(adj[i] & adj[j]) if k > j)
        self.rim = [[edge(i, j), edge(j, k), edge(k, i)] for i, j, k in self.faces]
        sides = defaultdict(list)
        for t, cycle in enumerate(self.rim):
            for e in cycle:
                sides[e].append(t)
        require(sides.keys() == edges and all(len(v) == 2 for v in sides.values()),
                "two sides per edge")
        self.colour = []
        self.sign = []
        self.components = []
        self.which = []
        for t, row in enumerate(rows):
            p = [(v-t) % 4 for v in row]
            require([p[1+(i+3*t) % 5] for i in range(5)] == [0, 2, 0, 1, 3], "rim")
            label = {(i, j): ((p[i] ^ p[j]) % 3 if i else (2, 0, 2, 1)[p[j]])
                     for i, j in edges}
            self.colour.append(label)
            arcs = [[] for _ in self.faces]
            for e, (u, v) in sides.items():
                if label[e] != 2:
                    arcs[u].append(v)
                    arcs[v].append(u)
            signs = []
            for t0, (a, b, c) in enumerate(self.rim):
                require((label[a]+label[b]+label[c]) % 3 == 0, "conservation")
                signs.append((label[a]-label[b]) % 3)
                require(len(arcs[t0]) == (2 if signs[-1] else 0), "thin field")
            self.sign.append(signs)
            cycles = []
            which = [None]*len(self.faces)
            for i, sign in enumerate(signs):
                if not sign or which[i] is not None:
                    continue
                q = [i]
                which[i] = len(cycles)
                for j in q:
                    for k in arcs[j]:
                        if which[k] is None:
                            which[k] = len(cycles)
                            q.append(k)
                require(len(q) % 2 == 0, "alternating")
                cycles.append(frozenset(q))
            self.components.append(cycles)
            self.which.append(which)

    def supports(self, t, h):
        return {e for i in self.components[t][h] for e in self.rim[i]
                if self.colour[t][e] != 2}

    def restore(self, times, weights, base=None):
        """Integrate all the way to a vertex colouring, including vertex zero."""
        labels = (dict(self.colour[base]) if base is not None
                  else dict.fromkeys(self.edges, 0))
        channels = [(t, i) for t in times for i in range(len(self.components[t]))]
        for (t, i), w in zip(channels, weights, strict=True):
            if w:
                for e in self.supports(t, i):
                    labels[e] = (labels[e]+w*(self.colour[t][e]+1)) % 3
        adj = [[] for _ in range(self.n)]
        for (i, j), s in labels.items():
            adj[i].append((j, s or 3))
            adj[j].append((i, s or 3))
        q = [0]
        p = {0: 0}
        for u in q:
            for v, d in adj[u]:
                if v not in p:
                    q.append(v)
                    p[v] = p[u] ^ d
                require(p[u] ^ p[v] == d, "the same edge difference on both routes")
        require(len(p) == self.n and all(p[u] != p[v] for u, v in self.edges), "joint colouring")
        return [p[i] for i in range(self.n)]

    def matrix(self, times):
        return list(zip(*([s if i in cycle else 0 for i, s in enumerate(self.sign[t])]
                          for t in times for cycle in self.components[t])))


def positive(edges, rows):
    s = System(edges, rows)
    cuts = (spin.LEAN / "LocalPortTriadStrandPatch.lean").read_text()
    groups = []
    coeffs = []
    for t, name in [(0, "west"), (2, "east")]:
        digits = re.search(r"def "+name+r" .*? := \[([\d, ]+)\]", cuts).group(1)
        group = set(map(int, digits.split(",")))
        groups.append(group)
        crossing = {(i, j) for i, j in edges if (i in group) != (j in group)}
        covered = set()
        for h in range(len(s.components[t])):
            segment = s.supports(t, h)
            take = bool(segment & crossing)
            coeffs.append(int(take))
            if take:
                covered.update(segment)
        require(covered == crossing, "whole components on a cut")
    p = s.restore([0, 2], coeffs, base=1)
    expected = [0] + [((rows[1][i]-1) % 4) ^ int(i in groups[0]) ^
                      (3*int(i in groups[1])) for i in range(1, s.n)]
    require(p == expected, "the two explicit overlapping cuts")
    print(s.n, "vertices, selected component indices",
          [[i for i, v in enumerate(w) if v] for w in
           (coeffs[:len(s.components[0])], coeffs[len(s.components[0]):])])


def unit(row):
    """The first nonzero entry is one. Zero is left alone."""
    s = next((v for v in row if v), 0)
    return tuple((s*x) % 3 for x in row)


def plus(a, b, d=1):
    return tuple((x+d*y) % 3 for x, y in zip(a, b, strict=True))


def core(matrix):
    """Every listed linear form must be nonzero. Record only the sites used."""
    steps = []
    rows = {}
    for i, row in enumerate(matrix):
        rows.setdefault(unit(row), i)
    while True:
        pending = None
        for a, b in combinations(rows, 2):
            u, v = unit(plus(a, b)), unit(plus(a, b, -1))
            if u in rows and v in rows:
                return steps, [rows[r] for r in (a, b, u, v)]
            if pending is None:
                if u in rows:
                    pending = v, [rows[r] for r in (a, b, u)]
                elif v in rows:
                    pending = u, [rows[r] for r in (a, b, v)]
        require(pending is not None, "three-point closure incomplete")
        zero, witnesses = pending
        steps.append(witnesses)
        # Three nonzero forms A, B and A+B force A-B = 0, and conversely
        # A, B and A-B force A+B = 0. Eliminate a pivot of the zero form.
        pivot = zero.index(1)
        reduced = {}
        for r, idx in rows.items():
            w = unit(plus(r, zero, -r[pivot]))
            require(any(w), "fourth site would already give a line")
            reduced.setdefault(w, idx)
        rows = reduced


def coordinates(rows):
    """Use independent site readings themselves as basis, checking every lift."""
    basis, pivots, echelon, changes = [], [], [], []
    columns = len(rows[0])
    residual = []
    for row in rows:
        rem = row
        weights = (0,)*columns
        for k, v, w in zip(pivots, echelon, changes, strict=True):
            c = rem[k]
            rem = plus(rem, v, -c)
            weights = plus(weights, w, c)
        if not any(rem):
            residual.append((row, weights))
            continue
        k = next(i for i, c in enumerate(rem) if c)
        e = tuple(int(i == len(basis)) for i in range(columns))
        changes.append(tuple((rem[k]*x) % 3 for x in plus(e, weights, -1)))
        basis.append(row)
        pivots.append(k)
        echelon.append(unit(rem))
    result = set()
    for row, weights in residual:
        out = (0,)*columns
        for v, c in zip(basis, weights):
            out = plus(out, v, c)
        require(out == row and any(out), "lifted site")
        w = unit(weights[:len(basis)])
        if sum(x != 0 for x in w) > 1:
            result.add(w)
    return tuple(sorted(result))


def reductions():
    edges, rows, turn = small()
    s = System(edges, rows)
    # The same geometric rotation transports every nonzero component.
    for t, field in enumerate(s.colour):
        other = s.colour[(t+4) % 20]
        require(all(other[i, j] == field[edge(turn[i], turn[j])] for i, j in edges),
                "shift of the full trit field")
        rotated = {frozenset(edge(turn[i], turn[j]) for i, j in s.supports((t+4) % 20, p))
                   for p in range(len(s.components[(t+4) % 20]))}
        require(rotated == {frozenset(s.supports(t, p)) for p in range(len(s.components[t]))},
                "rotation of the available component choices")
    groups = Counter()
    histogram = Counter()
    for times in combinations(range(20), 3):
        if any(tuple(sorted((t+i) % 20 for t in times)) < times for i in (4, 8, 12, 16)):
            continue
        matrix = s.matrix(times)
        if any(not any(row) for row in matrix):
            histogram["zero"] += 1
            continue
        deductions, last = core(matrix)
        histogram[len(deductions)] += 1
        sites = sorted(set(last + [v for step in deductions for v in step]))
        groups[coordinates([matrix[i] for i in sites])] += 1
    print("triple orbits by elimination depth", dict(histogram))
    print("distinct systems", len(groups), "by rank",
          dict(Counter(len(group[0]) for group in groups)))
    require(sum(histogram.values())*5 == 1140, "all triples")
    coeffs = list(map(int, "1000011211001021111122100020000"))
    s.restore([0, 1, 12, 16], coeffs)
    print("four inputs suffice")
    return groups


def fails(forms, mask):
    return any(sum(c*(1 if mask & (1 << i) else -1) for i, c in enumerate(row)) % 3 == 0
               for row in forms)


if __name__ == "__main__":
    positive(swirl.edges(), swirl.fields())
    for n in (0, 1):
        positive(spin.read_graph(n), spin.fields(n))
    for forms in reductions():
        require(all(fails(forms, m) for m in range(1 << len(forms[0]))), "three inputs fail")
