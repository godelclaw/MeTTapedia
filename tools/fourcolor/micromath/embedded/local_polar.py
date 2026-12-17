"""What a fixed polar cap forces, and how to get past it.

The stock proof covers one rung, the cost of a cut, and a join of two
periodic rows including the change of period. The source induction and
the global schedules are in Lean. The extra controls below construct
the graphs and enumerate only very short tubes.
"""

from argparse import ArgumentParser
from pathlib import Path

import networkx as nx

from augment import check
from layer_laws import Law, inspect
from midpoint import prove_laws
from replay import rejected


FAST = ('110001', '101010', '111100', '011000')
SLOW = ('110001', '101010', '011100')


class Polar(Law):
    def __init__(self, terms, name):
        super().__init__(terms, name)
        a, b, x, y, m, t, u, v, _, _ = range(2, 12)
        xor, both, some = self.xor, self.both, self.any
        if name == 'relay':
            # a is the free pole. The exterior sends sign b at the
            # unmatched incoming wire. The x end of the rung is held.
            # t,u,v record the rung and the two other edges at y.
            self.finish([xor(a, b), m, -both(m, t), -u, some((u, xor(b, y))),
                         some((t, xor(x, y))), some((xor(a, y), t, u, v)),
                         some((-v, -xor(a, x)))])
        elif name == 'tariff':
            # A split in the incoming pair must either persist or
            # cost at least one change.
            self.finish([xor(a, b), -some((xor(a, x), xor(b, y), xor(x, y)))])
        elif name == 'separate':
            # Exactly one intact rung cannot give a pair of marked
            # incoming wires at any rung of the next row.
            left, right = [a, b, x], [y, m, t]
            self.finish([-xor(a, y), -xor(b, m), -xor(x, t),
                         some(left), -some((both(a, b), both(b, x), both(x, a))),
                         some(both(right[i], left[(i+1) % 3]) for i in range(3))])
        elif name == 'periods':
            # a,b index the current phase. x selects the four-step
            # period, y switches from four to three on the join.
            phases = [both(i, j) for i in (-a, a) for j in (-b, b)]

            def reads(words, col, shift):
                return some(s for r, s in enumerate(phases)
                            if words[(r+shift) % len(words)][col] == '1')

            def select(k, f, g):
                return some((both(k, f), both(-k, g)))

            old, new = [], []
            for j in range(6):
                old.append(select(x, reads(FAST, j, 0), reads(SLOW, j, 0)))
                new.append(select(y, 1 if SLOW[0][j] == '1' else -1,
                                  select(x, reads(FAST, j, 1), reads(SLOW, j, 1))))
            after = both(x, -y)
            invalid = []
            for j in range(3):
                # The only optional rung is zero, matched just in
                # the four-step word. Both ends select it together.
                for row, tag in ((old, x), (new, after)):
                    invalid.append(both(-xor(row[j], row[j+3]), -tag if j == 0 else 1))
                invalid.append(-xor(old[(j+1) % 3], new[j+3]))
            # At the join, the new left endpoint is the moving vacancy.
            # So the intervening rail is absent on both sides.
            invalid.extend((xor(-x, both(-after, -y)), both(x, -xor(old[3], new[0]))))
            self.finish([some((x, -phases[3])), some((-y, both(x, phases[3]))),
                         some(invalid)])
        else:
            raise ValueError(name)

    def inspect(self, val, bits):
        a, b, x, y, m, t, u, v = bits[:8]
        if self.n == 'relay':
            return [a != b, m, m+t <= 1, not u, u or b != y, t or x != y,
                    a != y or t+u+v > 0, not v or a == x]
        if self.n == 'tariff':
            return [a != b, a == x and b == y and x == y]
        if self.n == 'separate':
            return [a == y, b == m, x == t, a+b+x > 0, a+b+x <= 1,
                    y*b+m*x+t*a > 0]
        phase = 2*a+b
        mode = FAST if x else SLOW
        first = mode[phase % len(mode)]
        last = SLOW[0] if y else mode[(phase+1) % len(mode)]
        ok = (not x) == (not y and not (x and not y))
        for j in range(3):
            ok &= (x and j == 0) or first[j] != first[j+3]
            ok &= (x and not y and j == 0) or last[j] != last[j+3]
            ok &= first[(j+1) % 3] != last[j+3]
        return [x or phase < 3, not y or (x and phase == 3),
                not ok or (x and first[3] == last[0])]


def geometry(n):
    """Regions of a tube with n+1 rows, each of six sites.

    Heights 0 and n+4 are poles. Slots 0..2 are left endpoints
    and 3..5 are right endpoints of a row's three rungs.
    """
    g = nx.Graph()
    north, south = (0, 0), (n+4, 0)
    rail = set()
    for j in range(3):
        g.add_edge(north, (1, j))
        g.add_edge(south, (n+3, j))
        rail.add(((1, j), (2, j)))
        rail.add(((n+2, j+3), (n+3, j)))
        for h in range(2, n+3):
            g.add_edge((h, j), (h, j+3))
            if h < n+2:
                rail.add(((h, j+3), (h+1, j)))
            g.add_edge((h, j+3), (h-1, (j+1) % 3))
        g.add_edge((n+2, (j+1) % 3), (n+3, j))
    g.add_edges_from(rail)
    check(nx.check_planarity(g)[0] and nx.is_connected(g))
    check(len(g) == 6*n+14 and all(d == 3 for _, d in g.degree))
    return g, rail


def eligible(g, m):
    if not nx.is_matching(g, m):
        return False
    h = g.copy()
    h.remove_edges_from(m)
    return nx.is_bipartite(h)


def pinned(n):
    """All matching completions at neutral rank with a fixed pole."""
    g, rail = geometry(n)
    for p in (0, n+4):
        frozen = {e for e in rail if min(abs(h-p) for h, _ in e) == 1}
        check(len(frozen) == 3)
        vacant = set(g) - {(p, 0)} - set().union(*frozen)
        count = good = 0

        def extend(free, pairs, spend):
            nonlocal count, good
            if not free:
                count += 1
                check(not spend)
                if eligible(g, pairs):
                    good += 1
                    check(pairs == rail)
                return
            x = min(free, key=lambda a: (len(free.intersection(g[a])), a))
            for y in free.intersection(g[x]):
                extend(free-{x, y}, pairs | {tuple(sorted((x, y)))}, spend)
            if spend:
                extend(free-{x}, pairs, False)

        extend(vacant, frozen, True)
        check(good == 1)
        print(n+1, 'rows, fixed pole', p, 'tested', count, 'eligible', good)


def schedule(k):
    n = 12*k+1
    g, rail = geometry(n)

    def toggle(seq):
        return {tuple(sorted(p)) for p in zip(seq, seq[1:])}

    north = toggle([(0, 0), (1, 0), (2, 0)])
    south = toggle([(n+2, 3), (n+3, 0), (n+4, 0)])
    borrow = toggle([(1, 0), (2, 0), (3, 5), (4, 2), (4, 5), (5, 2)])
    borrow |= toggle([(0, 0), (1, 1), (2, 1)])

    def step(m, p, count, centre, rank):
        check(eligible(g, p) and len(g)-2*len(p) == rank and len(m ^ p) == count)
        if centre is not None:
            inside = set(nx.single_source_shortest_path_length(g, centre, cutoff=12))
            check(set().union(*(m ^ p)) <= inside)
        return p

    check(eligible(g, rail))
    v = step(rail, rail ^ borrow, 7, (0, 0), 4)
    v = step(v, v ^ south, 2, (n+4, 0), 4)
    s = step(rail, rail ^ north ^ south, 4, None, 2)
    step(v, s, len(borrow ^ north), (0, 0), 2)
    for i in range(k):
        a = 2+12*i
        path = [(h, j) for h in range(a, a+12) for j in (0, 3)] + [(a+12, 0)]
        s = step(s, s ^ toggle(path), 24, (a+6, 0), 2)
    u = [(h, j) for h in [n+1, n+2] for j in (0, 3)]
    step(s, s ^ toggle(u), 3, (n+1, 0), 0)
    check(not eligible(g, rail ^ north))
    print(len(g), 'vertices, neutral and buffered tours checked')


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    for argument in ('micromath', 'curriculum', 'dk', 'output'):
        parser.add_argument(argument, type=lambda s: Path(s).resolve())
    args = parser.parse_args()

    for n in (1, 2, 3):
        pinned(n)
    for k in (1, 2, 7):
        schedule(k)

    def cases(terms):
        return [Polar(terms, n) for n in ('relay', 'tariff', 'separate', 'periods')]

    def controls(proofs):
        # Remove the restriction on the sign of a vacancy. The missing
        # outgoing edge is then permitted at a second vertex of pole sign.
        p = proofs[0]
        bad = args.output / 'extra'
        bad.mkdir()
        cs = p.constraints[:6] + p.constraints[7:]
        weak = p.terms.neg(p.terms.conjoin([p.sym(i) for i in cs]))
        (bad / 'challenge.umd').write_bytes(p.terms.dump(weak))
        rejected(args.micromath, bad, args.output / 'relay/proof.ump')
        return p.sym(p.constraints[0])

    prove_laws(args.micromath, args.curriculum, args.dk, args.output, 4, cases, inspect, controls)
