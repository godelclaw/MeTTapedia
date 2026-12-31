"""Slide three positions of an induced six-cycle to expose a seven-cycle.

Rebuild the colour sets of the contracted caps, the allowed component
returns and every simultaneous restoration. Micromath checks that the
two original supports intersect. The sphere geometry is proved in Lean.
"""

from argparse import ArgumentParser
from itertools import product
from pathlib import Path
import sys

from ear_law import COLOURS, NAMES, RIM, canonical, inspect, returns, table, word
from layer_laws import Law
from midpoint import prove_laws
from port_laws import measure
from readback import require


SEVEN = sorted({canonical(w) for w in product(COLOURS, repeat=7)
                if all(w[i] != w[i-1] for i in range(7))})
EDGES = RIM + [(6, i) for i in (0, 1, 2, 3)] + [(7, i) for i in (3, 4, 5, 0)] + [(6, 7)]


def answers(shift, code):
    f = list(map(int, f"{code:08d}"))
    require(shift in range(6) and len(f) == 8 and max(f) < 8, "eight-site cap")
    require(all(f[i] != f[j] for i, j in RIM), "visible ring")
    require(all(f[r] == r and (i == r or (i, r) in EDGES or (r, i) in EDGES)
                for i, r in enumerate(f)), "star contractions")
    return {n for n in NAMES if any(
        all((v[i] == v[j]) == (f[i] == f[j]) for i, j in EDGES)
        for t in product(COLOURS, repeat=2) for v in [word(n)[shift:] + word(n)[:shift] + t])}


def fits(n, m, c):
    t, u = word(n), word(c)
    w = u + t[4:]
    return (len(u) == 3 and set(u).issubset(COLOURS) and canonical(w) == m and
            all(w[i] != w[j] for i, j in RIM) and
            all(u[i] not in t[i:i+2] for i in range(3)))


def clauses():
    require(NAMES == table("HexEarNames", "names") and len(NAMES) == 31 and
            len(SEVEN) == 91, "proper word orbits")
    jobs = table("HexLayerRows", "jobs")
    hit = table("HexLayerAnchor", "seeds")
    inside, outside = (table("HexLayerTurns", k) for k in ("inside", "outside"))
    links = table("HexLayerProjection", "transfers")
    require([len(t) for t in (jobs, hit, inside, outside, links)] == [21, 30, 89, 153, 123],
            "request counts")
    for j, code, allowed in jobs:
        require(set(allowed) == answers(j, code), "contracted cap answers")
    require(set(hit) == {n for n in SEVEN if word(n)[1] == word(n)[6]}, "path contraction")
    for moves, domain in ((inside, NAMES), (outside, SEVEN)):
        for n, d, i, allowed in moves:
            require(set(allowed) == returns(n, d, i, domain), "opposite returns")
    for n, m, c in links:
        require(fits(n, m, c), "joint extension")

    x, y = ({n: offset+i for i, n in enumerate(NAMES)} for offset in (2, 33))
    h = {n: 64+i for i, n in enumerate(SEVEN)}
    yield [h[n] for n in hit]
    for side in (x, y):
        for _, _, allowed in jobs:
            yield [side[n] for n in allowed]
        for n, _, _, allowed in inside:
            yield [-side[n], *(side[m] for m in allowed)]
    for n, _, _, allowed in outside:
        yield [-h[n], *(h[m] for m in allowed)]
    for n, m, _ in links:
        yield [-h[n], x[m]]
    for n in NAMES:
        yield [-x[n], -y[n]]


def two_sites():
    """A support model for the same inference rules with just two sites exposed.

    The third new position is now followed immediately by old position 2.
    Compute all possible restorations before imposing any exchange tests.
    This checks logical insufficiency, without positing a realizing disk.
    """
    x = {121213, 121232, 121234, 121323, 121324, 121342, 123123, 123124,
         123132, 123134, 123142, 123212, 123213, 123214, 123234, 123412}
    y = set(NAMES) - x

    def close(domain, support):
        rules = []
        for n in support:
            w = word(n)
            for d in (1, 2, 3):
                for i in range(len(w)):
                    if w[i] ^ w[i-1] != d:
                        rules.append((n, returns(n, d+1, (i-1) % len(w), domain)))
        active = set(support)
        while True:
            bad = {n for n, replies in rules if n in active and active.isdisjoint(replies)}
            if not bad:
                return active
            active -= bad

    for side in (x, y):
        require(close(NAMES, side) == side, "all six-cycle returns")
        for j, code, _ in table("HexLayerRows", "jobs"):
            require(side & answers(j, code), "all two-pole queries")
    extend = {}
    for n in SEVEN:
        t = word(n)
        extend[n] = {canonical(w) for a, b in product(COLOURS, repeat=2)
                     for w in [(a, b) + t[3:]] if all(w[i] != w[j] for i, j in RIM)
                     and a not in t[:2] and b not in t[1:3]}
    h = close(SEVEN, {n for n in SEVEN if extend[n] <= x})
    require(any(word(n)[1] == word(n)[6] for n in h), "required path tie")
    require(set().union(*(extend[n] for n in h)) == x, "exact restoration")
    require((len(x), len(y), len(h)) == (16, 15, 47), "two-site obstruction")
    print("two-site model", len(x), len(y), len(h), "disjoint original supports")


class Layer(Law):
    def __init__(self, terms):
        super().__init__(terms, "layer")
        require(len(terms.inputs) == 165, "three independent word supports")
        self.finish([self.any(row) for row in clauses()])
        require(len(self.constraints) == 528, "signed clauses")
        self.missing = terms.neg(terms.conjoin([self.sym(t) for t in self.constraints[1:]]))


def main(um, bridge, dk, folder):
    two_sites()
    prove_laws(um, bridge, dk, folder, 10, lambda t: [Layer(t)],
               lambda raw, cases: inspect(raw, cases, 165, lambda _: clauses()),
               lambda cases: cases[0].missing)
    # A single proof needs no join. Load the checked stream reader directly.
    sys.path.insert(0, str(bridge))
    measure(um, folder)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    for argument in ("micromath", "curriculum", "dk", "output"):
        parser.add_argument(argument, type=lambda s: Path(s).resolve())
    args = parser.parse_args()
    main(args.micromath, args.curriculum, args.dk, args.output)
