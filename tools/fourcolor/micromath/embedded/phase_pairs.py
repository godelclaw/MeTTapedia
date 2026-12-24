"""Four endpoints in one partition, with two optional links.

Each endpoint has a two-bit component label. This suffices even in
a large graph because only the components meeting an endpoint matter.
A link joins whole classes, including every other port in either class.
"""

from argparse import ArgumentParser
from itertools import product
from pathlib import Path
from struct import iter_unpack, unpack_from
import shutil

from compose import link
from layer_laws import Law
from midpoint import prove_laws
from pentagon_laws import wrong_projection
from port_laws import measure
from readback import require
from reindex import Reindex
from replay import rejected, verify
from ring_paths import unpack


PAIRINGS = (((0, 1), (2, 3)), ((0, 2), (1, 3)), ((0, 3), (1, 2)))


class Balance(Law):
    def __init__(self, terms, number, links):
        super().__init__(terms, f"pairing{number}")
        self.links = links
        labels = [(i, i+1) for i in range(2, 10, 2)]

        def equal(a, b):
            return self.both(-self.xor(a[0], b[0]), -self.xor(a[1], b[1]))

        def merge(pair, src, dst, enable):
            use = self.both(enable, equal(pair, src))
            return tuple(self.both(self.any([-use, y]), self.any([use, x]))
                         for x, y in zip(pair, dst, strict=True))

        for enable, (i, j) in enumerate(links, 10):
            labels = [merge(p, labels[j], labels[i], enable) for p in labels]
        self.labels = labels
        self.pairs = [self.both(equal(labels[i], labels[j]), equal(labels[k], labels[l]))
                      for (i, j), (k, l) in PAIRINGS]
        self.odd = []
        for r in ((-1, -1), (-1, 1), (1, -1), (1, 1)):
            a, b, c, d = (equal(p, r) for p in labels)
            self.odd.append(self.xor(self.xor(a, b), self.xor(c, d)))
        balanced, paired = -self.any(self.odd), self.any(self.pairs)
        self.finish([self.any([balanced, paired]), -self.both(balanced, paired)])

    def wires(self):
        return [self.sym(i) for pair in self.labels for i in pair] + [self.sym(10), self.sym(11)]


def readback(raw, cases):
    end = 24 + 32*unpack_from("<Q", raw, 16)[0]
    goal = unpack_from("<QQQ", raw, end)[2]
    definitions = list(iter_unpack("<4Q", raw[24 + 32*22:end]))
    require(goal == cases[0].terms.conjoin([c.goal for c in cases]), "root")
    require(len({c.goal for c in cases}) == 4, "distinct partitions")
    for bits in product(range(2), repeat=10):
        val = unpack(bits, definitions)
        labels = [2*x+y for x, y in zip(bits[:8:2], bits[1:8:2], strict=True)]
        for c in cases:
            # Close the equivalence relation independently of the circuit's names.
            adj = [{j for j in range(4) if x == labels[j]} for x in labels]
            for enable, (i, j) in zip(bits[8:], c.links):
                if enable:
                    adj[i].add(j)
                    adj[j].add(i)
            for k in range(4):
                for i in range(4):
                    if k in adj[i]:
                        adj[i].update(adj[k])
            actual = [2*val[c.sym(x)]+val[c.sym(y)] for x, y in c.labels]
            require(adj == [{j for j in range(4) if x == actual[j]} for x in actual],
                    "lost a shared endpoint")
            require([val[c.sym(t)] for t in c.pairs] ==
                    [all(j in adj[i] for i, j in p) for p in PAIRINGS], "pairing")
            require([val[c.sym(t)] for t in c.odd] ==
                    [actual.count(i) % 2 for i in range(4)], "component parity")
            require(val[c.goal] and not val[c.bad], "failed equivalence")
        require(val[goal], "failed conjunction")
        if labels == [0, 1, 1, 0]:
            require(not val[cases[0].broken], "the third pairing is essential")


def main(um, bridge, dk, folder):
    direct, shared = folder / "direct", folder / "shared"
    cases = []
    transport = None

    def make(terms):
        nonlocal transport
        cases.extend(Balance(terms, i, p) for i, p in enumerate(((), *PAIRINGS)))
        c = cases[0]
        c.broken = terms.neg(c.sym(c.xor(-c.any(c.odd), c.any(c.pairs[:2]))))
        transport = Reindex(terms, ((c.goal, t.goal, t.wires()) for t in cases[1:]))
        return cases

    prove_laws(um, bridge, dk, direct, 4, make, readback, lambda cs: cs[0].broken)
    shared.mkdir()
    for name in ("join", "challenge.umd", "all.umd"):
        shutil.copy2(direct / name, shared / name)
    c = cases[0]
    (shared / c.n).mkdir()
    shutil.copy2(direct / c.n / "proof.ump", shared / c.n / "proof.ump")
    root = c.terms.conjoin([t.goal for t in cases])
    require(c.terms.dump(root) == (shared / "challenge.umd").read_bytes(), "same target")
    steps = link(bridge, dk, shared, cases[:1], root, derived=transport)
    print(steps, "linking instructions", verify(um, shared, shared / "all.ump"))
    rejected(um, direct / "broken", shared / "all.ump")
    wrong_projection(um, shared, steps)
    for output in (direct, shared):
        measure(um, output)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    for argument in ("micromath", "curriculum", "dk", "output"):
        parser.add_argument(argument, type=lambda s: Path(s).resolve())
    args = parser.parse_args()
    main(args.micromath, args.curriculum, args.dk, args.output)
