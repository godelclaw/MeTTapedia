"""Three local counting steps for a triangulation with at most three sevens."""

from argparse import ArgumentParser
from pathlib import Path

from layer_laws import Law
from midpoint import prove_laws
from phase_splice_law import decode
from port_laws import measure
from readback import require


class Frontier(Law):
    """Two separated losses each have two distinct corners among three sevens."""

    def __init__(self, terms):
        super().__init__(terms, "frontier")
        left, right = range(2, 5), range(5, 8)

        def two(bits):
            return self.any([self.both(bits[i-1], x) for i, x in enumerate(bits)])

        shared = self.any([self.both(x, y) for x, y in zip(left, right)])
        self.finish([self.both(two(left), two(right)), -shared])
        weak = self.both(two(left), self.any(right))
        self.control = terms.neg(self.sym(self.both(weak, -shared)))


class Hexagon(Law):
    """Opposite a large neighbour there are at most two nonconsecutive requests."""

    def __init__(self, terms):
        super().__init__(terms, "hexagon")
        sites = list(range(2, 8))
        invalid = [sites[i] for i in (0, 1, 5)]
        invalid += [self.both(sites[i-1], x) for i, x in enumerate(sites)]
        ge = [1] + [-1]*3
        for bit in sites:
            for j in range(3, 0, -1):
                ge[j] = self.any([ge[j], self.both(bit, ge[j-1])])
        self.finish([-self.any(invalid), ge[3]])


class Pairing(Law):
    """The three undirected edges cannot give every vertex degree one."""

    def __init__(self, terms):
        super().__init__(terms, "pairing")
        ab, bc, ca = range(2, 5)
        self.finish([self.both(self.xor(ab, ca), self.xor(ab, bc)), self.xor(bc, ca)])


def inspect(raw, cases):
    read, neg, parts, full = decode(raw, cases)
    pairs = [tuple(map(read, parts(neg(c.goal)))) for c in cases]
    for code in range(1024):
        flags = [code >> i & 1 for i in range(6)]
        a, b = flags[:3], flags[3:]
        ab, bc, ca = a
        expected = [
            (min(sum(a), sum(b)) >= 2, not any(x*y for x, y in zip(a, b))),
            (not (flags[0] or flags[1] or flags[5] or flags[3]*(flags[2]+flags[4])),
             sum(flags) > 2),
            (ab+ca == ab+bc == 1, bc+ca == 1),
        ]
        for c, (x, y), (want, bad) in zip(cases, pairs, expected):
            require((x >> code) & 1 == want, c.n + " premise")
            require((y >> code) & 1 == bad, c.n + " failure")
    require(all(read(c.goal) == full for c in cases), "three deductions")
    require(read(cases[0].control) != full, "second frontier with one corner")


def main(um, bridge, dk, folder):
    def cases(terms):
        return [Frontier(terms), Hexagon(terms), Pairing(terms)]

    prove_laws(um, bridge, dk, folder, 4, cases, inspect, lambda laws: laws[0].control)
    measure(um, folder)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    for name in ("micromath", "curriculum", "dk", "output"):
        parser.add_argument(name, type=lambda s: Path(s).resolve())
    args = parser.parse_args()
    main(args.micromath, args.curriculum, args.dk, args.output)
