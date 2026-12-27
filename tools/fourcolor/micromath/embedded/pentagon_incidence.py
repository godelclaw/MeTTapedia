"""Two cyclic bounds on the incidences of pentagons and large vertices."""

from argparse import ArgumentParser
from pathlib import Path

from layer_laws import Law
from midpoint import prove_laws
from phase_splice_law import decode
from port_laws import measure
from readback import require


class Five(Law):
    """Two marked edges must meet. Three consecutive edges are free."""

    def __init__(self, terms):
        super().__init__(terms, "five")
        e = list(range(2, 7))
        meets = -self.any([self.both(t, e[i-2]) for i, t in enumerate(e)])
        triple = self.any([self.both(-t, self.both(-e[i-1], -e[i-2])) for i, t in enumerate(e)])
        self.finish([meets, -triple])


class Seven(Law):
    """Without a marked triple, at most four positions are marked."""

    def __init__(self, terms):
        super().__init__(terms, "seven")
        m = list(range(2, 9))
        triple = self.any([self.both(t, self.both(m[i-1], m[i-2])) for i, t in enumerate(m)])
        # ge[j] says the scanned prefix has at least j marks.
        ge = [1] + [-1]*5
        for bit in m:
            for j in range(5, 0, -1):
                ge[j] = self.any([ge[j], self.both(bit, ge[j-1])])
        self.finish([-triple, ge[5]])
        self.control = terms.neg(self.sym(self.both(-triple, ge[4])))


def inspect(raw, cases):
    read, neg, parts, full = decode(raw, cases)
    (meets, missing), (legal, excess) = [tuple(map(read, parts(neg(c.goal)))) for c in cases]
    for bits in range(1024):
        e = [i for i in range(5) if bits >> i & 1]
        ok = all((i-j) % 5 in (0, 1, 4) for i in e for j in e)
        require((meets >> bits) & 1 == ok, "pentagon edge intersection")
        row = format(bits & 31, "05b")
        require((missing >> bits) & 1 == ("000" not in row + row[:2]), "free run")
        row = format(bits & 127, "07b")
        require((legal >> bits) & 1 == ("111" not in row + row[:2]), "no three endings")
        require((excess >> bits) & 1 == (row.count("1") >= 5), "heptagon bound")
    require(all(read(c.goal) == full for c in cases), "cyclic incidence bounds")
    require(read(cases[1].control) != full, "three instead of four")


def main(um, bridge, dk, folder):
    def cases(terms):
        return [Five(terms), Seven(terms)]

    prove_laws(um, bridge, dk, folder, 4, cases, inspect, lambda laws: laws[1].control)
    measure(um, folder)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    for name in ("micromath", "curriculum", "dk", "output"):
        parser.add_argument(name, type=lambda s: Path(s).resolve())
    args = parser.parse_args()
    main(args.micromath, args.curriculum, args.dk, args.output)
