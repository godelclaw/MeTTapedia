"""How three contacts can cover five slots and just fit a seven-cycle."""

from argparse import ArgumentParser
from pathlib import Path

from midpoint import prove_laws
from phase_splice_law import decode
from port_laws import measure
from readback import require
from rim_margin import Count


class Contacts(Count):
    """The first n bits select singletons, the next n pairs ending at i."""

    def __init__(self, terms, name):
        super().__init__(terms, name)
        n = {"demand": 5, "capacity": 7}[name]
        one = list(range(2, n+2))
        two = list(range(n+2, 2*n+2))
        if name == "demand":
            full = -self.any([-self.any([one[i], two[i], two[(i+1) % n]])
                              for i in range(n)])
            self.finish([full, -self.at_least(one + two, 3)])
        else:
            end = [self.any([one[i], two[i]]) for i in range(n)]
            collisions = [self.both(one[i], two[i]) for i in range(n)]
            collisions += [self.both(end[i-1], two[i]) for i in range(n)]
            strip = [self.both(end[i-1], one[i]) for i in range(n)]
            four = self.at_least(one + two, 4)
            self.finish([-self.any(collisions + strip), four])
            self.control = terms.neg(self.sym(self.both(-self.any(collisions), four)))


def obligations(code):
    for n in (5, 7):
        single = [i for i in range(n) if code >> i & 1]
        pairs = [i for i in range(n) if code >> (n+i) & 1]
        ends = single + pairs
        covered = ends + [(i-1) % n for i in pairs]
        if n == 5:
            yield len(set(covered)) == 5, len(ends) < 3
        else:
            free = len(set(covered)) == len(covered)
            strip = any((i+1) % n in single for i in ends)
            yield free and not strip, len(ends) > 3


def inspect(raw, cases):
    read, neg, parts, full = decode(raw, cases, 20)
    # The operands have period 2^14. Check this too, covering all pad bits.
    period = (1 << (1 << 14))-1
    repeat = full // period
    expected = [[0, 0] for _ in cases]
    for code in range(1 << 14):
        for row, pair in zip(expected, obligations(code), strict=True):
            for i, value in enumerate(pair):
                row[i] |= value << code
    for case, (a, b) in zip(cases, expected, strict=True):
        x, y = parts(neg(case.goal))
        require(read(x) == a*repeat, case.n + " hypothesis")
        require(read(y) == b*repeat, case.n + " alternatives")
        require(read(case.goal) == full, "rim implication")
    require(read(cases[1].control) != full, "omitting the strip exclusion must fail")


def main(um, bridge, dk, folder):
    def cases(terms):
        return [Contacts(terms, name) for name in ("demand", "capacity")]

    prove_laws(um, bridge, dk, folder, 5, cases, inspect, lambda laws: laws[1].control)
    measure(um, folder)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    for name in ("micromath", "curriculum", "dk", "output"):
        parser.add_argument(name, type=lambda s: Path(s).resolve())
    args = parser.parse_args()
    main(args.micromath, args.curriculum, args.dk, args.output)
