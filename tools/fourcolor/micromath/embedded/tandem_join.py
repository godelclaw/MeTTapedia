"""Joining the possible end colours of two wings for one common centre."""

from argparse import ArgumentParser
from pathlib import Path

from midpoint import prove_laws
from phase_splice_law import decode
from port_laws import measure
from readback import require
from rim_floor import Rim


class Join(Rim):
    """The first and second four bits encode two sets of colours."""

    def __init__(self, terms, name):
        super().__init__(terms, name)
        left = list(range(2, 6))
        right = list(range(6, 10))
        union = [self.any(pair) for pair in zip(left, right, strict=True)]
        nonempty = self.both(self.any(left), self.any(right))
        condition = self.both(nonempty, self.at_least(union, 2))
        witness = self.any([self.both(a, b)
                            for i, a in enumerate(left)
                            for j, b in enumerate(right) if i != j])
        if name == "choose":
            self.finish([condition, -witness])
            self.control = terms.neg(self.sym(self.both(nonempty, -witness)))
        elif name == "recover":
            self.finish([witness, -condition])
        else:
            raise ValueError(name)


def inspect(raw, cases):
    read, neg, parts, full = decode(raw, cases, 20)
    # Check every input, including independence of the unused bits.
    repeat = full // ((1 << 256)-1)
    condition = witness = 0
    for code in range(256):
        a = {i for i in range(4) if code >> i & 1}
        b = {i for i in range(4) if code >> (4+i) & 1}
        if a and b and len(a | b) > 1:
            condition |= 1 << code
        if any(b - {x} for x in a):
            witness |= 1 << code
    for case, (a, b) in zip(cases, [(condition, witness), (witness, condition)], strict=True):
        x, y = parts(neg(case.goal))
        require(read(x) == a*repeat, case.n + " hypothesis")
        require(read(y) == full ^ (b*repeat), case.n + " failure")
        require(read(case.goal) == full, "join implication")
    require(read(cases[0].control) != full, "equal singleton sets must fail")


def main(um, bridge, dk, folder):
    def cases(terms):
        return [Join(terms, name) for name in ("choose", "recover")]

    prove_laws(um, bridge, dk, folder, 5, cases, inspect, lambda laws: laws[0].control)
    measure(um, folder)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    for name in ("micromath", "curriculum", "dk", "output"):
        parser.add_argument(name, type=lambda s: Path(s).resolve())
    args = parser.parse_args()
    main(args.micromath, args.curriculum, args.dk, args.output)
