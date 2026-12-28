"""Exact test for transferring a restoration through a change in the forbidden colours."""

from argparse import ArgumentParser
from pathlib import Path

from midpoint import prove_laws
from phase_splice_law import decode
from port_laws import measure
from readback import require
from rim_floor import Rim


class Shorten(Rim):
    """Four bits each for old and new forbidden sets and old and new continuations."""

    def __init__(self, terms, name):
        super().__init__(terms, name)
        old, new, first, last = (range(i, i+4) for i in (2, 6, 10, 14))

        def match(block, allow):
            return self.any([self.both(-x, y) for x, y in zip(block, allow, strict=True)])

        def contained(x, y):
            return -match(y, x)

        stable = contained(new, old)
        relax = contained(first, last)
        source = match(old, first)
        target = match(new, last)
        if name == "transfer":
            self.finish([self.all_of([stable, relax, source]), -target])
            self.control = terms.neg(self.sym(self.all_of([relax, source, -target])))
        elif name == "separate":
            # Use the newly forbidden colours as both continuations.
            delta = [self.both(y, -x) for x, y in zip(old, new, strict=True)]
            self.finish([-stable, -self.both(match(old, delta), -match(new, delta))])
        else:
            raise ValueError(name)


def inspect(raw, cases):
    read, neg, parts, full = decode(raw, cases, 20)
    tables = [bytearray(8192) for _ in range(4)]
    for code in range(65536):
        f, g, p, q = ((code >> i) & 15 for i in (0, 4, 8, 12))
        a = {c for c in range(4) if (p & ~f) >> c & 1}
        b = {c for c in range(4) if (q & ~g) >> c & 1}
        separated = any(f & (1 << c) == 0 and g & (1 << c) for c in range(4))
        for table, bit in zip(tables, (not (g & ~f or p & ~q) and a, not b,
                                        bool(g & ~f), not separated), strict=True):
            if bit:
                table[code >> 3] |= 1 << (code & 7)
    for i, law in enumerate(cases):
        for j, part in enumerate(parts(neg(law.goal))):
            expected = int.from_bytes(tables[2*i+j]*16, "little")
            require(read(part) == expected, law.n + " operand")
        require(read(law.goal) == full, law.n)
    # The only candidate, colour 3, becomes forbidden when a flank changes.
    code = 7 | (11 << 4) | (8 << 8) | (8 << 12)
    require(not (read(cases[0].control) >> code & 1), "changed flank must fail")


def main(um, bridge, dk, folder):
    def cases(terms):
        return [Shorten(terms, name) for name in ("transfer", "separate")]

    prove_laws(um, bridge, dk, folder, 5, cases, inspect, lambda laws: laws[0].control)
    measure(um, folder)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    for name in ("micromath", "curriculum", "dk", "output"):
        parser.add_argument(name, type=lambda s: Path(s).resolve())
    args = parser.parse_args()
    main(args.micromath, args.curriculum, args.dk, args.output)
