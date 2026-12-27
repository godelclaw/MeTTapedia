"""Short witnesses for the absence of two adjacent free sectors on a decagon."""

from argparse import ArgumentParser
from pathlib import Path

from layer_laws import Law
from midpoint import prove_laws
from phase_splice_law import decode
from port_laws import measure
from readback import require


# Five rotations of each pattern. A rotation moves two positions.
BLOCKS = ((0, 4), (0, 5), (0, 3, 7), (1, 3, 7))


class Decagon(Law):
    def __init__(self, terms, name):
        super().__init__(terms, name)
        require(len(terms.inputs) == 10, "decagon size")

        def all_of(bits):
            return -self.any([-v for v in bits])

        def site(i):
            return 2 + i % 10

        closed = all_of(self.any([site(i+j) for j in range(5)]) for i in range(0, 10, 2))

        def contains(pattern):
            return self.any([all_of(site(i+j) for j in pattern) for i in range(0, 10, 2)])

        cases = list(map(contains, BLOCKS))
        witness = self.any(cases)
        if name == "detect":
            self.broken = terms.neg(terms.conjoin([self.sym(closed), self.sym(-self.any(cases[:-1]))]))
            self.finish([closed, -witness])
        else:
            self.finish([witness, -closed])
        self.fields = list(map(self.sym, (closed, witness, *cases)))


def readback(raw, cases):
    read, neg, parts, full = decode(raw, cases)
    require(tuple(s.n for s in cases) == ("detect", "exclude"), "two directions")
    for case in cases:
        fields = list(map(read, case.fields))
        require(parts(neg(case.goal)) == tuple(map(case.sym, case.constraints)), "formula")
        broken = total = 0
        for word in range(1024):
            marked = {i for i in range(10) if word >> i & 1}
            blocked = {i for i in range(5)
                       if {(2*i+j) % 10 for j in range(3)} & marked}
            closed = all(i in blocked or (i+1) % 5 in blocked for i in range(5))
            present = [any({(i+j) % 10 for j in pattern} <= marked for i in range(0, 10, 2))
                       for pattern in BLOCKS]
            expected = (closed, any(present), *present)
            require(tuple(r >> word & 1 for r in fields) == expected, "ring semantics")
            total += closed
            if closed and not any(present[:-1]):
                broken |= 1 << word
        require(0 < total < 1024 and read(case.goal) == full, "both branches realized")
        if case.n == "detect":
            require(read(case.broken) ^ full == broken != 0, "missing three-site pattern")
            print("blocked masks", total, "failures after omission", broken.bit_count())


def main(um, bridge, dk, folder):
    prove_laws(um, bridge, dk, folder, 4,
               lambda t: [Decagon(t, name) for name in ("detect", "exclude")],
               readback, lambda cs: cs[0].broken)
    measure(um, folder)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    for name in ("micromath", "curriculum", "dk", "output"):
        parser.add_argument(name, type=lambda s: Path(s).resolve())
    args = parser.parse_args()
    main(args.micromath, args.curriculum, args.dk, args.output)
