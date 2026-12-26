"""What reaches the boundary after a heptagon exchange turns.

The old triple, new triple and three received phase differences are
all ordered root, first leaf, second leaf. The last input is the
common phase at the two ordinary arms. The exceptional arm arrives
at one of the three terminals. Its phase is the opposite one.
"""

from argparse import ArgumentParser
from pathlib import Path

from layer_laws import Law
from midpoint import prove_laws
from phase_splice_law import decode
from port_laws import measure
from readback import require


class Bend(Law):
    def __init__(self, terms, k):
        super().__init__(terms, ("root", "first", "second")[k])
        require(len(terms.inputs) == 10, "three triples and the common phase")
        old, new, phase = range(2, 5), range(5, 8), range(8, 11)
        common = 11
        blocked = self.both(self.xor(old[0], old[1]), self.xor(old[0], old[2]))
        matches = [-self.xor(new[0], new[i]) for i in (1, 2)]
        carried = -self.any(self.xor(self.xor(u, v), t)
                            for u, v, t in zip(old, new, phase, strict=True))
        arms = [self.xor(t, common) for t in phase]
        here = -self.any(-t if i == k else t for i, t in enumerate(arms))
        wrong = self.any(-t if k in (0, i) else t for i, t in enumerate(matches, 1))
        self.fields = list(map(self.sym, (blocked, carried, here, wrong, *matches)))
        self.finish([blocked, carried, here, wrong])
        if k == 1:
            # Forgetting which leaf the exceptional arm reaches is unsound.
            self.broken = terms.neg(terms.conjoin(
                [self.sym(t) for t in (blocked, carried, here, -matches[1])]))


def readback(raw, cases):
    read, neg, parts, full = decode(raw, cases)

    def inputs(goal):
        a, b = parts(neg(goal))
        return [*parts(a), *parts(b)]

    for k, case in enumerate(cases):
        require(inputs(case.goal) == case.fields[:4], "ordered phase law")
        got = list(map(read, case.fields))
        for word in range(1024):
            old, new, phase = ((word >> i) & 7 for i in (0, 3, 6))
            common = 7 if word & 512 else 0
            offers = tuple((new & 1) == ((new >> j) & 1) for j in (1, 2))
            expected = (old in (1, 6), old ^ new == phase, phase ^ common == 1 << k,
                        offers != ((True, True), (True, False), (False, True))[k], *offers)
            require(tuple((t >> word) & 1 for t in got) == expected, "terminal bits")
        require((got[0] & got[1] & got[2]).bit_count() == 4, "live inputs")
        require(read(case.goal) == full, "both matches")
    require((read(cases[1].broken) ^ full).bit_count() == 4, "wrong leaf")


def main(um, bridge, dk, folder):
    prove_laws(um, bridge, dk, folder, 4,
               lambda t: [Bend(t, k) for k in range(3)], readback, lambda cs: cs[1].broken)
    measure(um, folder)



if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    for name in ("micromath", "curriculum", "dk", "output"):
        parser.add_argument(name, type=lambda s: Path(s).resolve())
    args = parser.parse_args()
    main(args.micromath, args.curriculum, args.dk, args.output)
