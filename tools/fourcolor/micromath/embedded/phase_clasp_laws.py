"""Two orientations ask incompatible things of the same seven-sided face."""

from argparse import ArgumentParser
from pathlib import Path

from layer_laws import Law
from midpoint import prove_laws
from phase_splice_law import decode
from port_laws import measure
from readback import require


ANCHORS = {
    7: (0, 3, 5),
    9: (0, 3, 5, 7),
    10: (0, 3, 5, 8),
    11: (0, 3, 5, 7, 9),
}


class Clasp(Law):
    def __init__(self, terms, n):
        super().__init__(terms, "rim" + str(n))
        require(len(terms.inputs) == 10, "ten inputs")
        self.width = n
        pins = set(ANCHORS[n])
        reverse = {(1 - i) % n for i in pins}
        # Position 3 is an anchor in both orientations. Contact there
        # has no bearing on the set of contacts outside the anchors.
        require(3 in pins & reverse, "common anchor")
        sites = [i for i in range(n) if i != 3]
        contact = {i: k for k, i in enumerate(sites, 2)}

        def clasp(anchors, relabel):
            free = set(range(n)) - anchors
            choices = []
            for i in sorted(free):
                j = (i + 1) % n
                if j in free:
                    # Require precisely these two contacts among the free sites.
                    choices.append(-self.any([(-1 if k in (i, j) else 1) * contact[relabel(k)]
                                              for k in sorted(free)]))
            return self.any(choices)

        first = clasp(pins, lambda i: i)
        second = clasp(reverse, lambda i: i)
        shifted = clasp(reverse, lambda i: (1 - i) % n)
        self.broken = terms.neg(terms.conjoin([self.sym(first), self.sym(shifted)]))
        self.fields = list(map(self.sym, (first, second)))
        self.finish([first, second])


def readback(raw, cases):
    read, neg, parts, full = decode(raw, cases)
    require(tuple(s.width for s in cases) == (7, 9, 10, 11), "rim order")
    for case in cases:
        require(parts(neg(case.goal)) == tuple(case.fields), "statement shape")
        n = case.width
        fields = list(map(read, case.fields))
        # Read the positions in the original cyclic coordinates. Look
        # for a two-element set of consecutive free contacts directly.
        pins = {0, 3, 5, 8} if n == 10 else {0, *range(3, n, 2)}

        def holds(row):
            lost = sorted(row - pins)
            return len(lost) == 2 and lost[1] - lost[0] in (1, n - 1)

        bad = 0
        for word in range(1024):
            row = {i for i in range(n) if i != 3 and word & (1 << (i - int(i > 3)))}
            expected = (holds(row), holds({(1 - i) % n for i in row}))
            require(tuple((r >> word) & 1 for r in fields) == expected, case.n)
            if expected[0]:
                bad |= 1 << word
        require(all(fields) and read(case.goal) == full, "nonvacuous exclusion")
        require(read(case.broken) ^ full == bad != 0, "relabelling the contacts twice")
        print(case.n, "failures after a second reflection", bad.bit_count())


def main(um, bridge, dk, folder):
    prove_laws(um, bridge, dk, folder, 4,
               lambda t: [Clasp(t, n) for n in ANCHORS],
               readback, lambda cs: cs[0].broken)
    measure(um, folder)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    for name in ("micromath", "curriculum", "dk", "output"):
        parser.add_argument(name, type=lambda s: Path(s).resolve())
    args = parser.parse_args()
    main(args.micromath, args.curriculum, args.dk, args.output)
