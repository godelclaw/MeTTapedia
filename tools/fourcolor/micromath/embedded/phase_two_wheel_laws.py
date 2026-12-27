"""Two local steps in comparing consecutive wheels at a pentagon."""

from argparse import ArgumentParser
from pathlib import Path

from layer_laws import Law
from midpoint import prove_laws
from phase_splice_law import decode
from port_laws import measure
from readback import require


class TwoWheels(Law):
    def __init__(self, terms, name):
        super().__init__(terms, name)
        require(len(terms.inputs) == 10, "six positions, seventh control, two flags and orientation")
        site = list(range(2, 9))
        x, y, orientation = range(9, 12)

        def all_of(*args):
            return -self.any([-k for k in args])

        if name == "directions":
            # The centre lies at position 0. No selected neighbour
            # can equal it or be adjacent to it.
            separated = self.any([self.both(site[i], site[(i + j) % 6])
                                  for i in range(6) for j in (2, 3)])
            given = all_of(-site[0], -site[1], -site[5], separated)
            bad = -self.both(site[2], site[4])
        else:
            # At the shared site, x and y record a two-step connection
            # from each wheel's middle position to a large face.
            def test(n):
                left = self.any([self.both(orientation, x), self.both(-orientation, y)])
                right = self.any([self.both(orientation, y), self.both(-orientation, x)])
                return all_of(self.any(site[:n]), -site[0], -site[1], -site[2], -site[n - 1],
                              self.any([-site[3], right]), self.any([-site[n - 2], left]))

            given, bad = test(6), all_of(-x, -y)
            self.broken = terms.neg(terms.conjoin([self.sym(test(7)), self.sym(bad)]))
        self.fields = list(map(self.sym, (given, bad)))
        self.finish([given, bad])


def readback(raw, cases):
    read, neg, parts, full = decode(raw, cases)
    require(tuple(case.n for case in cases) == ("directions", "seam"), "case order")
    for case in cases:
        require(parts(neg(case.goal)) == tuple(case.fields), "statement shape")
        fields = list(map(read, case.fields))
        count = broken = 0
        for word in range(1024):
            sel = {i for i in range(7) if word & (1 << i)}
            flags = [(word >> i) & 1 for i in (7, 8)]
            if not word & 512:
                flags.reverse()

            def valid(n):
                targets = sel & set(range(n))
                if not targets or targets & {0, 1, 2, n - 1}:
                    return False
                return all(flags[j] or not (targets & {(i - 1) % n, (i + 1) % n})
                           for j, i in enumerate((n - 1, 2)))

            if case.n == "directions":
                moving = sel - {6}
                given = moving <= {2, 3, 4} and any(abs(i - j) >= 2 for i in moving for j in moving)
                bad = not {2, 4} <= moving
            else:
                given, bad = valid(6), not any(flags)
                if valid(7) and bad:
                    require(sel == {4}, "opposite direction on the seven")
                    broken |= 1 << word
            require(tuple((r >> word) & 1 for r in fields) == (given, bad), case.n)
            count += given
        require(count > 0 and read(case.goal) == full, "law")
        if case.n == "seam":
            require(read(case.broken) ^ full == broken and broken.bit_count() == 2,
                    "both orientations fail with a seventh position")
        print(case.n, count, "applicable assignments")


def main(um, bridge, dk, folder):
    prove_laws(um, bridge, dk, folder, 4,
               lambda t: [TwoWheels(t, name) for name in ("directions", "seam")],
               readback, lambda cs: cs[1].broken)
    measure(um, folder)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    for name in ("micromath", "curriculum", "dk", "output"):
        parser.add_argument(name, type=lambda s: Path(s).resolve())
    args = parser.parse_args()
    main(args.micromath, args.curriculum, args.dk, args.output)
