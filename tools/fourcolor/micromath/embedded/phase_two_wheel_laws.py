"""Find openings at a pentagon and resolve the two surviving boundary sites."""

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
        require(len(terms.inputs) == 10, "ten Boolean input variables")
        site = list(range(2, 9))
        x, y, orientation = range(9, 12)

        def all_of(*args):
            return -self.any([-k for k in args])

        if name == "arms":
            # Flags mark surviving risks at 0,3,5,7,9. The next two
            # assert at most one neighbour besides the shared site.
            a, b, c, d, e, left, right = site
            steps = [-b, self.any([-e, a]), self.any([-c, b, left]), self.any([-d, e, right])]
            given = all_of(-a, *steps)
            bad = self.any([a, b, e, self.both(c, -left), self.both(d, -right)])
            self.broken = terms.neg(terms.conjoin([self.sym(all_of(*steps)), self.sym(bad)]))
        elif name == "spare":
            # Three actual colours, each encoded low bit first.
            def occupied(n):
                def match(j, i):
                    lo, hi = 2 + 2 * j, 3 + 2 * j
                    return self.both(lo if i & 1 else -lo, hi if i & 2 else -hi)
                return all_of(*(self.any([match(j, i) for j in range(n)]) for i in range(4)))

            given, bad = 1, occupied(3)
            self.broken = terms.neg(self.sym(occupied(4)))
        elif name == "openings":
            # A marked position has a path of two edges to a large face.
            several = self.any([self.both(site[i], site[j])
                                for i in range(5) for j in range(i)])
            windows = [self.any([site[(i + j) % 5] for j in (-1, 0, 1, 2)])
                       for i in range(5)]
            given, bad = -several, all_of(*windows)
            self.broken = terms.neg(terms.conjoin([self.sym(bad), self.sym(site[0])]))
        elif name == "directions":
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

            given, bad = test(5 if name == "short" else 6), all_of(-x, -y)
            self.broken = terms.neg(terms.conjoin([self.sym(test(7)), self.sym(bad)]))
        self.fields = list(map(self.sym, (given, bad)))
        self.finish([given, bad])


def readback(raw, cases):
    read, neg, parts, full = decode(raw, cases)
    modes = (("directions", "seam"), ("openings", "short"), ("arms", "spare"))
    require(tuple(case.n for case in cases) in modes, "case order")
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

            if case.n == "arms":
                risk = {i for j, i in enumerate((0, 3, 5, 7, 9)) if j in sel}
                bounded = {i for j, i in enumerate((5, 7), start=5) if j in sel}
                step = (3 not in risk and (9 not in risk or 0 in risk)
                        and (5 not in risk or 3 in risk or 5 in bounded)
                        and (7 not in risk or 9 in risk or 7 in bounded))
                given, bad = 0 not in risk and step, not risk <= bounded
                if step and bad:
                    broken |= 1 << word
            elif case.n == "spare":
                colours = [(word >> (2 * j)) & 3 for j in range(4)]
                given, bad = True, len(set(colours[:3])) == 4
                if len(set(colours)) == 4:
                    broken |= 1 << word
            elif case.n == "openings":
                lit = sel & set(range(5))
                given = len(lit) < 2
                clear = {i for i in range(5) if all((i - j) % 5 in (2, 3) for j in lit)}
                bad = all((i + 1) % 5 not in clear for i in clear)
                if bad and 0 in lit:
                    broken |= 1 << word
            elif case.n == "short":
                given, bad = valid(5), not any(flags)
            elif case.n == "directions":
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
        if case.n == "openings":
            require(read(case.broken) ^ full == broken and broken.bit_count() == 480,
                    "the presence of one marked direction permits additional marks")
        if case.n == "arms":
            require(read(case.broken) ^ full == broken and broken, "omitted first end")
        if case.n == "spare":
            require(read(case.broken) ^ full == broken and broken.bit_count() == 96,
                    "four distinct neighbours may use every colour")
        if case.n == "seam":
            require(read(case.broken) ^ full == broken and broken.bit_count() == 2,
                    "both orientations fail with a seventh position")
        print(case.n, count, "applicable assignments")


def main(um, bridge, dk, folder, openings=False, arms=False):
    names = ("openings", "short") if openings else ("directions", "seam")
    if arms:
        names = ("arms", "spare")
    prove_laws(um, bridge, dk, folder, 4,
               lambda t: [TwoWheels(t, name) for name in names],
               readback, lambda cs: cs[0 if openings or arms else 1].broken)
    measure(um, folder)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    for name in ("micromath", "curriculum", "dk", "output"):
        parser.add_argument(name, type=lambda s: Path(s).resolve())
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--openings", action="store_true")
    mode.add_argument("--arms", action="store_true")
    args = parser.parse_args()
    main(args.micromath, args.curriculum, args.dk, args.output, args.openings, args.arms)
