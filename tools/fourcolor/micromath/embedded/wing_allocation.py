"""Local capacity of a seven-cycle receiving crowded neighbours."""

from argparse import ArgumentParser
from pathlib import Path

from midpoint import prove_laws
from phase_splice_law import decode
from port_laws import measure
from readback import require
from rim_floor import Rim


class Wings(Rim):
    """The first seven bits mark pentagons in cyclic order."""

    def __init__(self, terms, n):
        super().__init__(terms, f"wings{n}")
        rim = list(range(2, 9))
        r = rim * 2
        close = [self.all_of([r[i-1], -r[i], r[i+1]]) for i in range(7)]
        eligible = [self.all_of([close[i], -r[i-2], -r[i+2]]) for i in range(7)]
        self.control = terms.neg(self.sym(self.at_least(close, 3)))
        if n == 1:
            run = self.any([self.all_of(r[i:i+4]) for i in range(7)])
            crowded = self.both(self.at_least(rim, 5), -run)
            gaps = [self.both(-r[i], -r[i+j]) for i in range(7) for j in (1, 2)]
            self.finish([crowded, self.any([self.at_least(rim, 6), *gaps])])
        elif n == 2:
            self.finish([self.at_least(eligible, 2), self.at_least(eligible, 3)])
        else:
            three = self.both(self.at_least(rim, 3), -self.at_least(rim, 4))
            self.finish([self.at_least(eligible, 2), -three])


def inspect(raw, cases):
    read, neg, parts, full = decode(raw, cases)
    for n, law in enumerate(cases, 1):
        left = right = 0
        for code in range(1024):
            w = f"{code & 127:07b}"
            circle = (w * 2)[:11]
            eligible = sum(circle.startswith("01010", i) for i in range(7))
            if n == 1:
                yes = w.count("1") >= 5 and "1111" not in circle
                bad = w.count("0") < 2 or "00" in circle or "010" in circle
            else:
                yes = eligible >= 2
                bad = eligible >= 3 if n == 2 else w.count("1") != 3
            left |= int(yes) << code
            right |= int(bad) << code
        a, b = parts(neg(law.goal))
        require((read(a), read(b)) == (left, right), law.n + " operands")
        require(read(law.goal) == full, law.n)
    require(not (read(cases[1].control) >> 0b1010101 & 1), "missing far flanks")


def main(um, bridge, dk, folder):
    def cases(terms):
        return [Wings(terms, n) for n in (1, 2, 3)]

    prove_laws(um, bridge, dk, folder, 4, cases, inspect, lambda laws: laws[1].control)
    measure(um, folder)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    for name in ("micromath", "curriculum", "dk", "output"):
        parser.add_argument(name, type=lambda s: Path(s).resolve())
    args = parser.parse_args()
    main(args.micromath, args.curriculum, args.dk, args.output)
