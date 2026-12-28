"""Deleting duplicate neighbourhoods preserves cover multiplicity."""

from argparse import ArgumentParser
from pathlib import Path

from midpoint import prove_laws
from phase_splice_law import decode
from port_laws import measure
from readback import require
from rim_floor import Rim


class Trim(Rim):
    """Five copy flags followed by five hits on the same marked vertex."""

    def __init__(self, terms, n):
        super().__init__(terms, f"trim{n}")
        group = list(range(2, 7))
        hits = list(range(7, 12))
        yes = self.any([self.both(a, b) for a, b in zip(group, hits)])
        no = self.any([self.both(a, -b) for a, b in zip(group, hits)])
        enough = self.at_least(hits, n)
        legal = self.both(enough, -self.both(yes, no))
        keep = [-self.both(a, self.at_least(group[:i], n)) for i, a in enumerate(group)]
        retained = [self.both(k, h) for k, h in zip(keep, hits)]
        copies = [self.both(k, g) for k, g in zip(keep, group)]
        bad = self.any([-self.at_least(retained, n), self.at_least(copies, n+1)])
        self.control = terms.neg(self.sym(self.both(enough, bad)))
        self.finish([legal, bad])


def inspect(raw, cases):
    read, neg, parts, full = decode(raw, cases)
    for n, law in enumerate(cases, 1):
        left = right = 0
        for code in range(1024):
            group, hits = code & 31, code >> 5
            top = group
            while top.bit_count() > n:
                top ^= 1 << (top.bit_length()-1)
            live = (hits & ~group) | (hits & top)
            legal = hits.bit_count() >= n and hits & group in (0, group)
            bad = live.bit_count() < n or top.bit_count() > n
            left |= int(legal) << code
            right |= int(bad) << code
        a, b = parts(neg(law.goal))
        require((read(a), read(b)) == (left, right), law.n + " operands")
        require(read(law.goal) == full, law.n)
    # First three rows labelled alike, only rows two and three hit.
    require(not (read(cases[1].control) >> (7 + 32*6) & 1), "different hits")


def main(um, bridge, dk, folder):
    def cases(terms):
        return [Trim(terms, n) for n in (1, 2, 3)]

    prove_laws(um, bridge, dk, folder, 4, cases, inspect, lambda laws: laws[1].control)
    measure(um, folder)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    for name in ("micromath", "curriculum", "dk", "output"):
        parser.add_argument(name, type=lambda s: Path(s).resolve())
    args = parser.parse_args()
    main(args.micromath, args.curriculum, args.dk, args.output)
