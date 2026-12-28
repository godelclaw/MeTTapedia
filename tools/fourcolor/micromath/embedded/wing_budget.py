"""Charge spent on one heptagon with directed requests."""

from argparse import ArgumentParser
from pathlib import Path

from midpoint import prove_laws
from phase_splice_law import decode
from port_laws import measure
from readback import require
from rim_floor import Rim


class Net(Rim):
    """Cyclic pentagon flags. A request requires two pentagons flanking a gap."""

    def __init__(self, terms, n):
        super().__init__(terms, f"net{n}")
        r = list(range(2, 9)) * 2
        ends = [self.both(r[i], -self.both(r[i-1], r[i+1])) for i in range(7)]
        gaps = [self.all_of([r[i-1], -r[i], r[i+1]]) for i in range(7)]
        far = [self.any([r[i-2], r[i+2]]) for i in range(7)]
        accept = [self.both(g, -f) for g, f in zip(gaps, far)]
        send = [self.both(g, f) for g, f in zip(gaps, far)]
        full = self.at_least(ends, 4)
        # Three requests would be allowed if the far positions went unread.
        self.control = terms.neg(self.sym(self.at_least(gaps, 3)))
        if n == 1:
            self.finish([full, self.at_least(ends, 5)])
        elif n == 2:
            self.finish([-full, self.at_least(accept, 3)])
        else:
            # At least seven ones here means accepts >= sends.
            self.finish([full, self.at_least(accept + [-h for h in send], 7)])


def inspect(raw, cases):
    read, neg, parts, full = decode(raw, cases)
    for n, law in enumerate(cases, 1):
        left = right = 0
        for code in range(1024):
            w = f"{code & 127:07b}" * 2
            triples = [w[i:i+3] for i in range(7)]
            votes = sum(t in ("011", "110", "010") for t in triples)
            capacity = sum(w.startswith("01010", i) for i in range(7))
            sends = triples.count("101") - capacity
            require(3 * votes + capacity <= 11 + sends, "net inequality")
            yes = votes < 4 if n == 2 else votes >= 4
            bad = [votes >= 5, capacity >= 3, capacity >= sends][n-1]
            left |= int(yes) << code
            right |= int(bad) << code
        a, b = parts(neg(law.goal))
        require((read(a), read(b)) == (left, right), law.n + " operands")
        require(read(law.goal) == full, law.n)
    require(not (read(cases[1].control) >> 0b1010101 & 1), "missing far flanks")


def main(um, bridge, dk, folder):
    def cases(terms):
        return [Net(terms, n) for n in (1, 2, 3)]

    prove_laws(um, bridge, dk, folder, 4, cases, inspect, lambda laws: laws[1].control)
    measure(um, folder)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    for name in ("micromath", "curriculum", "dk", "output"):
        parser.add_argument(name, type=lambda s: Path(s).resolve())
    args = parser.parse_args()
    main(args.micromath, args.curriculum, args.dk, args.output)
