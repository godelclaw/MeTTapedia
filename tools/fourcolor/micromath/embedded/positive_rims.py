"""Classify positive pentagon marks on short rims, up to rotation and reflection."""

from argparse import ArgumentParser
from pathlib import Path

from layer_laws import Law
from midpoint import prove_laws
from phase_splice_law import decode
from port_laws import measure
from readback import require


class Rims(Law):
    def __init__(self, terms, n):
        super().__init__(terms, str(n))
        self.size = n
        site = list(range(2, n+2))
        bad = [self.both(site[i], site[i-2]) for i in range(n)]
        if n == 7:
            bad.extend(self.both(site[i], site[i-1]) for i in range(n))
        skip = -self.any(bad)

        # A mark counts once even if two large faces share it.
        count = [1] + [-1]*(n-5)
        for t in site:
            for j in range(n-5, 0, -1):
                count[j] = self.any([count[j], self.both(t, count[j-1])])
        positive = count[-1]

        def match(offset, step, pattern):
            row = [site[(offset + step*j) % n] for j in range(n)]
            return -self.any([-v if k == "1" else v for k, v in zip(pattern, row)])

        def orbit(word):
            return self.any([match(i, d, word) for i in range(n) for d in (1, -1)])

        if n == 7:
            forms = orbit("1001000")
            self.control = terms.neg(self.sym(self.both(skip, positive)))
        elif n == 8:
            forms = self.any([orbit("11001000"), orbit("11001100")])
        elif n == 9:
            forms = orbit("110011000")
        else:
            forms = -1
        self.finish([self.both(skip, positive), -forms] if n < 10 else [skip, positive])


def inspect(raw, cases):
    read, neg, parts, full = decode(raw, cases)
    for law in cases:
        n = law.size
        left, right = map(read, parts(neg(law.goal)))
        seen = set()
        for bits in range(1024):
            w = "".join(str((bits >> i) & 1) for i in range(n))
            legal = not any(w[i] == w[i-2] == "1" for i in range(n))
            legal &= n != 7 or "11" not in w + w[:1]
            positive = w.count("1") > n-6
            canonical = max(s[i:]+s[:i] for s in (w, w[::-1]) for i in range(n))
            if legal and positive:
                seen.add(canonical)
            if n == 10:
                a, b = legal, positive
            else:
                a, b = legal and positive, canonical not in (
                    "1001000", "11001000", "11001100", "110011000")
            require((left >> bits) & 1 == a, "rim hypotheses")
            require((right >> bits) & 1 == b, "exception test")
        require(seen == {7: {"1001000"}, 8: {"11001000", "11001100"},
                         9: {"110011000"}, 10: set()}[n], "all representatives are needed")
        require(read(law.goal) == full, "rim classification")
    require(read(cases[0].control) != full, "missing heptagon")


def main(um, bridge, dk, folder):
    def cases(terms):
        return [Rims(terms, n) for n in range(7, 11)]

    prove_laws(um, bridge, dk, folder, 4, cases, inspect, lambda laws: laws[0].control)
    measure(um, folder)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    for name in ("micromath", "curriculum", "dk", "output"):
        parser.add_argument(name, type=lambda s: Path(s).resolve())
    args = parser.parse_args()
    main(args.micromath, args.curriculum, args.dk, args.output)
