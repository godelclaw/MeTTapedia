"""Incidence cancellations and the cyclic branch test for pentagon clusters."""

from argparse import ArgumentParser
from pathlib import Path

from midpoint import prove_laws
from phase_splice_law import decode
from port_laws import measure
from readback import require
from rim_floor import Rim


class Incidence(Rim):
    """Select a directed transfer by four bits and a threshold by another six."""

    def __init__(self, terms, reverse, addition):
        super().__init__(terms, "incoming" if reverse else "outgoing")
        outgoing, incoming = [], []

        def observe(v, w, a, b):
            return self.all_of(i if c == "7" else -i for i, c in enumerate((v, w, a, b), 2))

        for v, word, count in (("5", "75755", 1), ("5", "77755", 2), ("7", "7757555", 2)):
            for row in [word, word[::-1]] * count:
                for i, w in enumerate(row):
                    a, b = row[i-1], row[(i+1) % len(row)]
                    outgoing.append(observe(v, w, a, b))
                    incoming.append(observe(w, v, b, a))

        def add(bits):
            # One selected quadruple can occur at most 58 times.
            value = [-1]*6
            for bit in bits:
                for j, old in enumerate(value):
                    value[j], bit = self.xor(old, bit), self.both(old, bit)
            more = -1
            for n, bit in enumerate(value, 6):
                more = self.any([self.both(bit, -n), self.both(more, -self.xor(bit, n))])
            return more

        def ranked(bits):
            # For each possible quadruple its occurrences have successive
            # ranks 0 through multiplicity minus one. A selected rank exists
            # exactly when the selected multiplicity exceeds the input.
            tests = []
            for i, bit in enumerate(bits):
                rank = bits[:i].count(bit)
                exact = self.all_of(j+6 if rank >> j & 1 else -(j+6) for j in range(6))
                tests.append(self.both(bit, exact))
            return self.any(tests)

        above = add if addition else ranked
        left, right = above(outgoing), above(incoming)
        self.finish([right, -left] if reverse else [left, -right])
        if not reverse:
            self.control = terms.neg(self.sym(self.both(left, -above(incoming[:-1]))))


class Branch(Rim):
    """Five pentagon bits, then five large bits at non-pentagon positions."""

    def __init__(self, terms):
        super().__init__(terms, "branch")
        p = list(range(2, 7))
        big = [self.both(-p[i], 7+i) for i in range(5)]
        pair = self.at_least(big, 2)
        ok = [self.at_least(p, 3), self.any(big)]
        types = []
        for i in range(5):
            j = (i+1) % 5
            ok.append(-self.all_of([p[i-1], p[i], p[j]]))
            ok.append(-self.all_of([p[i-1], big[i], p[j], -pair]))
            types.append(self.all_of([p[i], big[j], p[(i+2) % 5], p[(i+3) % 5], big[i-1]]))
        self.finish([self.all_of(ok), -self.any(types)])


def inspect(raw, cases):
    read, neg, parts, full = decode(raw, cases)
    sent, received = [], []
    for row in ("575755", "555757", "577755", "555777", "77757555", "75557577"):
        v, word = row[0], row[1:]
        scale = 1 if word.count("7") == 2 else 2
        for i, w in enumerate(word):
            left, right = word[i-1], word[(i+1) % len(word)]
            sent.extend([v+w+left+right]*scale)
            received.extend([w+v+right+left]*scale)
    require(len(sent) == len(received) == 58, "incidence count")
    expected = [[0, 0] for _ in cases]
    for code in range(1024):
        key = "".join("7" if code >> i & 1 else "5" for i in range(4))
        a, b = (s.count(key) > code >> 4 for s in (sent, received))
        link = "".join("5" if code >> i & 1 else "7" if code >> (5+i) & 1 else "6"
                       for i in range(5))
        circle = link + link
        legal = (link.count("5") >= 3 and "7" in link and "555" not in circle
                 and ("575" not in circle or link.count("7") >= 2))
        tests = ((a, not b), (b, not a), (legal, "57557" not in circle))
        for row, pair in zip(expected, tests, strict=True):
            for i, bit in enumerate(pair):
                row[i] |= bit << code
    for case, values in zip(cases, expected, strict=True):
        x, y = parts(neg(case.goal))
        require([read(x), read(y)] == values, case.n + " operands")
        require(read(case.goal) == full, case.n)
    require(read(cases[0].control) != full, "lost incidence must fail")


def main(um, bridge, dk, folder, addition):
    def cases(terms):
        return [Incidence(terms, False, addition), Incidence(terms, True, addition), Branch(terms)]

    prove_laws(um, bridge, dk, folder, 4, cases, inspect, lambda laws: laws[0].control)
    measure(um, folder)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    for name in ("micromath", "curriculum", "dk", "output"):
        parser.add_argument(name, type=lambda s: Path(s).resolve())
    parser.add_argument("--addition", action="store_true", help="use two six-bit counters")
    args = parser.parse_args()
    main(args.micromath, args.curriculum, args.dk, args.output, args.addition)
