"""Vertex and edge multiplicities for the twelve graphs at an alternating rim."""

from argparse import ArgumentParser
from pathlib import Path

from midpoint import prove_laws
from phase_splice_law import decode
from port_laws import measure
from readback import require
from rim_floor import Rim


class Returns(Rim):
    """Orient an edge so that its second endpoint is not zero."""

    def __init__(self, terms, edge):
        super().__init__(terms, "edges" if edge else "vertices")

        def two(low):
            return [self.both(low if i & 1 else -low, low+1 if i & 2 else -low-1)
                    for i in range(4)]

        # Each vertex knows which of the three corner components it
        # belongs to. Only colour zero needs a label for both orders.
        x, y = two(2), two(4)
        l, m, n = two(6), two(8), two(10)

        def rows(c, first, second):
            result = [self.any([c[1], c[d]]) for d in (0, 2, 3)] * 2
            for a, tags in ((2, first), (3, second)):
                for t in tags[:3]:
                    result.append(self.any([c[5-a], self.both(c[0], -t),
                                            self.both(c[a], t)]))
            return result

        acts = rows(x, l, m)
        labels = self.both(-l[3], -m[3])
        if edge:
            acts = [self.both(i, j) for i, j in zip(acts, rows(y, n, n), strict=True)]
            distinct = -self.any([self.both(i, j) for i, j in zip(x, y, strict=True)])
            basic = self.all_of([labels, -n[3], -y[0], distinct])
            # A 02 or 03 edge has one common component label.
            agrees = self.all_of([self.any([-x[0], -y[a], -n[i], tags[i]])
                                  for a, tags in ((2, l), (3, m)) for i in range(3)])
            legal, count, weak = self.both(basic, agrees), 2, basic
        else:
            legal, count, weak = labels, 6, 1
        bad = self.any([-self.at_least(acts, count), self.at_least(acts, count+1)])
        self.control = terms.neg(self.sym(self.both(weak, bad)))
        self.finish([legal, bad])


def visits(c, l, m):
    # Independent reading by actually changing the endpoint colour.
    for a in (2, 3):
        for d in (0, 2, 3):
            yield c in (1, d)
        for i in range(3):
            here = c in (0, a) and (l if a == 2 else m) == i
            after = c ^ a if here else c
            yield after in (0, 5-a)


def obligations(code):
    x, y, l, m, n = [(code >> shift) & 3 for shift in range(0, 10, 2)]
    valid = max(l, m) < 3
    common = x != 0 or y == 1 or n == (l if y == 2 else m)
    u, v = list(visits(x, l, m)), list(visits(y, n, n))
    yield valid, sum(u) != 6
    yield valid and 0 < y != x and n < 3 and common, sum(i and j for i, j in zip(u, v)) != 2


def inspect(raw, cases):
    read, neg, parts, full = decode(raw, cases)
    expected = [[0, 0] for _ in cases]
    for code in range(1 << 10):
        for row, pair in zip(expected, obligations(code), strict=True):
            for i, value in enumerate(pair):
                row[i] |= value << code
    for case, (legal, bad) in zip(cases, expected, strict=True):
        x, y = parts(neg(case.goal))
        require(read(x) == legal and read(y) == bad, case.n + " statement")
        require(read(case.goal) == full, case.n + " count")
        require(read(case.control) != full, case.n + " component constraint")


def main(um, bridge, dk, folder):
    def cases(terms):
        return [Returns(terms, False), Returns(terms, True)]

    prove_laws(um, bridge, dk, folder, 4, cases, inspect, lambda laws: laws[1].control)
    measure(um, folder)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    for name in ("micromath", "curriculum", "dk", "output"):
        parser.add_argument(name, type=lambda s: Path(s).resolve())
    args = parser.parse_args()
    main(args.micromath, args.curriculum, args.dk, args.output)
