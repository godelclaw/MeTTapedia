"""Three laws of the pentagonal link, read back on two arbitrary five-bit masks."""

from itertools import combinations
from argparse import ArgumentParser
from pathlib import Path

from layer_laws import Law
from midpoint import prove_laws
from phase_splice_law import decode
from port_laws import measure
from readback import require


class Pentagon(Law):
    def __init__(self, terms, where):
        super().__init__(terms, where)
        p, q = range(2, 7), range(7, 12)
        ring = range(5)

        def every(xs):
            return -self.any([-i for i in xs])

        def pair(mask):
            return self.any([self.both(a, b) for a, b in combinations(mask, 2)])

        def single(mask):
            return self.both(self.any(list(mask)), -pair(mask))

        def neighbours(i, j):
            return (i-j) % 5 in (1, 4)

        joins = every(-self.both(p[i], q[j]) for i in ring for j in ring
                      if not neighbours(i, j))
        if where == "middle":
            self.finish([pair(p), pair(q), joins])
        elif where == "far":
            def close(i):
                return self.any([mask[j] for j in ring for mask in (p, q)
                                 if i == j or neighbours(i, j)])

            self.finish([single(p), single(q), joins, every(close(i) for i in ring)])
        else:
            hit = every(self.any([p[i], p[(i+1) % 5]]) for i in ring)
            change = [self.both(p[i], p[(i+1) % 5]) for i in ring]
            self.finish([hit, -self.any(change)])
            wrong = terms.conjoin([self.sym(hit), self.sym(-change[0])])
            self.control = terms.neg(wrong)


def inspect(raw, cases):
    read, neg, parts, full = decode(raw, cases)
    ring = range(5)
    edges = [{i, (i+1) % 5} for i in ring]
    for law in cases:
        left, right = parts(neg(law.goal))
        ids = {"middle": lambda: (*parts(left), right),
               "far": lambda: (*parts(left), *parts(right)),
               "turn": lambda: (left, right)}
        fields = list(map(read, ids[law.n]()))
        for bits in range(1024):
            p, q = [{i for i in ring if bits & (1 << (i+j))} for j in (0, 5)]
            joins = all({u, v} in edges for u in p for v in q)
            if law.n == "middle":
                expected = [len(p) >= 2, len(q) >= 2, joins]
            elif law.n == "far":
                near = set(p | q)
                for edge in edges:
                    if edge & (p | q):
                        near |= edge
                expected = [len(p) == 1, len(q) == 1, joins, len(near) == 5]
            else:
                expected = [all(edge & p for edge in edges),
                            not any(edge <= p for edge in edges)]
            require([(v >> bits) & 1 for v in fields] == expected, law.n)
        require(read(law.goal) == full, law.n)
    require(read(cases[-1].control) != full, "a specified pair of changes")


def main(um, bridge, dk, folder):
    def cases(terms):
        return [Pentagon(terms, name) for name in ("middle", "far", "turn")]

    prove_laws(um, bridge, dk, folder, 4, cases, inspect, lambda laws: laws[-1].control)
    measure(um, folder)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    for name in ("micromath", "curriculum", "dk", "output"):
        parser.add_argument(name, type=lambda s: Path(s).resolve())
    args = parser.parse_args()
    main(args.micromath, args.curriculum, args.dk, args.output)
