"""Two poles, two cyclic rows. Check a column and the join to its successor."""

from itertools import combinations
from argparse import ArgumentParser
from pathlib import Path

from layer_laws import Law
from midpoint import prove_laws
from phase_splice_law import decode
from port_laws import measure
from readback import require


class Column(Law):
    def __init__(self, terms, where):
        super().__init__(terms, where)
        colours = [tuple(range(i, i + 2)) for i in range(2, 10, 2)]
        a, b, c, d = colours
        odd, length_odd = 10, 11

        def choose(s, u, v):
            return tuple(self.any([self.both(s, j), self.both(-s, k)]) for j, k in zip(u, v))

        def positive(o):
            return choose(self.xor(o, length_odd), c, d), choose(o, a, b)

        def different(u, v):
            return self.any([self.xor(j, k) for j, k in zip(u, v)])

        if where == "start":
            left, right = (b, d), positive(1)
        elif where == "inside":
            left, right = positive(odd), positive(-odd)
        else:
            left, right = positive(-length_odd), (b, d)
        (x, z), (y, t) = left, right

        def check(petal):
            return [different(u, v) for u, v in
                    [(petal, a), (z, c), (petal, z), (petal, t), (petal, y), (z, t)]]

        distinct = -self.any([-different(u, v) for u, v in combinations(colours, 2)])
        self.edges = [self.sym(g) for g in check(x)]
        self.finish([distinct, self.any([-g for g in check(x)])])
        wrong = self.any([-g for g in check(d)])
        self.control = terms.neg(terms.conjoin([self.sym(distinct), self.sym(wrong)]))


def inspect(raw, cases):
    read, neg, parts, full = decode(raw, cases)
    for law in cases:
        distinct, bad = map(read, parts(neg(law.goal)))
        checks = [read(edge) for edge in law.edges]
        for bits in range(1024):
            a, b, c, d = [(bits >> i) & 3 for i in range(0, 8, 2)]
            length = 6 + (bits >> 9)
            i = {"start": 0, "inside": 2 + ((bits >> 8) & 1), "wrap": length-1}[law.n]

            def column(j):
                if j == 0:
                    return b, d
                return (d if (length-j) % 2 == 0 else c), (a if j % 2 else b)

            x, z = column(i)
            y, t = column((i+1) % length)
            expected = [x != a, z != c, x != z, x != t, x != y, z != t]
            require((distinct >> bits) & 1 == (len({a, b, c, d}) == 4), "palette")
            require([(v >> bits) & 1 for v in checks] == expected, "six incidences")
            require((bad >> bits) & 1 == (not all(expected)), "conflict")
        require(read(law.goal) == full, law.n)
        require(read(law.control) != full, "constant first row")


def main(um, bridge, dk, folder):
    def cases(terms):
        return [Column(terms, name) for name in ("start", "inside", "wrap")]

    prove_laws(um, bridge, dk, folder, 4, cases, inspect, lambda laws: laws[-1].control)
    measure(um, folder)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    for name in ("micromath", "curriculum", "dk", "output"):
        parser.add_argument(name, type=lambda s: Path(s).resolve())
    args = parser.parse_args()
    main(args.micromath, args.curriculum, args.dk, args.output)
