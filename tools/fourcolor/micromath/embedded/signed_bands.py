"""Interior transport and the five-column cap, with one bit per minus sign."""

from argparse import ArgumentParser
from itertools import product
from pathlib import Path
from struct import iter_unpack, unpack_from

from circuit import Order, TRUE
from midpoint import prove_laws
from readback import require


class Signed(Order):
    def __init__(self, terms, name):
        self.terms, self.n = terms, name
        self.symbols = [None, TRUE, *terms.inputs.values()]
        self.gates = {}
        a, b, c, d, e, f = range(2, 8)
        if name == "middle":
            # Inner star in physical order. First meets last, second meets
            # fifth, third meets fourth. The middle two pairs cross the rim.
            self.stars = [(a, b, c, d, e, f)]
            assume = [self.opposite(a, f), self.opposite(b, e), self.opposite(c, d)]
        else:
            # Bits a,b,c address an edge of X Z T X Y, d selects the phase.
            # Unused addresses repeat the first three edges.
            def select(word):
                return self.any(
                    self.all_of(
                        [a if j & 4 else -a, b if j & 2 else -b, c if j & 1 else -c]
                    )
                    for j in range(8)
                    if word[j % 5] == "-"
                )

            def value(word, shift=0):
                return select(word[shift:] + word[:shift])

            def choose(even, odd):
                return self.any([self.both(-d, even), self.both(d, odd)])

            C, A, B, D = "++++-", "+-+++", "++-++", "++++-"
            # Top stays fixed. The far end is D,B,A in phase zero,
            # then -shift(C), -shift(A), -B at the next band.
            self.stars = [
                (value(C), value(C, 1), value(A, 1), value(B), value(A)),
                (
                    choose(value(D, 1), -value(C, 2)),
                    choose(value(D), -value(C, 1)),
                    choose(value(B), -value(A, 1)),
                    choose(value(A, 1), -value(B, 1)),
                    choose(value(B, 1), -value(A, 2)),
                ),
            ]
            assume = [-self.both(a, self.any([b, c]))]
        self.operands = [[self.sym(x) for x in row] for row in self.stars]
        self.predicates = [self.admissible(row) for row in self.stars]
        self.quota = [self.sym(t) for t in self.predicates]
        self.constraints = assume + [self.any(-x for x in self.predicates)]
        self.bad = terms.conjoin([self.sym(t) for t in self.constraints])
        self.goal = terms.neg(self.bad)

    def opposite(self, a, b):
        return self.both(self.any([a, b]), self.any([-a, -b]))

    def all_of(self, row):
        result = 1
        for bit in row:
            result = self.both(result, bit)
        return result

    def admissible(self, row):
        # The ring wants one or four negatives. The inner star wants three.
        counts = [1] + [-1] * len(row)
        for t in row:
            counts = [
                self.any([self.both(-t, x), self.both(t, counts[i - 1]) if i else -1])
                for i, x in enumerate(counts)
            ]
        return counts[3] if len(row) == 6 else self.any([counts[1], counts[4]])


def inspect(blob, cases):
    _, count = unpack_from("<QQ", blob, 8)
    end = 24 + 32 * count
    goal = unpack_from("<QQQ", blob, end)[2]
    definitions = list(iter_unpack("<4Q", blob[24 + 32 * 22 : end]))
    mid, cap = cases
    require(definitions[-1] == (goal, 3, mid.goal, cap.goal), "missing joint theorem")
    for bits in product((0, 1), repeat=10):
        # Each of the two arguments is a binary tree of five independent signs.
        def tree(bs):
            return (((bs[0], bs[1]), bs[2]), (bs[3], bs[4]))

        val = {0: tree(bits[:5]), 1: tree(bits[5:]), TRUE: 1}
        for z, op, x, y in definitions:
            if op in (5, 6):
                require(x == y, "projection")
                val[z] = val[x][op - 5]
            elif op == 2:
                require(x == y, "negation")
                val[z] = 1 - val[x]
            else:
                require(op == 3, "unexpected gate")
                val[z] = val[x] & val[y]

        def operands(law):
            return [tuple(val[k] for k in row) for row in law.operands]

        require(operands(mid) == [bits[:6]], "wrong sign order")
        premise = [int(bits[i] != bits[5 - i]) for i in range(3)]
        require(
            [val[mid.sym(k)] for k in mid.constraints[:-1]] == premise, "wrong pairing"
        )
        require(val[mid.quota[0]] == int(sum(bits[:6]) == 3), "wrong quota")
        require(
            val[cap.sym(cap.constraints[0])] == int(bits[:3] < (1, 0, 1)), "address"
        )
        j = (4 * bits[0] + 2 * bits[1] + bits[2]) % 5
        i = (j + 1) % 5
        top, a, b = [int(j == 4), int(i == 4)], 1, 2
        upper = (*top, int(i == a), int(j == b), int(j == a))
        if bits[3]:
            lower = (
                int((i + 1) % 5 != 4),
                int(i != 4),
                int(i != a),
                int(i != b),
                int((i + 1) % 5 != a),
            )
        else:
            lower = (*reversed(top), int(j == b), int(i == a), int(i == b))
        require(operands(cap) == [upper, lower], "wrong cap")
        require(all(sum(row) in (1, 4) for row in (upper, lower)), "cap quota")
        require(val[mid.goal] == val[cap.goal] == val[goal] == 1, "failed theorem")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    for name in ("micromath", "curriculum", "dk", "output"):
        parser.add_argument(name, type=lambda s: Path(s).resolve())
    args = parser.parse_args()
    prove_laws(
        args.micromath,
        args.curriculum,
        args.dk,
        args.output,
        4,
        lambda terms: [Signed(terms, key) for key in ("middle", "cap")],
        inspect,
        lambda cases: cases[0].quota[0],
    )
