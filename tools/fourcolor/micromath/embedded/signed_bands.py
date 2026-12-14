"""Signed band transport, interior cancellation and a concrete five-column cap."""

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
        elif name == "advance":
            # Adjacent columns i,j,k. The two tests share B_j and A_j.
            # The input order is B_i, B_j, A_j, D_i, D_j, C_j, C_k, A_k.
            g, h = 8, 9
            before = [(d, e, a, b, c), (f, g, c, h, b)]
            self.previous = [tuple(self.sym(t) for t in row) for row in before]
            assume = [self.admissible(row) for row in before]
            self.stars = [(-d, -e, -a, -b, -c), (-f, -g, -c, -h, -b)]
        elif name == "cap":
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
        else:
            raise ValueError(name)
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
    mid, cap, advance = cases
    meet = definitions[-1]
    require(meet[:2] == (goal, 3) and meet[3] == advance.goal, "missing transfer")
    require((meet[2], 3, mid.goal, cap.goal) in definitions, "missing joint theorem")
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
        # Independently read the stars from named coordinates, testing
        # rejected inputs as well as successful transfers.
        bi, bj, aj, di, dj, cj, ck, ak = bits[:8]
        original = [(di, dj, bi, bj, aj), (cj, ck, aj, ak, bj)]
        require(
            [tuple(val[k] for k in row) for row in advance.previous] == original,
            "wrong input stars",
        )
        expected = [tuple(1 - t for t in row) for row in original]
        require(operands(advance) == expected, "wrong shifted corners")
        allowed = [int(sum(row) in (1, 4)) for row in original]
        require(
            [val[advance.sym(t)] for t in advance.constraints[:2]] == allowed,
            "wrong input premises",
        )
        require([val[t] for t in advance.quota] == allowed, "wrong output quotas")
        for law in cases:
            require(
                val[law.sym(law.constraints[-1])]
                == int(any(not val[q] for q in law.quota)),
                "wrong failure condition",
            )
            require(val[law.goal] == 1, "failed local theorem")
        require(val[goal] == 1, "failed joint theorem")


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
        lambda terms: [Signed(terms, key) for key in ("middle", "cap", "advance")],
        inspect,
        lambda cases: cases[0].quota[0],
    )
