"""One ordered hinge. Check two triangles, their turns and the restored edge."""

from argparse import ArgumentParser
from itertools import product
from pathlib import Path
from struct import iter_unpack, unpack_from

from circuit import TRUE, Order
from midpoint import prove_laws
from readback import require


class Hinge(Order):
    def __init__(self, terms, name):
        self.terms, self.n = terms, name
        self.symbols = [None, TRUE, *terms.inputs.values()]
        self.gates = {}

        def xor(a, b):
            return self.both(self.any([a, b]), -self.both(a, b))

        def diff(u, v):
            return tuple(xor(a, b) for a, b in zip(u, v, strict=True))

        def same(u, v):
            return -self.any(diff(u, v))

        def is_value(u, value):
            a, b = u
            return self.both(a if value & 2 else -a, b if value & 1 else -b)

        def turn(u, v):
            return self.any(
                self.both(is_value(u, i), is_value(v, j))
                for i, j in ((1, 2), (2, 3), (3, 1))
            )

        # Each tree holds two colours and one exterior observation.
        x, z, p, y, w, q = (2, 3), (4, 5), 6, (7, 8), (9, 10), 11
        a, b, c, d, e = diff(x, z), diff(z, y), diff(y, w), diff(w, x), diff(z, w)
        first, second = turn(e, d), turn(e, b)
        fold = self.both(same(a, b), self.both(same(c, d), -same(a, c)))
        cross = self.both(same(a, c), self.both(same(b, d), -same(a, b)))
        good = [-is_value(t, 0) for t in (a, b, c, d, e)]
        self.edges = [[self.sym(k) for k in pair] for pair in (a, b, c, d, e)]
        self.turns = self.sym(first), self.sym(second)
        xy = diff(x, y)
        if name == "modes":
            # The same context supplies both guards p and q.
            left = self.any([self.both(p, same(x, y)), self.both(q, -same(x, y))])
            right = self.any([self.both(p, fold), self.both(q, cross)])
            self.constraints = good + [xor(left, right)]
        elif name == "sign":
            left, right = xor(first, second), same(x, y)
            self.constraints = good + [xor(left, right)]
        elif name == "project":
            left, right = same(diff(a, b), xy), self.any([same(a, b), same(xy, e)])
            self.constraints = good + [-self.both(left, right)]
        else:
            raise ValueError(name)
        self.sides = self.sym(left), self.sym(right)
        self.bad = terms.conjoin([self.sym(t) for t in self.constraints])
        self.goal = terms.neg(self.bad)


def inspect(blob, cases):
    """Read back each named operand for all 256 colourings and four guard pairs."""
    end = 24 + 32 * unpack_from("<Q", blob, 16)[0]
    goal = unpack_from("<QQQ", blob, end)[2]
    definitions = list(iter_unpack("<4Q", blob[24 + 32 * 22 : end]))
    joint, sign, project = cases
    g, op, m, n = definitions[-1]
    require((g, op, n) == (goal, 3, project.goal), "missing projection")
    require((m, 3, joint.goal, sign.goal) in definitions, "missing joint law")
    for bits in product((0, 1), repeat=10):

        def tree(t):
            return (((t[0], t[1]), t[2]), (t[3], t[4]))

        val = {0: tree(bits[:5]), 1: tree(bits[5:]), TRUE: 1}
        for z, op, i, j in definitions:
            if op in (5, 6):
                require(i == j, "projection")
                val[z] = val[i][op - 5]
            elif op == 2:
                require(i == j, "negation")
                val[z] = 1 - val[i]
            else:
                require(op == 3, "unexpected gate")
                val[z] = val[i] & val[j]
        x, z, y, w = (2 * bits[k] + bits[k + 1] for k in (0, 2, 5, 7))
        p, q = bits[4], bits[9]
        edges = x ^ z, z ^ y, y ^ w, w ^ x, z ^ w
        a, b, c, d, e = edges
        turns = tuple(bool(e and t and (t - e) % 3 == 1) for t in (d, b))
        lhs = p if x == y else q
        rhs = (p and a == b and c == d and a != c) or (
            q and a == c and b == d and a != b
        )
        sides = [
            (lhs, rhs),
            (turns[0] != turns[1], x == y),
            (a ^ b == x ^ y, a == b or x ^ y == e),
        ]
        for law, (u, v) in zip(cases, sides, strict=True):
            require(
                tuple(2 * val[i] + val[j] for i, j in law.edges) == edges, "edge order"
            )
            require(tuple(val[t] for t in law.turns) == turns, "face order")
            require(tuple(val[t] for t in law.sides) == (u, v), "changed predicate")
            fail = not (u and v) if law == project else u != v
            tests = [bool(t) for t in edges] + [fail]
            require(
                [val[law.sym(k)] for k in law.constraints] == tests, "wrong constraints"
            )
            require(val[law.bad] == all(tests) and val[law.goal] == 1, "failed law")
        require(val[goal] == 1, "failed conjunction")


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
        lambda terms: [Hinge(terms, key) for key in ("modes", "sign", "project")],
        inspect,
        lambda cases: cases[1].sides[0],
    )
