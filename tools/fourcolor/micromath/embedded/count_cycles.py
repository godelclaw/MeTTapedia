"""Stock Micromath proofs that nonnegative increases cannot close a cycle.

Prove one bit of addition, composition along an open path, closure
of a path, and composition across successive bit positions.
All joins consume both previously proved statements.
"""

from argparse import ArgumentParser
from pathlib import Path
from struct import iter_unpack, unpack_from

from apply_laws import assemble, compare
from circuit import AND, LEFT, NOT, RIGHT
from layer_laws import Law
from readback import require


SIZES = ((2, 1), (2, 8), (3, 5), (4, 4), (5, 5), (6, 4), (7, 3), (9, 2))
CAPACITY = 8


class Balance(Law):
    def bit(self, a, b, d, c, e):
        # Cost and carry wires are true for zero, so that a conjunction
        # can express absence across a whole interval.
        pair = self.xor(a, -d)
        same = -self.xor(b, self.xor(pair, -c))
        carry = self.any([self.both(a, -d), self.both(pair, -c)])
        valid = self.both(same, -self.xor(-e, carry))
        return a, b, d, c, e, valid

    def segment(self, a, b, d, c, e, g):
        # With no carry out, endpoints are ordered. Any increase or
        # incoming carry requires strict inequality.
        wrong = self.both(a, -b)
        unpaid = self.both(-self.both(d, c), self.any([a, -b]))
        return self.both(g, e), self.any([wrong, unpaid])

    def ring(self, d, c, e, g):
        return self.both(g, e), -self.both(d, c)

    def lemma(self, kind, wires):
        if kind == 3:
            d, c, f, g, t, e, h = wires
            left = self.both(*self.ring(d, c, f, g))
            right = self.both(*self.ring(t, f, e, h))
            out = self.both(d, t), c, e, self.both(g, h)
            bad = self.both(*self.ring(*out))
        else:
            a, b, j, d, c, e, g, t, u, v, h = wires
            left = self.both(*self.segment(a, b, d, c, e, g))
            right = self.both(*self.segment(b, j, t, u, v, h))
            out = self.both(d, t), self.both(c, u), self.both(e, v), self.both(g, h)
            if kind == 1:
                out = (a, j) + out
                bad = self.both(*self.segment(*out))
            else:
                require(j == a, "open bit cycle")
                bad = self.both(*self.ring(*out))
        return (bad, self.both(-left, -right)), (bad, left, right), out


class Schema(Balance):
    def __init__(self, terms, k):
        super().__init__(terms, ("bit", "path", "close", "carry")[k])
        if k == 0:
            claim = self.segment(*self.bit(2, 3, 4, 5, 6))
        else:
            args = list(range(2, 9 if k == 3 else 13))
            if k == 2:
                args[2] = args[0]
            claim = self.lemma(k, args)[0]
        self.finish(claim)
        if k == 0:
            self.broken = terms.neg(self.sym(claim[0]))


class Cycle(Balance):
    def __init__(self, terms, n, width, record):
        super().__init__(terms, f"cycle{n}bits{width}")
        self.size = n, width
        self.record = record
        require(n*(3*width+1) <= len(terms.inputs), "missing input wires")
        layers = []
        for j in range(width):
            offset = 2 + j*n
            cells = []
            for i in range(n):
                x = offset+i
                y = offset+(i+1) % n
                args = [x, y, x + width*n, x + 2*width*n, x + (2*width+1)*n]
                step = self.bit(*args)
                cells.append(step)
                bad = self.both(*self.segment(*step))
                record(0, self.sym(-bad), list(map(self.sym, args)))
            layers.append(self.merge(cells, 2))
        summary = self.merge(layers, 3)
        self.finish(self.ring(*summary))
        self.broken = self.sym(-self.both(summary[3], self.constraints[1]))

    def merge(self, rows, kind):
        if len(rows) == 1:
            return rows[0]
        mid = (len(rows)+1)//2
        inner = 3 if kind == 3 else 1
        left = self.merge(rows[:mid], inner)
        right = self.merge(rows[mid:], inner)
        if kind == 3:
            d, c, f, g = left
            t, u, e, h = right
            require(f == u, "carry seam")
            args = [d, c, f, g, t, e, h]
        else:
            a, b, d, c, e, g = left
            i, j, t, u, v, h = right
            require(i == b, "endpoint seam")
            args = [a, b, j, d, c, e, g, t, u, v, h]
        claim, ends, out = self.lemma(kind, args)
        law = self.sym(-self.both(*claim))
        target, first, second = [self.sym(-v) for v in ends]
        self.record(kind, law, list(map(self.sym, args)), (target, law, first, second))
        return out


def problems(terms):
    rules = [Schema(terms, i) for i in range(4)]
    return assemble(terms, rules,
                    lambda record: [Cycle(terms, n, w, record) for n, w in SIZES])


def inspect(raw, cases):
    """Read the actual input trees, equations and boundary conditions."""
    from phase_width import columns

    end = 24 + 32*unpack_from("<Q", raw, 16)[0]
    goal = unpack_from("<QQQ", raw, end)[2]
    definitions = {t: (op, x, y) for t, op, x, y in iter_unpack("<4Q", raw[24+32*22:end])}
    index = {v: k for k, v in definitions.items()}

    def split(t):
        op, x, y = definitions[t]
        require(op == AND, "expected conjunction")
        return x, y

    def neg(t):
        op, x, y = definitions[t]
        require(op == NOT and x == y, "expected negation")
        return x

    def blocks(t, n):
        if n == 1:
            return [t]
        x, y = split(t)
        return blocks(x, (n+1)//2) + blocks(y, n//2)

    def inputs(t, n):
        if n == 1:
            return [t]
        return inputs(index[LEFT, t, t], (n+1)//2) + inputs(index[RIGHT, t, t], n//2)

    def table(t, variables):
        # Exhaustive on this gate's specified inputs. Any other input
        # would lead to a projection outside the Boolean language.
        values = dict(zip(variables, columns(len(variables)), strict=True))
        full = (1 << (1 << len(variables))) - 1

        def read(k):
            if k not in values:
                op, x, y = definitions[k]
                if op == AND:
                    values[k] = read(x) & read(y)
                else:
                    require(op == NOT and x == y, "unexpected dependency")
                    values[k] = full ^ read(x)
            return values[k]

        return read(t)

    require(blocks(goal, len(cases)) == [c.goal for c in cases], "different components")
    # Two depth-balanced trees in the stock Boolean challenge.
    ports = inputs(0, 42) + inputs(1, 42)
    valid = sum(1 << x for x in range(32)
                if (x & 1) + (x & 4 == 0) + (x & 8 == 0) == ((x >> 1) & 1) + 2*(x & 16 == 0))
    for case in cases:
        if isinstance(case, Schema):
            require(table(case.goal, ports[:11]) == (1 << 2048) - 1, "generic law")
            continue
        n, width = case.size
        m = n*width
        first, progress = split(neg(case.goal))
        equations, top = split(first)
        deltas, initial = split(neg(progress))
        require(blocks(top, n) == ports[3*m:3*m+n], "overflow check")
        require(blocks(initial, n) == ports[2*m:2*m+n], "initial carry")
        for j, (row, increase) in enumerate(zip(blocks(equations, width), blocks(deltas, width),
                                                strict=True)):
            require(blocks(increase, n) == ports[m+n*j:m+n*(j+1)], "increase inputs")
            for i, t in enumerate(blocks(row, n)):
                p = j*n+i
                q = j*n+(i+1) % n
                variables = [ports[k] for k in (p, q, m+p, 2*m+p, 2*m+n+p)]
                require(table(t, variables) == valid, "binary addition")
        # Dropping the top permits all state bits zero and all increment
        # and carry bits one. Each cell would read 0 + 1 + 1 = 0 + 2.
        require(split(neg(case.broken)) == (equations, progress), "negative control")


def main(um, bridge, dk, folder):
    compare(um, bridge, dk, folder, CAPACITY, problems, inspect)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    for argument in ("micromath", "curriculum", "dk", "output"):
        parser.add_argument(argument, type=lambda s: Path(s).resolve())
    args = parser.parse_args()
    main(args.micromath, args.curriculum, args.dk, args.output)
