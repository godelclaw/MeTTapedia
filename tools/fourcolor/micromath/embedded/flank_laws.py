"""An arc of a changed rim carries one bit of phase and one parity.

Three generic Boolean proofs cover a single step, concatenation and
closure. Each derived ring theorem is an ordinary Micromath proof,
including all substitutions and applications between the three laws.
"""

from argparse import ArgumentParser
from pathlib import Path

from apply_laws import assemble, compare
from layer_laws import Law
from phase_splice_law import decode
from phase_width import columns
from readback import require


SIZES = (5, 6, 7, 8, 9, 10)


class Arc(Law):
    def diff(self, a, b):
        # Keep each interface wire positive, including at a change of arity.
        return self.both(-self.both(a, b), -self.both(-a, -b))

    def cell(self, a, b, c, u, v):
        # Three successive palette bits and the last two marks.
        at_most_one = -self.both(u, v)
        changes = self.diff(b, c)
        forced = self.any([u, v, changes])
        guard = self.both(at_most_one, forced)
        start = self.diff(b, self.both(u, -self.diff(a, b)))
        end = self.diff(c, self.both(v, -changes))
        event = self.both(u, self.diff(a, c))
        delta = self.both(guard, -event)
        return start, end, delta, guard

    def failure(self, a, b, d, g):
        return self.diff(self.diff(a, b), d), g

    def glue(self, a, b, c, d, e, g, h):
        return a, c, self.diff(d, e), self.both(g, h)

    def closing(self, d, e, g, h):
        return self.diff(d, e), self.both(g, h)

    def rule(self, a, b, c, d, e, g, h, close):
        left = self.both(*self.failure(a, b, d, g))
        right = self.both(*self.failure(b, c, e, h))
        step = self.glue(a, b, c, d, e, g, h)
        out = self.closing(d, e, g, h) if close else self.failure(*step)
        bad = self.both(*out)
        return (bad, self.both(-left, -right)), (bad, left, right), step


class Schema(Arc):
    def __init__(self, terms, k):
        super().__init__(terms, ("step", "merge", "close")[k])
        if k == 0:
            claim = self.failure(*self.cell(2, 3, 4, 5, 6))
        else:
            claim = self.rule(2, 3, 4 if k == 1 else 2, 5, 6, 7, 8, k == 2)[0]
        self.finish(claim)
        if k == 0:
            self.broken = terms.neg(self.sym(claim[0]))


class Ring(Arc):
    def __init__(self, terms, size, record):
        super().__init__(terms, f"rim{size}")
        self.size = size
        self.record = record
        b = [2+i for i in range(size)]
        marks = [12+i for i in range(size)]
        arcs = []
        for i in range(size):
            j = (i+1) % size
            args = [b[i-1], b[i], b[j], marks[i], marks[j]]
            arc = self.cell(*args)
            arcs.append(arc)
            bad = self.both(*self.failure(*arc))
            record(0, self.sym(-bad), list(map(self.sym, args)))
        self.cells = arcs
        mid = (size+1)//2
        left = self.interval(arcs[:mid])
        right = self.interval(arcs[mid:])
        a, b, d, g = left
        j, c, e, h = right
        require(b == j and c == a, "rim seam")
        self.finish(self.closing(d, e, g, h))
        self.apply(left, right, True)
        self.broken = terms.neg(self.sym(self.constraints[1]))

    def interval(self, arcs):
        if len(arcs) == 1:
            return arcs[0]
        mid = (len(arcs)+1)//2
        return self.apply(self.interval(arcs[:mid]), self.interval(arcs[mid:]), False)

    def apply(self, left, right, close):
        a, b, d, g = left
        j, c, e, h = right
        require(b == j, "segment seam")
        args = [a, b, c, d, e, g, h]
        claim, ends, out = self.rule(*args, close)
        law = self.sym(-self.both(*claim))
        target, left_goal, right_goal = [self.sym(-v) for v in ends]
        self.record(2 if close else 1, law, list(map(self.sym, args)),
                    (target, law, left_goal, right_goal))
        return out


def problems(terms):
    rules = [Schema(terms, i) for i in range(3)]
    return assemble(terms, rules,
                    lambda record: [Ring(terms, n, record) for n in SIZES])


def inspect(raw, cases):
    read, neg, parts, full = decode(raw, cases, width=20)
    bits = list(columns(20))
    for case in cases:
        require(read(case.goal) == full, "not a tautology")
        if hasattr(case, "broken"):
            require(read(case.broken) != full, "negative control")
        if not isinstance(case, Ring):
            continue
        n = case.size
        m, b = bits[10:10+n], bits[:n]
        ok, count, total = full, 0, 0
        for i in range(n):
            j = (i+1) % n
            allowed = (~(m[i] & m[j])) & (m[i] | m[j] | (b[i] ^ b[j]))
            ok &= allowed
            event = m[i] & (b[i-1] ^ b[j])
            count ^= event
            delta = allowed & ~event
            total ^= delta
            carry = b[i] ^ (m[i] & ~(b[i-1] ^ b[i]))
            after = b[j] ^ (m[j] & ~(b[i] ^ b[j]))
            values = tuple(read(case.sym(t)) for t in case.cells[i])
            require(values == (carry, after, delta, allowed), "incorrect summary")
        mismatch, guard = map(read, parts(neg(case.goal)))
        require(guard == ok, "different local hypotheses")
        require(ok != 0 and mismatch == total and (mismatch & ok) == 0, "ring parity")
        require((count & ok) == (ok if n % 2 else 0), "unequal flanks")
        print(n, "positions,", ok.bit_count() >> (20 - 2*n), "admissible words")


def main(um, bridge, dk, folder):
    compare(um, bridge, dk, folder, 5, problems, inspect)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    for argument in ("micromath", "curriculum", "dk", "output"):
        parser.add_argument(argument, type=lambda s: Path(s).resolve())
    args = parser.parse_args()
    main(args.micromath, args.curriculum, args.dk, args.output)
