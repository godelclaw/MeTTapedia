"""An arc of a changed rim carries one bit of phase and one parity.

Three generic Boolean proofs cover a single step, concatenation and
closure. Each derived ring theorem is an ordinary Micromath proof,
including all substitutions and applications between the three laws.
"""

import shutil
from argparse import ArgumentParser
from pathlib import Path

from compose import link
from deduce import Deduce
from layer_laws import Law
from midpoint import prove_laws
from pentagon_laws import wrong_projection
from phase_splice_law import decode
from phase_width import columns
from port_laws import measure
from readback import require
from replay import rejected, verify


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
    copies, joins = {}, {}
    inputs = list(terms.inputs.values())

    def record(k, target, wires, take=None):
        instance = (rules[k].goal, target, wires + inputs[len(wires):])
        require(copies.setdefault(target, instance) == instance, "two substitutions")
        if take:
            require(joins.setdefault(take[0], take) == take, "two derivations")

    cases = [Ring(terms, n, record) for n in SIZES]
    engine = Deduce(terms, copies.values(), joins.values())
    # Allocate both conclusion trees before proving either. The input
    # snapshots of the reference and library now coincide.
    for group in (cases, rules):
        terms.conjoin([c.goal for c in group])
    return cases, rules, engine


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


def wrong_antecedent(um, shared, steps):
    """Replace the second hypothesis of the last application by the first."""
    from repack_micromath import read_proof, write_proof

    header, code = read_proof((shared / "all.ump").read_bytes())
    # One final conjunction per join of the finished ring theorems.
    i = len(code) - (len(SIZES)-1) - 10
    op, fields = code[i]
    require(i >= len(code)-steps and op == 7 and fields[1] != fields[2], "application")
    code[i] = op, (fields[0], fields[1], fields[1], *fields[3:])
    path = shared / "misapplied.ump"
    path.write_bytes(write_proof(header, code))
    require(read_proof(path.read_bytes()) == (header, code), "control encoding")
    rejected(um, shared, path)


def main(um, bridge, dk, folder):
    direct, shared = folder / "direct", folder / "shared"
    cases = []
    engine = None
    rules = []

    def reference(terms):
        return problems(terms)[0]

    def generic(terms):
        nonlocal cases, engine, rules
        cases, rules, engine = problems(terms)
        return rules

    for out, producer in [(direct, reference), (folder / "library", generic)]:
        prove_laws(um, bridge, dk, out, 5, producer, inspect, lambda row: row[0].broken)
    shared.mkdir()
    for name in ("join", "challenge.umd", "all.umd"):
        shutil.copy2(direct / name, shared / name)
    terms = cases[0].terms
    for rule in rules:
        (shared / rule.n).mkdir()
        shutil.copy2(folder / "library" / rule.n / "proof.ump", shared / rule.n / "proof.ump")
    root = terms.conjoin([case.goal for case in cases])
    print(len(engine.instances), "specializations,", len(engine.applications), "applications")
    require(terms.dump(root) == (shared / "challenge.umd").read_bytes(), "same target")
    steps = link(bridge, dk, shared, rules, root, derived=engine)
    print(steps, "linking instructions", verify(um, shared, shared / "all.ump"))
    rejected(um, direct / "broken", shared / "all.ump")
    wrong_projection(um, shared, steps)
    wrong_antecedent(um, shared, steps)
    for output in (direct, shared):
        measure(um, output)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    for argument in ("micromath", "curriculum", "dk", "output"):
        parser.add_argument(argument, type=lambda s: Path(s).resolve())
    args = parser.parse_args()
    main(args.micromath, args.curriculum, args.dk, args.output)
