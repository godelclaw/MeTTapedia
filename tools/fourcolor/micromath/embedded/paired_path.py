"""A pair either transmits its incoming colour or allows a fresh choice.

The first component proves the transfer with free inputs. The following
four instances take their actual inputs from preceding pairs. One hub
colour is shared, with a different free side colour at each pair.
Two more inputs give an arbitrary competing assignment at any step.
"""
from argparse import ArgumentParser
from pathlib import Path
import shutil

from compose import link
from core_insert import Insert
from layer_laws import Law
from midpoint import prove_laws
from pentagon_laws import wrong_projection
from phase_splice_law import decode
from phase_width import columns
from port_laws import measure
from readback import require
from reindex import Reindex
from replay import rejected, verify


class Transfer(Insert):
    def __init__(self, terms, k):
        Law.__init__(self, terms, f"step{k}")
        a, b, hub, u, v, *sides = [(i, i+1) for i in range(2, 22, 2)]

        def ne(r, s):
            return self.any([self.xor(i, j) for i, j in zip(r, s, strict=True)])

        for x in sides[:k+1]:
            hit = self.any([-ne(a, hub), -ne(a, x)])
            fresh = self.spare(hub, x, b)
            right = tuple(self.both(-self.both(hit, -i), -self.both(-hit, -j))
                          for i, j in zip(fresh, a, strict=True))
            left = self.spare(hub, x, right)
            if x != sides[k]:
                a = right

        def legal(r, s):
            return -self.any([-ne(a, r), -ne(r, s), -ne(r, hub),
                              -ne(r, x), -ne(s, hub), -ne(s, x)])

        self.args = [self.sym(i) for t in (a, b, hub, u, v, x) for i in t]
        self.witness = [self.sym(i) for t in (left, right) for i in t]
        # Three checks. The output is legal. It avoids b exactly when
        # the current input differs from b or hits a forbidden colour.
        # With distinct guards no other legal pair can do better.
        pass_here = self.any([ne(a, b), hit])
        first = legal(left, right)
        second = -self.xor(ne(right, b), pass_here)
        third = self.any([-ne(hub, x), -legal(u, v), -ne(v, b), pass_here])
        self.observed = list(map(self.sym, (pass_here, legal(u, v), ne(hub, x),
                                           ne(right, b), ne(v, b))))
        self.tests = [self.sym(t) for t in (first, second, third)]
        self.finish([1, self.any([-first, -second, -third])])
        self.broken = terms.neg(self.goal)


def inspect(raw, cases):
    """Read the actual input trees. Evaluate the witness independently."""
    require(len(cases) == 5, "five pairs")
    read, neg, parts, full = decode(raw, cases, width=20)
    signals = list(columns(20))
    a, b, hub, u, v, *sides = [signals[i:i+2] for i in range(0, 20, 2)]

    def equal(x, y):
        return full ^ ((x[0] ^ y[0]) | (x[1] ^ y[1]))

    def colour(c):
        return [full if c & mask else 0 for mask in (1, 2)]

    def spare(x, y, z):
        rest = full
        result = [0, 0]
        for c in range(4):
            candidate = colour(c)
            used = equal(candidate, x) | equal(candidate, y) | equal(candidate, z)
            take = rest & ~used
            rest &= used
            for i, bit in enumerate(candidate):
                result[i] |= take & bit
        require(not rest, "four colours")
        return result

    def proper(r, s):
        return full ^ (equal(a, r) | equal(r, s) | equal(r, hub) |
                       equal(s, hub) | equal(r, x) | equal(s, x))

    initial = a
    available = full ^ equal(a, b)
    for k, (case, x) in enumerate(zip(cases, sides, strict=True)):
        require(list(map(read, case.args)) == a+b+hub+u+v+x, "step inputs")
        if k:
            require(case.args[:2] == cases[k-1].witness[-2:], "same wire")
        hit = equal(a, hub) | equal(a, x)
        right = [(i & hit) | (j & ~hit)
                 for i, j in zip(spare(hub, x, b), a, strict=True)]
        left = spare(hub, x, right)
        require(list(map(read, case.witness)) == left + right, "pair choice")
        passed = hit | (full ^ equal(a, b))
        allowed = proper(u, v)
        apart = full ^ equal(hub, x)
        chosen = full ^ equal(right, b)
        trial = full ^ equal(v, b)
        require(list(map(read, case.observed)) == [passed, allowed, apart, chosen, trial],
                "competing assignment")
        top, bad = parts(neg(case.goal))
        pair, last = parts(neg(bad))
        require([*parts(pair), last] == case.tests and read(top) == full, "three clauses")
        require(proper(left, right) == full and passed == chosen, "legal transfer")
        require((allowed & apart & trial & ~passed) == 0, "necessity")
        available |= equal(initial, hub) | equal(initial, x)
        require(chosen == available, "whole prefix")
        require(read(case.goal) == full and read(case.broken) == 0, "assertion")
        a = right
    print(len(cases), "pairs,", full.bit_length(), "assignments,",
          available.bit_count(), "successful fills")


def prove_chain(um, bridge, dk, folder, step, count, arity, readback, capacity=5):
    """Prove each stage directly and by reusing the generic first stage."""
    direct, shared = folder / "direct", folder / "shared"
    cases = []
    transport = None

    def make(terms):
        nonlocal transport
        cases.extend(step(terms, i) for i in range(count))
        base = cases[0]
        inputs = list(terms.inputs.values())
        require(inputs[:arity] == base.args and len(inputs) >= arity, "generic inputs")
        transport = Reindex(terms, ((base.goal, row.goal, row.args + inputs[arity:])
                                    for row in cases[1:]))
        return cases

    prove_laws(um, bridge, dk, direct, capacity, make, readback, lambda row: row[0].broken)
    shared.mkdir()
    for name in ("join", "challenge.umd", "all.umd"):
        shutil.copy2(direct / name, shared / name)
    unit = cases[0]
    (shared / unit.n).mkdir()
    shutil.copy2(direct / unit.n / "proof.ump", shared / unit.n / "proof.ump")
    terms = unit.terms
    root = terms.conjoin([case.goal for case in cases])
    require(terms.dump(root) == (shared / "challenge.umd").read_bytes(), "same target")
    steps = link(bridge, dk, shared, [unit], root, derived=transport)
    print(steps, "linking instructions", verify(um, shared, shared / "all.ump"))
    wrong_projection(um, shared, steps)
    for output in (direct, shared):
        rejected(um, direct / "broken", output / "all.ump")
        measure(um, output)


def main(um, bridge, dk, folder):
    prove_chain(um, bridge, dk, folder, Transfer, 5, 12, inspect)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    for name in ("micromath", "curriculum", "dk", "output"):
        parser.add_argument(name, type=lambda s: Path(s).resolve())
    args = parser.parse_args()
    main(args.micromath, args.curriculum, args.dk, args.output)
