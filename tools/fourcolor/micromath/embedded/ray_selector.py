"""Find a consecutive repair row from the actual endpoints on a cyclic link.

Eleven mark bits and a prefix of five enable bits describe a link of
length six to eleven. The variable-length theorem also checks that the
chosen start is unique in the overloaded case. Its six substitutions
specialize the length without restricting any mark.
"""
from argparse import ArgumentParser
from pathlib import Path
import shutil

from circuit import AND
from compose import link
from layer_laws import Law
from midpoint import prove_laws
from pentagon_laws import wrong_projection
from phase_splice_law import decode
from phase_width import columns
from port_laws import measure
from readback import require
from reindex import Reindex
from replay import rejected, verify


class Selector(Law):
    def __init__(self, terms, degree):
        super().__init__(terms, f"degree{degree or 'All'}")
        self.degree = degree
        marks = list(range(2, 13))
        flags = list(range(13, 18))
        if degree:
            # Write a string of constants, switching from true to false
            # just once. Retain the five input gates for the substitution.
            flags = []
            prev = 1
            for i in range(6, 11):
                x = -prev if i == degree else prev
                prev = len(self.symbols)
                self.gates[1, x] = prev
                self.symbols.append(terms.define(AND, self.sym(1), self.sym(x)))
                flags.append(prev)
        self.wires = list(map(self.sym, flags))
        active = [1] * 6
        for bit in flags:
            active.append(self.both(active[-1], bit))
        self.on = list(map(self.sym, active))

        def mux(c, y, n):
            return self.any((self.both(c, y), self.both(-c, n)))

        def forward(row):
            return [mux(c, y, row[0]) for c, y in zip(active[1:], row[1:], strict=True)] + row[:1]

        def back(row):
            last = row[5]
            for c, y in zip(active[6:], row[6:], strict=True):
                last = mux(c, y, last)
            return [last] + row[:-1]

        def meet(*row):
            return -self.any(-x for x in row)

        ahead, behind = forward(marks), back(marks)
        plus, minus = forward(ahead), back(behind)
        ends, start = [], []
        all_marked = -self.any(self.both(a, -b) for a, b in zip(active, marks, strict=True))
        for i, bit in enumerate(marks):
            f = self.both(ahead[i], plus[i])
            b = self.both(behind[i], minus[i])
            ends.append(meet(active[i], bit, self.any([f, b])))
            start.append(meet(active[i], -behind[i], bit, f))
        start[0] = self.any([start[0], all_marked])
        self.endpoints = list(map(self.sym, ends))
        self.choice = list(map(self.sym, start))

        # In a prefix of length 6 + k we need at least 2k + 1 endpoints.
        atleast = [1] + [-1] * 11
        for bit in ends:
            for j in range(11, 0, -1):
                atleast[j] = self.any([atleast[j], self.both(atleast[j-1], bit)])
        high = self.any(self.both(-stop, atleast[2*k+1])
                        for k, stop in enumerate(active[6:] + [-1]))
        self.over = self.sym(high)
        # All gaps must be among the three positions just before the start.
        one = forward(start)
        two = forward(one)
        three = forward(two)
        seen = -1
        errors = []
        for i, bit in enumerate(start):
            errors.append(self.both(seen, bit))
            errors.append(meet(active[i], -marks[i], -one[i], -two[i], -three[i]))
            seen = self.any([seen, bit])
        self.finish([high, self.any([*errors, -seen])])
        self.broken = terms.neg(self.goal)


def inspect(raw, cases):
    """Scan runs independently, then compare the serialized Boolean functions."""
    require([c.degree for c in cases] == [None, *range(6, 12)], "six specializations")
    read, neg, parts, full = decode(raw, cases, width=20)
    signals = list(columns(20))
    basic = []
    for d in range(6, 12):
        # Encode 2^11 choices in bit sets. The unused high marks remain free.
        summary = [0] * 24
        for word in range(1 << 11):
            m = [bool(word & (1 << i)) for i in range(d)]
            def at(i):
                return m[i % d]
            end = [at(i) and any(at(i+j) and at(i+2*j) for j in (-1, 1)) for i in range(d)]
            picks = [i for i in range(d) if not at(i-1) and all(at(i+j) for j in range(3))]
            if all(m):
                picks = [0]
            over = sum(end) > 2*(d-6)
            bad = len(picks) != 1 or any(not at(picks[0]+j) for j in range(d-3))
            require(not (over and bad), "one start followed by a full row")
            for i in range(d):
                summary[i] |= end[i] << word
                summary[11+i] |= (i in picks) << word
            summary[22] |= over << word
            summary[23] |= bad << word
        print("degree", d, "overloaded", summary[22].bit_count() >> (11-d), "of", 1 << d)
        basic.append(summary)

    for c in cases:
        premise, failure = parts(neg(c.goal))
        require(premise == c.over, "overload premise")
        require(read(c.goal) == full and read(c.broken) == 0, "assertion")
        expected = [0] * 24
        masks = [0] * 11
        for row in range(32):
            d = c.degree or 6
            while not c.degree and d < 11 and row & (1 << (d-6)):
                d += 1
            for i in range(d):
                masks[i] |= ((1 << 2048)-1) << (row*2048)
            for i, value in enumerate(basic[d-6]):
                expected[i] |= value << (row*2048)

        def extend(bits):
            for j in range(16, 20):
                bits |= bits << (1 << j)
            return bits

        flags = signals[11:16] if not c.degree else [full if i < c.degree else 0
                                                    for i in range(6, 11)]
        require(list(map(read, c.wires)) == flags, "degree controls")
        require(list(map(read, c.on)) == list(map(extend, masks)), "enabled sites")
        require(list(map(read, c.endpoints + c.choice + [premise, failure])) ==
                list(map(extend, expected)), "readback of endpoints, start, threshold and failure")


def main(um, bridge, dk, folder):
    direct, shared = folder / "direct", folder / "shared"
    cases = []
    transport = None

    def make(terms):
        nonlocal transport
        cases.extend(Selector(terms, d) for d in [None, *range(6, 12)])
        inputs = list(terms.inputs.values())
        require(inputs[11:16] == cases[0].wires and len(inputs) == 20, "generic inputs")
        transport = Reindex(terms, ((cases[0].goal, c.goal, inputs[:11] + c.wires + inputs[16:])
                                    for c in cases[1:]))
        return cases

    prove_laws(um, bridge, dk, direct, 5, make, inspect, lambda row: row[0].broken)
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


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    for name in ("micromath", "curriculum", "dk", "output"):
        parser.add_argument(name, type=lambda s: Path(s).resolve())
    args = parser.parse_args()
    main(args.micromath, args.curriculum, args.dk, args.output)
