"""One unavailable spoke leaves ten equally frequent hexagon patterns.

The Micromath goal is the pointwise part. In each of twelve partitions
the signed crossing test equals a difference of pattern indicators.
Lean sums over the orbit and proves the cancellation and the counts.
"""
from argparse import ArgumentParser
from pathlib import Path
import shutil

from compose import link
from midpoint import prove_laws
from pentagon_laws import wrong_projection
from phase_splice_law import decode
from port_laws import measure
from readback import require
from reindex import Reindex
from replay import rejected, verify
from rim_floor import Rim

# Position zero has colour zero after translation. The two sides of a
# row list the labels with coefficient +1 and -1, respectively.
ROWS = (
    ("101001", (6,), (0,)),
    ("111010", (6,), (2,)),
    ("101110", (3,), (2,)),
    ("101011", (9,), (2,)),
    ("101100", (6, 11), (10, 7)),
    ("101101", (4,), (8,)),
    ("110110", (1,), (7,)),
    ("100101", (3,), (7,)),
    ("110100", (3,), (8,)),
    ("110101", (11,), ()),
    ("100110", (11, 9), (8, 12)),
    ("110010", (9,), (5,)),
)
ORDINARY = ("010123", "012103", "010203", "012023", "010232",
            "012303", "010213", "012013", "012032", "012302")
TIED = ("010231", "012031", "012301")


def starts(mask):
    return [i for i in range(6) if mask[i] != mask[i-1]]


def mirror(j):
    mask = ROWS[j][0]
    return next(i for i, row in enumerate(ROWS) if row[0] == mask[0] + mask[:0:-1])


class Test(Rim):
    def __init__(self, terms, j):
        super().__init__(terms, "cut" + str(j))
        source = min(j, mirror(j))
        order = [1, 2, 3, 4, 5]
        if source != j:
            order.reverse()
        word = [(-1, -1)] + [(2*i, 2*i+1) for i in order]
        self.wires = [self.sym(t) for pair in word[1:] for t in pair]

        def same(i, k):
            return self.all_of(-self.xor(a, b) for a, b in zip(word[i], word[k], strict=True))

        proper = self.all_of(-same(i, i-1) for i in range(6))
        repeated = self.any(same(0, i) for i in (2, 3, 4))
        present = [self.any(self.both(a if c & 1 else -a, b if c & 2 else -b)
                            for a, b in word[1:]) for c in (1, 2, 3)]
        premise = self.all_of([proper, repeated, *present])
        labels = []
        for i, pivot in enumerate([2, 2, 2, 2, 3], 1):
            tie = same(i, 1 + (i+1) % 5)
            first = same(0, pivot)
            labels.extend([self.both(tie, first), self.both(tie, -first)])
        labels.extend(self.both(same(1, 5), same(0, i)) for i in (2, 3, 4))
        mask, plus, minus = ROWS[source]
        i, k, u, v = starts(mask)
        # Three nonzero binary linear forms give the three partitions of
        # four colours into two pairs. The zero layer contains position zero.
        layers = [(a, b, self.xor(a, b)) for a, b in word]
        matches = self.any(self.all_of(-t if m == "1" else t
                                       for m, t in zip(mask, layer, strict=True))
                           for layer in zip(*layers, strict=True))
        odd = self.xor(same(i, u), same(k, v))
        actual = [self.both(matches, -odd), self.both(matches, odd)]
        expected = [self.any(labels[t] for t in side) for side in (plus, minus)]
        failure = self.any(self.xor(x, y) for x, y in zip(actual, expected, strict=True))
        self.finish([premise, failure])
        self.fields = [self.sym(t) for t in [premise, *actual, *expected]]
        # Exchange the two signs.
        self.broken = terms.neg(terms.conjoin([self.sym(premise),
                                                self.sym(self.xor(actual[0], expected[1]))]))


def inspect(raw, cases):
    read, neg, parts, full = decode(raw, cases)
    require(len(cases) == len(ROWS) == 12, "one equation per test")
    labels = ORDINARY + TIED
    totals = [0]*len(labels)
    for j, (mask, plus, minus) in enumerate(ROWS):
        inputs = [0]*5
        i, k, u, v = starts(mask)
        for code in range(1024):
            w = [0] + [(code >> (2*t)) & 3 for t in range(5)]
            if 0 not in w[1:] or len(set(w)) < 4 or any(w[t] == w[t-1] for t in range(6)):
                continue
            names = {}
            tag = labels.index("".join(str(names.setdefault(t, len(names))) for t in w))
            if j == 0:
                totals[tag] += 1
            # This time name the colour paired with zero directly. Sum
            # the signed tests in the original order, also for reflections.
            pay = 0
            for other in (1, 2, 3):
                if all((t in (0, other)) == (m == "1") for t, m in zip(w, mask, strict=True)):
                    pay += 1 if (w[i] == w[u]) == (w[k] == w[v]) else -1
            require(pay == int(tag in plus) - int(tag in minus), "signed row")
            for r, bit in enumerate((True, pay == 1, pay == -1, tag in plus, tag in minus)):
                inputs[r] |= int(bit) << code
        case = cases[j]
        values = list(map(read, case.fields))
        require(values[0] == inputs[0], "hexagon hypotheses")
        require(all(((a ^ b) & inputs[0]) == 0 for a, b in zip(values, inputs, strict=True)),
                "crossings and labels")
        guard, failure = parts(neg(case.goal))
        require(guard == case.fields[0] and read(failure) ==
                ((values[1] ^ values[3]) | (values[2] ^ values[4])), "two signed comparisons")
        require(read(case.goal) == full and read(case.broken) != full, "reversed signs")
    require(totals == [6]*13, "all normalized cases and all six names")


def main(um, bridge, dk, folder):
    direct, shared = folder / "direct", folder / "shared"
    cases = []
    transport = None

    def make(terms):
        nonlocal transport
        cases.extend(Test(terms, j) for j in range(len(ROWS)))
        transport = Reindex(terms, ((cases[mirror(j)].goal, case.goal, case.wires)
                                    for j, case in enumerate(cases) if j > mirror(j)))
        for case in cases:
            case.reversed = terms.conjoin([t.broken if t is case else t.goal for t in cases])
        return cases

    prove_laws(um, bridge, dk, direct, 4, make, inspect, lambda row: row[0].broken)
    shared.mkdir()
    for name in ("join", "challenge.umd", "all.umd"):
        shutil.copy2(direct / name, shared / name)
    sources = [case for j, case in enumerate(cases) if j <= mirror(j)]
    for case in sources:
        (shared / case.n).mkdir()
        shutil.copy2(direct / case.n / "proof.ump", shared / case.n / "proof.ump")
    terms = cases[0].terms
    root = terms.conjoin([case.goal for case in cases])
    require(terms.dump(root) == (shared / "challenge.umd").read_bytes(), "same target")
    steps = link(bridge, dk, shared, sources, root, derived=transport)
    print(steps, "linking instructions", verify(um, shared, shared / "all.ump"))
    wrong_projection(um, shared, steps)
    for j, case in enumerate(cases):
        bad = folder / ("reversed-" + str(j))
        bad.mkdir()
        raw = terms.dump(case.reversed)
        require(len(raw) == len(terms.dump(root)), "fixed declarations")
        (bad / "challenge.umd").write_bytes(raw)
        for output in (direct, shared):
            rejected(um, bad, output / "all.ump")
    for output in (direct, shared):
        measure(um, output)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    for name in ("micromath", "curriculum", "dk", "output"):
        parser.add_argument(name, type=lambda s: Path(s).resolve())
    args = parser.parse_args()
    main(args.micromath, args.curriculum, args.dk, args.output)
