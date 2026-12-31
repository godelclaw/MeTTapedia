"""Private pentagons on a seven. Compare seven proofs with one rotated proof.

Codes 0,1,2,3 stand for six, ordinary five, high, private five.
The last six input bits are ignored. Geometry supplies the forbidden
windows. This proof checks how those windows interact around a circle.
"""

from argparse import ArgumentParser
from pathlib import Path
import shutil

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


class Seven(Law):
    def __init__(self, terms, shift):
        super().__init__(terms, f"at{shift}")
        wires = [2*((i+shift) % 7)+2+k for i in range(7) for k in range(2)]
        self.rename = [self.sym(i) for i in wires + list(range(16, 22))]
        five = wires[::2]
        mark = wires[1::2]
        private = [self.both(a, b) for a, b in zip(five, mark, strict=True)]
        high = [self.both(-a, b) for a, b in zip(five, mark, strict=True)]
        six = [-self.any([a, b]) for a, b in zip(five, mark, strict=True)]

        def avoid(row):
            return self.any(-x for x in row)

        def clear(row, width):
            return avoid([private[i], self.any([row[i-width], row[i+width]])])

        guards = []
        for i in range(4):
            guards.extend((clear(high, 1), clear(five, 2)))
        self.finish([
            private[0], self.any(private[1:4]), *guards,
            avoid([six[6], private[0], private[1], six[2]]),
            avoid([five[0], six[1], six[2], private[3], six[4]]),
            avoid([five[3], six[2], six[1], private[0], six[6]]),
            avoid([five[6], five[0], six[1], six[2], five[3], five[4]]),
        ])
        self.broken = terms.neg(terms.conjoin([self.sym(t) for t in self.constraints[:-1]]))


def readback(raw, cases):
    read, neg, parts, full = decode(raw, cases, 20)
    require(len(cases) == 7, "seven origins")
    bits = tuple(columns(20))
    require({frozenset((i, (i+d) % 7)) for i in range(7) for d in (1, 2, 3)}
            == {frozenset((i, j)) for i in range(7) for j in range(i)}, "all distinct pairs")

    def leaves(t, n):
        if n == 1:
            return [read(t)]
        a, b = parts(t)
        return leaves(a, (n+1)//2) + leaves(b, n//2)

    for shift, case in enumerate(cases):
        def match(i, code):
            a = 2*((shift+i) % 7)
            f, m = bits[a:a+2]
            return ((f if code & 1 else full ^ f)
                    & (m if code & 2 else full ^ m))

        s, f, h, p = ([match(i, v) for i in range(7)] for v in range(4))
        f = [a | b for a, b in zip(f, p, strict=True)]
        expected = [p[0], p[1] | p[2] | p[3]]
        for i in range(4):
            expected.append(full ^ (p[i] & (h[i-1] | h[i+1])))
            expected.append(full ^ (p[i] & (f[i-2] | f[i+2])))
        expected.extend((
            full ^ (s[6] & p[0] & p[1] & s[2]),
            full ^ (f[0] & s[1] & s[2] & p[3] & s[4]),
            full ^ (f[3] & s[2] & s[1] & p[0] & s[6]),
            full ^ (f[6] & f[0] & s[1] & s[2] & f[3] & f[4]),
        ))
        require(leaves(neg(case.goal), len(expected)) == expected, "window meanings")
        require(read(case.goal) == full, "entire implication")
        require(leaves(neg(case.broken), len(expected)-1) == expected[:-1], "weakened test")
        word = sum(v << (2*((shift+i) % 7)) for i, v in enumerate([3, 0, 0, 3, 1, 0, 1]))
        require(not (read(case.broken) >> word) & 1, "the double end is essential")


def main(um, bridge, dk, folder):
    direct, shared = folder / "direct", folder / "shared"
    cases = []
    transport = None

    def make(terms):
        nonlocal transport
        cases.extend(Seven(terms, i) for i in range(7))
        transport = Reindex(terms, ((cases[0].goal, c.goal, c.rename) for c in cases[1:]))
        return cases

    prove_laws(um, bridge, dk, direct, 5, make, readback, lambda c: c[0].broken)
    shared.mkdir()
    for name in ("join", "challenge.umd", "all.umd"):
        shutil.copy2(direct / name, shared / name)
    first = cases[0]
    (shared / first.n).mkdir()
    shutil.copy2(direct / first.n / "proof.ump", shared / first.n / "proof.ump")
    root = first.terms.conjoin([c.goal for c in cases])
    require(first.terms.dump(root) == (shared / "challenge.umd").read_bytes(), "same target")
    steps = link(bridge, dk, shared, [first], root, derived=transport)
    print(steps, "linking instructions", verify(um, shared, shared / "all.ump"))
    rejected(um, direct / "broken", shared / "all.ump")
    wrong_projection(um, shared, steps)
    for output in (direct, shared):
        measure(um, output)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    for argument in ("micromath", "curriculum", "dk", "output"):
        parser.add_argument(argument, type=lambda s: Path(s).resolve())
    args = parser.parse_args()
    main(args.micromath, args.curriculum, args.dk, args.output)
