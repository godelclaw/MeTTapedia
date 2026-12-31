"""A common component mask on a two-round example.

On the hexagonal wheel start with centre zero and a,b,c,a,b,c around
the rim. In each of the three directions the six marks are paired by
the actual components. The same parity law applies in all three orders.
Use it once for each bit of the colour.
"""

from argparse import ArgumentParser
from functools import reduce
from pathlib import Path
import shutil

from compose import link
from layer_laws import Law
from midpoint import prove_laws
from pentagon_laws import wrong_projection
from phase_splice_law import decode
from port_laws import measure
from readback import require
from reindex import Reindex
from replay import rejected, verify


class Paired(Law):
    def __init__(self, terms, turn):
        super().__init__(terms, "pair" + str(turn))
        positions = [2 + (i + turn) % 6 for i in range(6)]
        a, b, c, delta = range(8, 12)
        self.rename = [self.sym(k) for k in (*positions, a, b, c, delta)]

        def parity(masks):
            bits = [self.xor(x, self.both(delta, m))
                    for x, m in zip(positions, masks, strict=True)]
            return reduce(self.xor, bits)

        before = reduce(self.xor, positions)
        after = parity([a, b, b, a, c, c])
        split = parity([a, b, b, c, c, c])
        self.observe = (before, after, split)
        self.finish([self.any([before, after]), -self.both(before, after)])
        self.broken = terms.neg(self.sym(self.xor(before, split)))


def readback(raw, cases):
    read, neg, _, full = decode(raw, cases, 10)
    # Pairs from the hub spoke of the chosen colour and the
    # two remaining bichromatic edges, in physical ring order.
    pairings = [
        ((0, 3), (1, 2), (4, 5)),
        ((1, 4), (2, 3), (5, 0)),
        ((2, 5), (3, 4), (0, 1)),
    ]
    for case, pairs in zip(cases, pairings, strict=True):
        def wire(lit):
            return read(case.symbols[abs(lit)]) ^ (full if lit < 0 else 0)

        broken = read(neg(case.broken))
        require(broken and read(case.goal) == full, "shared hub component matters")
        observed = list(map(wire, case.observe))
        for code in range(1024):
            bit = 1 << code
            initial = code & 63
            choices = [(code >> j) & 1 for j in (6, 7, 8)]
            delta = code >> 9
            change = 0
            for choose, (i, j) in zip(choices, pairs, strict=True):
                if choose and delta:
                    change |= (1 << i) | (1 << j)
            after = initial ^ change
            split = after ^ ((delta & (choices[0] ^ choices[2])) << pairs[0][1])
            expected = tuple(s.bit_count() % 2 for s in (initial, after, split))
            require(tuple(bool(k & bit) for k in observed) == expected, "wheel bit")
            require(bool(broken & bit) == (expected[0] != expected[2]), "split component")


def main(um, bridge, dk, folder):
    direct, shared = folder / "direct", folder / "shared"
    cases = []
    transport = None

    def make(terms):
        nonlocal transport
        cases.extend(Paired(terms, turn) for turn in range(3))
        transport = Reindex(terms, ((cases[0].goal, c.goal, c.rename) for c in cases[1:]))
        return cases

    prove_laws(um, bridge, dk, direct, 4, make, readback, lambda c: c[0].broken)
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
