"""Join two complete shore supports on a square or a pentagon."""

from argparse import ArgumentParser
from functools import reduce
from itertools import combinations
from operator import or_
from pathlib import Path

from layer_laws import Law
from midpoint import prove_laws
from phase_splice_law import decode
from phase_width import columns
from port_laws import measure
from readback import require


class Shore(Law):
    def __init__(self, terms, name):
        super().__init__(terms, name)
        require(len(terms.inputs) == 20, "two ten-state supports")
        left, right = list(range(2, 12)), list(range(12, 22))

        def every(row):
            return -self.any([-t for t in row])

        if name == "square":
            # aabb, abba, abab. Both diagonals and escape from abab.
            fills, escapes = [], []
            for a, b, d in (left[:3], right[:3]):
                fills.extend((self.any([a, d]), self.any([b, d])))
                escapes.append(self.any([-d, a, b]))
            fields = [every(fills), every(escapes)]
        else:
            cones, balance, ears, pairs = [], [], [], []
            for p, q in ((left, right), (right, left)):
                def a(i):
                    return p[i % 5]

                def b(i):
                    return p[5 + i % 5]

                def fan(i):
                    return self.any([a(i), b(i), b(i-2), b(i+2)])

                cones.append(self.any(p[:5]))
                for i in range(5):
                    balance.append(-self.xor(self.any([a(i+1), b(i+2)]),
                                             self.any([a(i), b(i-1)])))
                    alt = self.any([q[(i-2) % 5], q[(i+2) % 5]])
                    ears.append(self.any([fan(i), -q[5+i], alt]))
                    pairs.append(self.any([fan(i-1), fan(i+1), q[5+i], alt]))
            fields = list(map(every, (cones, balance, ears, pairs)))

        size = 3 if name == "square" else 10
        apart = every([-self.both(left[j], right[j]) for j in range(size)])
        self.finish([*fields, apart])
        self.omitted = [terms.neg(terms.conjoin(
            [self.sym(k) for j, k in enumerate(self.constraints) if j != i]))
            for i in range(1, len(fields))]


def expected():
    # Build the same ten types from the words on the vertices.
    # A has exactly one singleton vertex, B one equal opposite pair.
    masks = list(columns(20))
    full = (1 << (1 << 20)) - 1
    square = [full, full, full]
    five = [full] * 5
    types = {}
    for u, v in combinations(range(5), 2):
        colour, reading = 0, []
        for j in range(5):
            reading.append(colour)
            colour ^= 1 if j == u else 2 if j == v else 3
        single = [j for j, c in enumerate(reading) if reading.count(c) == 1]
        equal = [j for j in range(5) if reading[j-1] == reading[(j+1) % 5]]
        key = single[0] if len(single) == 1 else 5 + equal[0]
        types[key] = ({u, v}, single, equal)
    require(set(types) == set(range(10)), "ten different singleton pairs")
    for start in (0, 10):
        p = masks[start:start+10]
        q = masks[10-start:20-start]
        a, b, d = p[:3]
        square[0] &= (a | d) & (b | d)
        square[1] &= (full ^ d) | a | b
        square[2] &= full ^ reduce(or_, (x & y for x, y in zip(p[:3], q)))
        five[0] &= reduce(or_, p[:5])
        five[4] &= full ^ reduce(or_, (x & y for x, y in zip(p, q)))
        unique = [reduce(or_, (p[k] for k, (_, s, _) in types.items() if i in s))
                  for i in range(5)]
        for i in range(5):
            groups = [0, 0]
            match, change = 0, 0
            for k, (edge, _, equal) in types.items():
                if i in edge:
                    j, = edge - {i}
                    groups[((j-i) % 5) % 2] |= p[k]
                if i in equal:
                    match |= q[k]
                    if len(equal) == 2:
                        change |= q[k]
            five[1] &= full ^ (groups[0] ^ groups[1])
            five[2] &= unique[i] | (full ^ match) | change
            five[3] &= unique[i-1] | unique[(i+1) % 5] | match
    return square, five


def readback(raw, cases):
    read, neg, parts, full = decode(raw, cases, width=20)

    def inputs(t, n):
        if n == 1:
            return [read(t)]
        a, b = parts(t)
        return inputs(a, (n+1)//2) + inputs(b, n//2)

    for law, values in zip(cases, expected(), strict=True):
        require(inputs(neg(law.goal), len(values)) == values, "serialized hypotheses")
        require(read(law.goal) == full, law.n)
        failures = [(full ^ read(t)).bit_count() for t in law.omitted]
        require(all(failures), "indispensable assumptions")
        print(law.n, "countermodels on dropping each move", failures)
        if law.n == "pentagon":
            cones, balance, ears, pairs, apart = values
            residue = cones & balance & apart
            counts = [x.bit_count() for x in (residue, residue & ears, residue & pairs,
                                               residue & ears & pairs)]
            require(counts == [90, 40, 10, 0], "joint support counts")
            print("disjoint balanced cone supports, with ears, with pairs, both", counts)


def main(um, bridge, dk, folder):
    prove_laws(um, bridge, dk, folder, 5,
               lambda t: [Shore(t, name) for name in ("square", "pentagon")],
               readback, lambda cases: cases[1].omitted[-1])
    measure(um, folder)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    for name in ("micromath", "curriculum", "dk", "output"):
        parser.add_argument(name, type=lambda s: Path(s).resolve())
    args = parser.parse_args()
    main(args.micromath, args.curriculum, args.dk, args.output)
