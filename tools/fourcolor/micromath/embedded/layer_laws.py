"""Micromath Boolean phase laws and six universal layer-colouring applications."""

from argparse import ArgumentParser
from itertools import product
from pathlib import Path
from struct import iter_unpack, unpack_from
import json

from circuit import AND, TRUE, Order
from layers import check, profile, verify, validate, refine
from midpoint import prove_laws
from replay import rejected


class Law(Order):
    def __init__(self, terms, name):
        self.terms, self.n = terms, name
        self.symbols = [None, TRUE, *terms.inputs.values()]
        self.gates = {}

    def finish(self, constraints):
        self.constraints = constraints
        self.bad = self.terms.conjoin([self.sym(t) for t in constraints])
        self.goal = self.terms.neg(self.bad)

    def xor(self, a, b):
        return self.both(self.any([a, b]), -self.both(a, b))


class Local(Law):
    def __init__(self, terms, name):
        super().__init__(terms, name)
        a, b, c, x, y, z = range(2, 8)
        xor = self.xor
        ab, bc, ca = xor(a, b), xor(b, c), xor(c, a)
        if name == "triangle":
            # Horizontal differences must be one. On crossing darts take
            # the XOR of the face bit x and the first bit of the source.
            def edge(t, u):
                return self.any([-t, xor(x, u)])
            self.finish([self.any([ab, bc]), xor(xor(edge(ab, a), edge(bc, b)), edge(ca, c))])
        elif name == "reverse":
            # Across a crossing, the face bit and source bit both change.
            self.finish([ab, xor(x, y), xor(xor(x, a), xor(y, b))])
        elif name == "reading":
            # The face indicator read from either crossing agrees.
            xy, yz, zx = xor(x, y), xor(y, z), xor(z, x)
            self.finish([self.any([ab, xy]), self.any([bc, yz]), self.any([ca, zx]),
                         ab, bc, xor(xor(xy, a), xor(yz, b))])
        elif name == "ear":
            # The lower corners agree in first bit, the upper one differs.
            # The XOR of the three colours is the upper colour with phase flipped.
            self.finish([-ab, bc, xor(x, y),
                         self.any([xor(xor(xor(a, b), c), c), -xor(xor(xor(x, y), z), z)])])
        elif name == "periodic":
            # Row bits a,b. The two columns have zero flags c,x.
            # y is the old column parity. At wrap an odd width ends even.
            def slot(low, high, zero, parity):
                shifted = -xor(high, low)
                other = xor(high, parity)
                return xor(low, zero), self.any([self.both(zero, shifted),
                                                self.both(-zero, other)])

            def conflict(u, v):
                return self.both(-xor(u[0], v[0]), -xor(u[1], v[1]))

            left = slot(a, b, c, y)
            right = slot(a, b, x, self.both(-x, -y))
            upper = slot(-a, xor(a, b), c, y)
            pole = (-a, xor(a, b))
            self.finish([-self.both(c, x), -self.both(self.any([c, x]), y),
                         self.any([conflict(left, right), conflict(upper, right),
                                   conflict(left, pole), -xor(left[0], upper[0])])])
        elif name == "transport":
            # Two completions differ by the same phase at both ends.
            self.finish([-ab, xor(x, y), xor(c, z), xor(xor(x, c), xor(y, z))])
        elif name == "seam":
            # Independent reconstructions of the shared port y must agree.
            self.finish([-xor(xor(x, c), xor(y, z)),
                         xor(xor(c, z), xor(x, y))])
        else:
            raise ValueError(name)

    def expected(self, bits):
        a, b, c, x, y, z = bits[:6]
        if self.n == "triangle":
            edge = lambda u, v: int(u == v or x != u)
            return [len({a, b, c}) > 1, edge(a, b) ^ edge(b, c) ^ edge(c, a)]
        if self.n == "reverse":
            return [a != b, x != y, (x ^ a) != (y ^ b)]
        if self.n == "reading":
            return [(a, x) != (b, y), (b, y) != (c, z), (c, z) != (a, x),
                    a != b, b != c, (x ^ y ^ a) != (y ^ z ^ b)]
        if self.n == "ear":
            return [a == b, b != c, x != y, (a ^ b ^ c, x ^ y ^ z) != (c, 1-z)]
        if self.n == "periodic":
            def col(row, zero, parity):
                tone = (row+1)//2+1 if zero else row//2+parity
                return (row+zero) % 2, tone % 2
            r = a + 2*b
            left, right = col(r, c, y), col(r, x, 0 if x else 1-y)
            upper = col(r+1, c, y)
            pole = ((r+1) % 2, (r+1)//2 % 2)
            return [not (c and x), not ((c or x) and y),
                    left == right or upper == right or left == pole or left[0] == upper[0]]
        if self.n == "transport":
            return [a == b, x != y, c != z, (x ^ c) != (y ^ z)]
        return [(x ^ c) == (y ^ z), (c ^ z) != (x ^ y)]


class Application(Law):
    # Keep even tautological comparisons in the statement so that every
    # edge and every endpoint can be inspected in the generated challenge.
    def both(self, a, b):
        if (a, b) not in self.gates:
            self.gates[a, b] = len(self.symbols)
            self.symbols.append(self.terms.define(AND, self.sym(a), self.sym(b)))
        return self.gates[a, b]

    def __init__(self, terms, name, rows, seed, source):
        super().__init__(terms, name)
        validate(rows)
        base = rows if seed else source
        self.base = base
        self.lift = not seed
        self.d, self.ids, self.q = profile(base, seed or (12, 38))
        check(max(self.ids) < 9)
        colours = [((2 if d % 2 == 0 else -2), (3+i if not q else -(3+i)))
                   for d, i, q in zip(self.d, self.ids, self.q, strict=True)]

        def plus(a, b):
            return tuple(self.xor(x, y) for x, y in zip(a, b, strict=True))

        if self.lift:
            check(refine(base, [0]*len(base))[0] == rows)
            colours = [(-1, -1)] * len(base) + [
                plus(colours[u], colours[v]) for u, row in enumerate(base)
                for v in sorted(row) if u < v]
        self.edges = [(u, v) for u, r in enumerate(rows) for v in r if u < v]
        if name == "oneEar":
            colours.append(plus(plus(colours[0], colours[28]), colours[24]))
            self.edges.extend((i, 32) for i in [0, 28, 24])
        self.ports = [(self.sym(x), self.sym(y)) for x, y in colours]
        self.tests = [self.any(plus(colours[u], colours[v])) for u, v in self.edges]
        bad = [-t for t in self.tests]
        if name == "turn19":
            # The two tip comparisons are complements at every phase setting.
            self.tips = [self.any(plus(colours[i], colours[j])) for i, j in ((0, 7), (10, 18))]
            bad.append(-self.xor(*self.tips))
        self.finish([self.any(bad), 1])

    def inspect(self, val, bits):
        word = [2*((d+bits[0]) % 2)+(q ^ bits[i+1])
                for d, i, q in zip(self.d, self.ids, self.q, strict=True)]
        verify(self.base, word)
        if self.lift:
            _, word = refine(self.base, word)
        if self.n == "oneEar":
            word.append(word[0] ^ word[28] ^ word[24])
        check(word == [2*val[x]+val[y] for x, y in self.ports])
        check(all(val[self.sym(t)] == (word[u] != word[v])
                  for t, (u, v) in zip(self.tests, self.edges, strict=True)))
        bad = any(word[u] == word[v] for u, v in self.edges)
        if self.n == "turn19":
            left, right = word[0] != word[7], word[10] != word[18]
            check([left, right] == [val[self.sym(t)] for t in self.tips])
            bad |= left == right
        return [bad, True]


def inspect(blob, cases):
    end = 24 + 32*unpack_from("<Q", blob, 16)[0]
    goal = unpack_from("<QQQ", blob, end)[2]
    definitions = list(iter_unpack("<4Q", blob[24+32*22:end]))
    for bits in product(range(2), repeat=10):
        def tree(t):
            return (((t[0], t[1]), t[2]), (t[3], t[4]))
        val = {0: tree(bits[:5]), 1: tree(bits[5:]), TRUE: 1}
        for z, op, i, j in definitions:
            if op in (5, 6):
                check(i == j)
                val[z] = val[i][op-5]
            elif op == 2:
                check(i == j)
                val[z] = 1-val[i]
            else:
                check(op == 3)
                val[z] = val[i] & val[j]
        for c in cases:
            want = c.expected(bits) if isinstance(c, Local) else c.inspect(val, bits)
            check(want == [val[c.sym(t)] for t in c.constraints])
            check(val[c.goal] == 1 and val[c.bad] == 0)
            if c.n == "transport" and bits[:6] == (0, 0, 0, 0, 1, 0):
                check(val[c.weakened] == 0)
        check(val[goal] == 1)


def laws(terms):
    data = json.loads(Path(__file__).with_name("hinge_packings.json").read_text())
    cases = [Local(terms, s) for s in ("triangle", "reverse", "reading", "ear", "periodic", "transport", "seam")]
    for name, seed in (("turn19", (14, 15)), ("centre19", (2,)), ("left20_22222222", (1, 5)),
                       ("left20_33333333", (4, 12)), ("oneEar", (3, 17, 18, 9, 22)),
                       ("refine42", (12, 38)), ("refine162", None)):
        source = "turn19" if name == "centre19" else name
        cases.append(Application(terms, name, data[source]["rows"], seed, data["refine42"]["rows"]))
    c = next(case for case in cases if case.n == "transport")
    c.weakened = terms.neg(terms.conjoin([c.sym(c.constraints[i]) for i in (0, 1, 3)]))
    return cases


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    for name in ("micromath", "curriculum", "dk", "output"):
        parser.add_argument(name, type=lambda s: Path(s).resolve())
    args = parser.parse_args()

    def controls(cases):
        c = next(case for case in cases if case.n == "transport")
        # Remove alternation of the second completion. Bits x=0,y=1,c=z=0, a=b
        # witness the false implication. Keep the same definitions and proof.
        directory = args.output / "missing-premise"
        directory.mkdir()
        (directory / "challenge.umd").write_bytes(c.terms.dump(c.weakened))
        rejected(args.micromath, directory, args.output / "transport/proof.ump")
        return cases[0].sym(cases[0].constraints[0])

    prove_laws(args.micromath, args.curriculum, args.dk, args.output, 4, laws, inspect, controls)
