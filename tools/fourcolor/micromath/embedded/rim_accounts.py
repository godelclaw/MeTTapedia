"""An alternating potential for the seven-mode charge bound on any odd circuit."""

from argparse import ArgumentParser
from pathlib import Path

from layer_laws import Law
from midpoint import prove_laws
from phase_splice_law import decode
from port_laws import measure
from readback import require
from strand_laws import broken_join


# Row j gives the allowed incoming steps (i, w). The upper bound in
# StraightIsolatedMachines.sevenSteps 7 7 is 2*w, before this potential.
STEPS = (
    ((4, 10), (6, 7)),
    ((1, 6), (2, 10), (3, 8), (5, 16), (6, 7)),
    ((1, 7), (2, 8), (3, 8), (4, 12), (5, 14), (6, 7)),
    ((1, 8), (2, 7), (3, 7), (4, 12), (6, 7)),
    ((1, 2), (2, 4), (3, 4), (5, 12), (6, 3)),
    ((0, 2), (1, 0), (2, 0), (3, 0), (4, 6), (6, 0)),
    ((0, 11), (1, 7), (2, 9), (3, 7), (4, 12), (5, 15), (6, 6)),
)
P = (4, 7, 6, 6, 3, 0, 6)
ALT = (
    ((0, 3, 2, 2, 3, 3, 3), (3, 2, 3, 3, 3, 3, 0)),
    ((0, 0, 1, 1, 0, 3, 0), (0, 1, 0, 0, 3, 0, 0)),
)
R = (0, 1, 2, 0, 0, 0, 0)
INNER = (1, 2, 3)


class Account(Law):
    def __init__(self, t, name):
        super().__init__(t, name)

        def indicator(first, v):
            return -self.any(-(first+k) if v >> k & 1 else first+k for k in range(3))

        def word(pairs, n):
            return [self.any(g for g, v in pairs if v >> k & 1) for k in range(n)]

        def plus(a, b):
            carry, out = -1, []
            for x, y in zip(a, b, strict=True):
                z = self.xor(x, y)
                out.append(self.xor(z, carry))
                carry = self.any([self.both(x, y), self.both(z, carry)])
            return out + [carry]

        def larger(a, b):
            result = -1
            for x, y in zip(a, b, strict=True):
                result = self.any([self.both(x, -y), self.both(result, -self.xor(x, y))])
            return result

        rows = [indicator(2, i) for i in range(7)]
        cols = [indicator(5, j) for j in range(7)]
        edges = [(self.both(rows[i], cols[j]), w)
                 for j, es in enumerate(STEPS) for i, w in es]
        present = self.any(g for g, _ in edges)
        ins = self.any(rows[i] for i in INNER)
        end = self.any(cols[i] for i in INNER)
        self.wires = [present, ins, end]
        if name == "split":
            def separated(x):
                a, b = [word(list(zip(rows, v, strict=True)), 2) for v in x]
                self.wires.extend([*a, *b])
                return self.both(self.xor(a[0], b[0]), self.both(
                    self.xor(a[1], b[1]), -self.xor(a[0], a[1])))

            anchored = self.any(separated(x) for x in ALT)
            self.wires.append(anchored)
            self.finish([self.any(rows), -self.xor(ins, anchored)])
            return

        if name == "drift":
            # 3w + 3p_i + r_j + 1 <= 27 + 3p_j + r_i.
            pairs = [(r, 3*p) for r, p in zip(rows, P, strict=True)]
            base = [(r, 27+3*p) for r, p in zip(cols, P, strict=True)]
            first = [(r, 1+v) for r, v in zip(cols, R, strict=True)]
            last = list(zip(rows, R, strict=True))
            wt = word([(g, 3*w) for g, w in edges], 6)
            accepts = [present, ins, end]
        else:
            # One bit picks either starting phase. Only the opposite phase
            # may be used on arrival, including on the last step of a loop.
            q = ALT[int(name[-1])]
            pairs = list(zip(rows, P, strict=True))
            base = [(r, 9+p) for r, p in zip(cols, P, strict=True)]

            def token(sites, opposite):
                return [(self.both(r, 8 if s else -8), q[s ^ opposite][i])
                        for i, r in enumerate(sites) for s in range(2)]

            first, last = token(cols, 1), token(rows, 0)
            wt = word(edges, 6)
            accepts = [present]

        x, y, a, b = [word(z, 6) for z in (pairs, base, first, last)]
        left, right = plus(plus(wt, x), a + [-1]), plus(y, b) + [-1]
        self.wires.extend([*wt, *x, *y, *a, *b, *left, *right])
        self.finish([*accepts, larger(left, right)])
        if name == "parity0":
            wrong = plus(plus(wt, x), word(token(cols, 0), 6) + [-1])
            self.broken = t.neg(self.sym(self.both(present, larger(wrong, right))))


def point(w, label):
    i, j, s = w & 7, w >> 3 & 7, w >> 6 & 1
    v = dict(STEPS[j]).get(i) if j < 7 else None
    h = [v is not None, i in INNER, j in INNER]

    def at(a, k):
        return a[k] if k < 7 else 0

    def append(n, size):
        assert 0 <= n < 1 << size
        h.extend((n >> k) & 1 for k in range(size))

    if label == "split":
        for z in ALT:
            for a in z:
                append(at(a, i), 2)
        h.append(any(abs(at(a, i)-at(b, i)) == 3 for a, b in ALT))
        return [i < 7, h[1] == h[-1]], h, True

    if label == "drift":
        c, x, y = 3*(v or 0), 3*at(P, i), 3*at(P, j) + 27*(j < 7)
        a, b = (j < 7)+at(R, j), at(R, i)
        checks, broken = h[:3], True
    else:
        q = ALT[int(label[-1])]
        c, x, y = v or 0, at(P, i), at(P, j) + 9*(j < 7)
        a, b = at(q[1-s], j), at(q[s], i)
        checks = [h[0]]
        broken = not h[0] or c+x+at(q[s], j) <= y+b
    for z in (c, x, y, a, b):
        append(z, 6)
    append(c+x+a, 8)
    append(y+b, 8)
    return [*checks, c+x+a > y+b], h, broken


def readback(raw, cases):
    read, neg, parts, full = decode(raw, cases)
    require(len(STEPS) == 7 and sum(map(len, STEPS)) == 36, "steps")
    require(len(cases) == 4, "four assertions")

    def gates(t, row):
        if len(row) == 1:
            require(t == row[0], "literal")
        else:
            x, y = parts(t)
            m = (len(row)+1)//2
            gates(x, row[:m])
            gates(y, row[m:])

    for case in cases:
        samples = [point(w, case.n) for w in range(1024)]
        for k, row in enumerate([case.constraints, case.wires]):
            targets = zip(*(e[k] for e in samples), strict=True)
            for x, column in zip(row, targets, strict=True):
                value = read(case.symbols[abs(x)]) ^ (full if x < 0 else 0)
                require(value == sum(int(b) << t for t, b in enumerate(column)), "wire")
        gates(neg(case.goal), list(map(case.sym, case.constraints)))
        require(read(case.goal) == full, "law")
        if hasattr(case, "broken"):
            expect = sum(int(e[2]) << i for i, e in enumerate(samples))
            require(read(case.broken) == expect != full, "forgotten phase")


def main(um, bridge, dk, folder):
    def laws(t):
        return [Account(t, label) for label in ("parity0", "parity1", "drift", "split")]

    prove_laws(um, bridge, dk, folder, 4, laws, readback, lambda c: c[0].broken)
    measure(um, folder)
    broken_join(um, folder)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    for argument in ("micromath", "curriculum", "dk", "output"):
        parser.add_argument(argument, type=lambda s: Path(s).resolve())
    args = parser.parse_args()
    main(args.micromath, args.curriculum, args.dk, args.output)
