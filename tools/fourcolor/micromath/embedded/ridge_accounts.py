"""An anchored alternating charge bound and its two-step composition."""

from argparse import ArgumentParser
from pathlib import Path

from layer_laws import Law
from midpoint import prove_laws
from phase_splice_law import decode
from port_laws import measure
from readback import require
from strand_laws import broken_join


# Divide the integral weights in StraightRidgeHeights by two.
# The shared middle index is an actual state of the account.
ROWS = (
    (0, 0, 0, 0, 0, 0, None, None),
    (1, None, None, 1, 0, None, None, None),
    (0, 0, 0, 2, 2, 0, None, None),
    (3, 4, 3, 3, 2, 0, 0, -1),
    (None, 4, 4, 3, 2, None, None, None),
    (6, None, None, 3, None, None, None, None),
    (6, None, None, 6, None, None, None, None),
    (7, None, None, 7, 6, None, None, None),
)
PEAK = ((0, -3), (-2, -2), (-2, -3), (-3, -3), (-4, -3), (-6, -3), (-6, -6), (-7, -7))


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

        def transition(xs, ys):
            pairs = [(self.both(xs[i], ys[j]), v+1)
                     for i, row in enumerate(ROWS) for j, v in enumerate(row) if v is not None]
            return self.any(g for g, _ in pairs), word(pairs, 4)

        def score(z, offset, flip):
            pairs = [(self.both(r, 8 if s else -8), offset + PEAK[i][s ^ flip])
                     for i, r in enumerate(z) for s in range(2)]
            return word(pairs, 4)

        rows = [indicator(2, i) for i in range(8)]
        cols = [indicator(5, j) for j in range(8)]
        present, wt = transition(rows, cols)
        base = score(rows, 7, 0)
        first = plus(wt, base)
        self.wires = [present, *wt, *base, *first]
        if name == "one":
            budget = score(cols, 11, 1)
            self.wires.extend(budget)
            self.finish([present, larger(first, budget+[-1])])
            wrong = larger(first, score(cols, 11, 0)+[-1])
            self.broken = t.neg(self.sym(self.both(present, wrong)))
        else:
            last = [indicator(9, k) for k in range(8)]
            good, extra = transition(cols, last)
            total = plus(first, extra+[-1])
            budget = score(last, 15, 0)
            self.wires.extend([good, *extra, *total, *budget])
            self.finish([present, good, larger(total, budget+[-1, -1])])


def point(w, label):
    i, j, s, k = w & 7, w >> 3 & 7, w >> 6 & 1, w >> 7 & 7
    a, b = ROWS[i][j], ROWS[j][k]
    ok = a is not None
    h = [ok]

    def append(n, size):
        assert 0 <= n < 1 << size
        h.extend((n >> q) & 1 for q in range(size))

    wt = 0 if a is None else a+1
    base = PEAK[i][s]+7
    append(wt, 4)
    append(base, 4)
    append(wt+base, 5)
    if label == "one":
        budget = PEAK[j][1-s]+11
        append(budget, 4)
        return [ok, wt+base > budget], h, not ok or wt+base <= PEAK[j][s]+11
    h.append(b is not None)
    extra = 0 if b is None else b+1
    budget = PEAK[k][s]+15
    append(extra, 4)
    append(wt+base+extra, 6)
    append(budget, 4)
    return [ok, b is not None, wt+base+extra > budget], h, True


def readback(raw, cases):
    read, neg, parts, full = decode(raw, cases)
    require(sum(v is not None for r in ROWS for v in r) == 34, "steps")
    require(len(cases) == 2, "step and composition")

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
        return [Account(t, label) for label in ("one", "two")]

    prove_laws(um, bridge, dk, folder, 4, laws, readback, lambda c: c[0].broken)
    measure(um, folder)
    broken_join(um, folder)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    for argument in ("micromath", "curriculum", "dk", "output"):
        parser.add_argument(argument, type=lambda s: Path(s).resolve())
    args = parser.parse_args()
    main(args.micromath, args.curriculum, args.dk, args.output)
