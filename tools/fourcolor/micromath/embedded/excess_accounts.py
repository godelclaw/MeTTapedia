"""Verify the flat and alternating rim inequalities on all pairs of exported modes."""

from argparse import ArgumentParser
from pathlib import Path

from layer_laws import Law
from midpoint import prove_laws
from phase_splice_law import decode
from port_laws import measure
from readback import require
from strand_laws import broken_join


def matrix(source):
    """Take the maximum charge for each ordered pair. Keep both phase heights."""
    fees = {}
    count = 0
    for line in source.read_text().splitlines():
        if not line.startswith("rim "):
            continue
        row = tuple(map(int, line.split()[1:]))
        require(len(row) == 11, "joint fields")
        x, y, w = row[:5], row[5:10], row[10]
        for z in (x, y):
            require(z[:2] in ((0, 0), (0, 1), (1, 1)), "five, six or high")
        fees[x, y] = max(fees.get((x, y), w), w)
        count += 1
    modes = sorted({v for pair in fees for v in pair})
    require((count, len(modes), len(fees)) == (3388, 30, 222), "full projection")
    return modes, {(modes.index(x), modes.index(y)): w for (x, y), w in fees.items()}


def base(x, label):
    return 19 * (1-x[0]) if label == "flat" else 36 - 30*x[1]


def height(x, label, turn):
    if label == "flat":
        return x[4]
    return x[2 + ((label == "odd") ^ int(turn))]


class Account(Law):
    def __init__(self, t, name, modes, fees):
        super().__init__(t, name)

        def indicator(first, v):
            return -self.any(-(first+k) if v >> k & 1 else first+k for k in range(5))

        def word(pairs):
            require(all(0 <= v < 128 for _, v in pairs), "exact signed encoding")
            return [self.any(g for g, v in pairs if v >> k & 1) for k in range(7)]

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

        rows = [indicator(2, i) for i in range(len(modes))]
        cols = [indicator(7, j) for j in range(len(modes))]
        present = [(self.both(rows[i], cols[j]), w+48-base(modes[i], name))
                   for (i, j), w in fees.items()]
        ok = self.any(g for g, _ in present)
        charge = word(present)
        first = word([(r, 18+height(x, name, False)) for r, x in zip(rows, modes)])
        total = plus(first, charge)

        def terminal(turn):
            return word([(r, 66+height(y, name, turn)) for r, y in zip(cols, modes)])

        stay, flip = terminal(False), terminal(True)
        change = self.any(r for r, x in zip(rows, modes) if x[1])
        last = [self.any([self.both(change, a), self.both(-change, b)])
                for a, b in zip(flip, stay)]
        self.wires = [ok, *charge, *first, *total, change, *stay, *flip, *last]
        self.finish([ok, larger(total, last+[-1])])
        if name == "even":
            wrong = larger(total, stay+[-1])
            self.broken = t.neg(self.sym(self.both(ok, wrong)))


def point(w, label, modes, fees):
    i, j = w & 31, w >> 5
    ok = (i, j) in fees
    h = [ok]

    def append(n, size):
        require(0 <= n < 1 << size, "no truncation")
        h.extend((n >> q) & 1 for q in range(size))

    p = {"even": 2, "odd": 3, "flat": 4}[label]
    turn = i < len(modes) and modes[i][1]
    first = modes[i][p]+18 if i < len(modes) else 0
    charge = 0
    if ok:
        gap, nonfive = modes[i][:2]
        limit = (0 if gap else 19) if p == 4 else (6 if nonfive else 36)
        charge = 48+fees[i, j]-limit
    total = first+charge
    append(charge, 7)
    append(first, 7)
    append(total, 8)
    h.append(turn)
    stay = 66+modes[j][p] if j < len(modes) else 0
    flip = 66+modes[j][5-p if p < 4 else p] if j < len(modes) else 0
    last = flip if turn else stay
    for s in (stay, flip, last):
        append(s, 7)
    return [ok, total > last], h, not ok or total <= stay


def readback(raw, cases, modes, fees):
    read, neg, parts, full = decode(raw, cases)
    require([c.n for c in cases] == ["even", "odd", "flat"], "three laws")

    def gates(t, row):
        if len(row) == 1:
            require(t == row[0], "literal")
        else:
            x, y = parts(t)
            m = (len(row)+1)//2
            gates(x, row[:m])
            gates(y, row[m:])

    for case in cases:
        samples = [point(w, case.n, modes, fees) for w in range(1024)]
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


def main(um, bridge, dk, folder, export):
    modes, fees = matrix(export)

    def laws(t):
        return [Account(t, label, modes, fees) for label in ("even", "odd", "flat")]

    def inspect(raw, cases):
        readback(raw, cases, modes, fees)

    prove_laws(um, bridge, dk, folder, 4, laws, inspect, lambda c: c[0].broken)
    measure(um, folder)
    broken_join(um, folder)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    for argument in ("micromath", "curriculum", "dk", "output", "export"):
        parser.add_argument(argument, type=lambda s: Path(s).resolve())
    args = parser.parse_args()
    main(args.micromath, args.curriculum, args.dk, args.output, args.export)
