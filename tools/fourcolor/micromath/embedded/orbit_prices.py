"""Arithmetic of the three split prices for a five, six, five sector.

Read the proposed prices, enumerate the actual budget and orbit tests,
then prove the resulting signed sums in stock Boolean Micromath.
"""

from argparse import ArgumentParser
from collections import Counter
from functools import cache
from itertools import product
from math import gcd
from pathlib import Path
import re

from hex_ribbon import choices, painted, rings
from layer_laws import Law
from midpoint import prove_laws
from phase_splice_law import decode
from port_laws import measure
from readback import require
from strand_laws import broken_join


def rename(w):
    names = {}
    u = tuple(names.setdefault(x, len(names)) for x in w)
    # An odd cycle uses at least three colours. Complete the bijection.
    for x in range(4):
        names.setdefault(x, len(names))
    return u, names


@cache
def fillings(w):
    """The rim contains five external sites and four neighbours of the hub.

    The first five sites have respective incidences X, XY, Y, YZ, Z
    with the three low neighbours. U,V,W,T follow them around the rim.
    A conflict on the measured edge is the only one permitted.
    """
    u, v, s, t = w[5:]
    x_ok = set(range(4)) - {t, *w[:2]}
    y_ok = set(range(4)) - set(w[1:4])
    z_ok = set(range(4)) - {u, *w[3:5]}
    count = [0] * 8
    for x, y, z, h in product(x_ok, y_ok, z_ok, range(4)):
        if x == y or y == z:
            continue
        rim = (x, y, z, u, v, s, t)
        if h not in rim:
            count[7] += 1
        elif rim.count(h) == 1:
            count[rim.index(h)] += 1
    return tuple(count)


def prices(source):
    text = source.read_text().split("def row (b : ℕ) : ℕ :=\n  ")[1].split("\n\n/--")[0]
    entries = iter(re.findall(r"^    (\d+)", text, re.M))
    data = []

    def node(lo, hi):
        if hi-lo == 1:
            val = next(entries)
            n = int(val)
            require(n % 512 > 0, "row width")
            data.append(n)
            return val
        mid = (lo + hi) // 2
        return (f"(if b < {mid} then\n    {node(lo, mid)} "
                f"else\n    {node(mid, hi)})")

    require(text == node(0, 256) and next(entries, None) is None, "row decision tree")
    return data


def fee(data, w, a):
    """The first column is fixed by the split, the second is a choice within it."""
    require(w[0] == 0 and a in (1, 2, 3), "normalised split")
    b = sum(1 << j for j, t in enumerate(w[1:]) if t not in (0, a))
    coord = 2 if a == 2 else 1
    x = sum(1 << j for j, t in enumerate(w[1:]) if t & coord)
    key = min(x, x ^ b)
    row = data[b]
    slot = key * ((row >> 9) % 512) % 257 % (row % 512)
    val = (row >> (18+17*slot)) % 131072
    if val % 256 != key:
        return 0
    p = val >> 8
    return 4096 if p == 255 else p if p < 256 else 256-p


def reduce_sum(row):
    """Cancel exact opposites and divide by a common positive integer."""
    c = Counter(row)
    terms = tuple(x for x in sorted(c) if x for _ in range(c[x] - c[-x]))
    common = gcd(*terms) or 1
    short = tuple(x // common for x in terms)
    require(sum(row) == common * sum(short), "same signed sum")
    return short


def primitive(source, cost):
    """Signed word and orbit rows before padding for the adder."""
    data = prices(source)
    raw = set()
    for w in rings(9):
        u, perm = rename(w)
        fills = fillings(u)
        require(fills == fillings(w), "colour symmetry")
        if not fills[7]:
            for a in range(1, 4):
                require(fee(data, w, a) == fee(data, u, perm[a]), "permuted price")
            raw.add(u)
    words, orbits = set(), set()
    diagrams = live = 0
    for w in sorted(raw):
        words.add(reduce_sum(cost(w) + [-fee(data, w, a) for a in range(1, 4)]))
        for a in range(1, 4):
            for masks in choices(w, a):
                diagrams += 1
                terms = []
                for mask in masks:
                    u, perm = rename(painted(w, a, mask))
                    if u not in raw:
                        break
                    terms.append((u, perm[a]))
                else:
                    live += 1
                    orbits.add(tuple(sorted(terms)))
    require((len(raw), diagrams, live, len(orbits)) == (652, 12492, 6372, 1545),
            "complete normalised domain")
    bills = {reduce_sum([fee(data, u, b) for u, b in terms]) for terms in orbits}
    return words, bills


def accounts(source):
    def growth(w):
        n = fillings(w)
        return [16*(n[3]+n[4]) - 36*n[0]]

    words, bills = primitive(source, growth)
    require((len(words), len(bills)) == (89, 237), "primitive rows")
    groups = {4: [], 8: [], 16: []}
    for terms in sorted(words | bills):
        if not terms:
            continue
        size = next(n for n in groups if len(terms) <= n)
        require(all(-256 <= t < 256 for t in terms), "nine-bit offset")
        groups[size].append(terms + (0,) * (size-len(terms)))
    return groups


class Account(Law):
    """A signed term t is stored as 256+t. Add without dropping a carry."""

    def __init__(self, t, size, rows):
        super().__init__(t, f"sum{size}")
        self.rows = rows
        require(0 < len(rows) <= 1024, "selector")

        def lut(values, v=2):
            if all(x == values[0] for x in values):
                return 1 if values[0] else -1
            lo, hi = lut(values[0::2], v+1), lut(values[1::2], v+1)
            if lo == hi:
                return lo
            return self.any([self.both(-v, lo), self.both(v, hi)])

        def plus(a, b):
            carry, out = -1, []
            for x, y in zip(a, b, strict=True):
                z = self.xor(x, y)
                out.append(self.xor(z, carry))
                carry = self.any([self.both(x, y), self.both(z, carry)])
            return out + [carry]

        # Each unused index gets the first row.
        full = rows + [rows[0]] * ((1 << (len(rows)-1).bit_length()) - len(rows))
        level = [[lut([(x+256) >> k & 1 for x in column]) for k in range(9)]
                 for column in zip(*full, strict=True)]
        self.wires = []
        while True:
            self.wires.extend(x for col in level for x in col)
            if len(level) == 1:
                break
            level = [plus(a, b) for a, b in zip(level[::2], level[1::2], strict=True)]
        total = level[0]
        valid = lut([i < len(rows) for i in range(len(full))])
        self.finish([valid, -total[-1]])
        self.strict = self.sym(self.both(total[-1], self.any(total[:-1])))


def sample(rows, i):
    i %= 1 << (len(rows)-1).bit_length()
    terms = rows[i] if i < len(rows) else rows[0]
    level, width = [x+256 for x in terms], 9
    wires = []
    while True:
        require(all(0 <= n < 2**width for n in level), "exact addition")
        wires.extend((x >> k) & 1 for x in level for k in range(width))
        if len(level) == 1:
            break
        level = [a+b for a, b in zip(level[::2], level[1::2], strict=True)]
        width += 1
    return wires, sum(terms) > 0


def readback(raw, cases):
    inspect_sums(decode(raw, cases), cases)


def inspect_sums(reader, cases):
    read, neg, parts, full = reader
    for case in cases:
        samples = [sample(case.rows, i) for i in range(1024)]
        expected = zip(*(row for row, _ in samples), strict=True)
        for x, column in zip(case.wires, expected, strict=True):
            actual = read(case.symbols[abs(x)]) ^ (full if x < 0 else 0)
            require(actual == sum(bit << i for i, bit in enumerate(column)), "addition wire")
        limit = 1 << (len(case.rows)-1).bit_length()
        active = sum(int(i % limit < len(case.rows)) << i for i in range(1024))
        left, right = parts(neg(case.goal))
        require(read(left) == active and right == case.sym(-case.wires[-1]), "top bit goal")
        require(read(case.goal) == full, "nonnegative")
        strict = sum(test << i for i, (_, test) in enumerate(samples))
        require(read(case.strict) == strict != full, "equality occurs")


def main(um, bridge, dk, folder, source):
    groups = accounts(source)

    def laws(t):
        out = [Account(t, key, values) for key, values in groups.items()]
        for obj in out:
            print(obj.n, len(obj.rows), "rows", len(obj.gates), "gates", flush=True)
        return out

    prove_laws(um, bridge, dk, folder, 4, laws, readback, lambda c: c[0].strict)
    measure(um, folder)
    broken_join(um, folder)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    for argument in ("micromath", "curriculum", "dk", "output", "source"):
        parser.add_argument(argument, type=lambda s: Path(s).resolve())
    args = parser.parse_args()
    main(args.micromath, args.curriculum, args.dk, args.output, args.source)
