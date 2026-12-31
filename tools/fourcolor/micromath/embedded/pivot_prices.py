"""A common proof of the growth and pivot inequalities on the same nine ports.

The five exceptional words are written out below, up to simultaneous
renaming. An exterior can give the pivot an alternative value only if
the other eight colours stay the same. Sum over the whole fibre.
"""

from argparse import ArgumentParser
from pathlib import Path

from hex_ribbon import rings
from layer_laws import Law
from midpoint import prove_laws
from orbit_prices import (Account, accounts, fillings, inspect_sums, primitive,
                          rename)
from phase_splice_law import decode
from port_laws import measure
from readback import require
from strand_laws import broken_join


EXCEPTIONS = {
    '010120213': 6,
    '010120231': 12,
    '010201023': 12,
    '010230313': 66,
    '010231321': 12,
}


def rates():
    result = {}
    for key, weight in EXCEPTIONS.items():
        w = tuple(map(int, key))
        require(rename(w)[0] == w and w[0] == w[2] and w[4] == w[6], "pivot flanks")
        row = w[:5] + w[6:]
        require(len(set(row)) == 4 and row not in result, "unambiguous exterior")
        result[row] = (weight, w[5])
    return result


def charge(table, w):
    row, names = rename(w[:5] + w[6:])
    weight, chosen = table.get(row, (0, 0))
    return -weight if names[w[5]] == chosen else weight


def pivot_rows(source):
    table = rates()
    lost = set()
    for w in rings(9):
        u, _ = rename(w)
        if fillings(w)[7]:
            continue
        value = charge(table, w)
        require(value == charge(table, u), "charge symmetry")
        if value < 0:
            lost.add("".join(map(str, u)))
            for x in range(4):
                if x not in (w[4], w[5], w[6]):
                    v = w[:5] + (x,) + w[6:]
                    require(charge(table, v) == -value, "single pivot move")
    require(lost == set(EXCEPTIONS), "all five exceptional words")
    words, bills = primitive(source, lambda w: [-fillings(w)[2], -charge(table, w)])
    require((len(words), len(bills)) == (46, 104), "pivot rows")
    return (words | bills) - {()}


def groups(growth, pivot, separate=False):
    first = {tuple(x for x in r if x) for block in accounts(growth).values() for r in block}
    second = pivot_rows(pivot)
    require((len(first), len(second), len(first & second)) == (324, 148, 21), "shared sums")
    result = {4: [], 8: [], 16: []}
    for terms in sorted(second if separate else first | second):
        require(all(-256 <= x < 256 for x in terms), "signed ranges")
        size = next(n for n in result if len(terms) <= n)
        result[size].append(terms + (0,) * (size - len(terms)))
    return result


class Pivot(Law):
    """If the current colour is zero, a missing alternative needs a neighbour.

    The repeated flank contributes just one colour. Unless an alternative
    is present, two distinct colours have to come from other neighbours.
    """

    def __init__(self, t):
        super().__init__(t, "pivot")
        a = [2, 3, 4, 5]
        flank = [6, 7, 8]
        other = [9, 10, 11]

        def pair(x):
            return self.any([self.both(x[i], x[j]) for i in range(3) for j in range(i)])

        legal = self.both(a[0], -pair(flank))
        for i in range(3):
            legal = self.both(legal, self.any([a[i+1], flank[i], other[i]]))
        good = self.any(a[1:] + [pair(other)])
        self.finish([legal, -good])


def readback(raw, cases):
    reader = decode(raw, cases)
    inspect_sums(reader, cases[:-1])
    read, neg, parts, full = reader
    left, right = parts(neg(cases[-1].goal))
    legal = fail = 0
    for k in range(1024):
        here, choices = k & 1, (k >> 1) & 7
        flank, other = (k >> 4) & 7, (k >> 7) & 7
        valid = here and flank.bit_count() <= 1 and (flank | other | choices) == 7
        missing = not choices and other.bit_count() < 2
        legal |= int(valid) << k
        fail |= int(missing) << k
    require(read(left) == legal and read(right) == fail, "pivot hypotheses and conclusion")
    require(read(cases[-1].goal) == full, "two distinct colours")


def main(um, bridge, dk, folder, growth, pivot, separate=False):
    blocks = groups(growth, pivot, separate)

    def laws(t):
        cases = [Account(t, key, values) for key, values in blocks.items()]
        for obj in cases:
            print(obj.n, len(obj.rows), "rows", len(obj.gates), "gates", flush=True)
        return cases + [Pivot(t)]

    prove_laws(um, bridge, dk, folder, 4, laws, readback, lambda c: c[0].strict)
    measure(um, folder)
    broken_join(um, folder)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    for argument in ("micromath", "curriculum", "dk", "output", "growth", "pivot"):
        parser.add_argument(argument, type=lambda s: Path(s).resolve())
    parser.add_argument("--pivot-only", action="store_true", help="omit the growth law")
    args = parser.parse_args()
    main(args.micromath, args.curriculum, args.dk, args.output, args.growth, args.pivot, args.pivot_only)
