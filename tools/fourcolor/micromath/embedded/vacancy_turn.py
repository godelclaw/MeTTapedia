"""Move a vacancy to any one of the five neighbours of a pentagon.

For four distinct colours on the other neighbours, one bit for each
opposite pair says whether it is linked in the corresponding two-colour
subgraph. The hypothesis excludes simultaneous links in this case.
The witness selects a legal exchange or none and an actual free colour.
"""
from argparse import ArgumentParser
from itertools import combinations
from pathlib import Path

from core_insert import Insert
from layer_laws import Law
from paired_path import prove_chain
from phase_splice_law import decode
from phase_width import columns
from readback import require


class Turn(Insert):
    def __init__(self, terms, k):
        Law.__init__(self, terms, f"turn{k}")
        abcd = [(i, i+1) for i in range(2, 10, 2)]
        ring = abcd + [(12, 13)]
        links = [(10, 11)] + [(i, i+1) for i in range(14, 22, 2)]
        a, b, c, d = (ring*2)[k:k+4]
        ac, bd = links[k]

        def ne(r, s):
            return self.any(self.xor(i, j) for i, j in zip(r, s, strict=True))

        def change(f, src, dest):
            return tuple(self.both(-self.both(f, -j), -self.both(-f, -i))
                         for i, j in zip(src, dest, strict=True))

        distinct = -self.any(-ne(x, y) for x, y in combinations((a, b, c, d), 2))
        guard = -self.both(distinct, self.both(ac, bd))
        first = self.both(distinct, -ac)
        second = self.both(distinct, ac)
        safe = -self.any([self.both(first, ac), self.both(second, bd)])
        fixed = [change(first, a, c), change(second, b, d), c, d]

        def present(v):
            return self.any(self.both(x if v & 1 else -x, y if v & 2 else -y)
                            for x, y in fixed)

        zero, one, two = map(present, range(3))
        spare = (self.both(zero, self.any([-one, two])), self.both(zero, one))
        free = -self.any(-ne(spare, y) for y in fixed)
        self.args = [self.sym(i) for t in (a, b, c, d, (ac, bd)) for i in t]
        self.witness = list(map(self.sym, (first, second, *spare)))
        self.tests = list(map(self.sym, (guard, safe, free)))
        self.finish([guard, self.any([-safe, -free])])
        self.broken = terms.neg(self.goal)


def inspect(raw, cases):
    require(len(cases) == 5, "five neighbours")
    read, neg, parts, full = decode(raw, cases, width=20)
    signals = list(columns(20))
    colours = [signals[i:i+2] for i in (0, 2, 4, 6, 10)]

    def ne(x, y):
        return (x[0] ^ y[0]) | (x[1] ^ y[1])

    def switched(s, x, y):
        return [(a & ~s) | (b & s) for a, b in zip(x, y, strict=True)]

    for k, case in enumerate(cases):
        cycle = [colours[(k+i) % 5] for i in range(4)]
        a, b, c, d = cycle
        j = 8 if k == 0 else 10+2*k
        ac, bd = signals[j:j+2]
        require(list(map(read, case.args)) == a+b+c+d+[ac, bd], "opening")
        colours_needed = full
        for v in range(4):
            candidate = [full if v & mask else 0 for mask in (1, 2)]
            colours_needed &= ~(ne(candidate, a) & ne(candidate, b) &
                                ne(candidate, c) & ne(candidate, d))
        guard = full ^ (colours_needed & ac & bd)
        first, second, low, high = map(read, case.witness)
        require(not (first & second) and first | second == colours_needed, "one turn")
        require(not (first & ac) and not (second & ~ac), "priority")
        safe = full ^ ((first & ac) | (second & bd))
        x, y = switched(first, a, c), switched(second, b, d)
        spare = [low, high]
        free = ne(spare, x) & ne(spare, y) & ne(spare, c) & ne(spare, d)
        rest = full
        for v in range(4):
            candidate = [full if v & mask else 0 for mask in (1, 2)]
            take = rest & ne(candidate, x) & ne(candidate, y) & ne(candidate, c) & ne(candidate, d)
            require(not (take & ne(candidate, spare)), "first free colour")
            rest ^= take
        require(not rest, "spare after turn")
        condition, error = parts(neg(case.goal))
        require([condition, *parts(neg(error))] == case.tests, "implication")
        require(list(map(read, case.tests)) == [guard, safe, free], "turn and insertion")
        require(safe & free == guard and guard != full, "both links obstruct a turn")
        require(read(case.goal) == full and read(case.broken) == 0, "assertion")
    print(len(cases), "openings,", full.bit_length(), "assignments,",
          guard.bit_count(), "admitted and", (full ^ guard).bit_count(), "blocked per opening")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    for name in ("micromath", "curriculum", "dk", "output"):
        parser.add_argument(name, type=lambda s: Path(s).resolve())
    args = parser.parse_args()
    prove_chain(args.micromath, args.curriculum, args.dk, args.output, Turn, 5, 10, inspect)
