"""Re-pair a row of petals at the first change of post colour.

Six copies of one implication use the actual previous petal, both
posts and two colours common to the entire path. The current petal
itself records whether the change has occurred.
"""
from argparse import ArgumentParser
from pathlib import Path

from core_insert import Insert
from layer_laws import Law
from paired_path import prove_chain
from phase_splice_law import decode
from phase_width import columns
from readback import require


class Pivot(Insert):
    def __init__(self, terms, k):
        Law.__init__(self, terms, f"pair{k}")
        end, side, prior, *posts = [(i, i+1) for i in range(2, 22, 2)]

        def ne(r, s):
            return self.any(self.xor(i, j) for i, j in zip(r, s, strict=True))

        def mux(c, yes, no):
            return tuple(self.both(-self.both(c, -i), -self.both(-c, -j))
                         for i, j in zip(yes, no, strict=True))

        for i in range(k+1):
            a, b = posts[i:i+2]
            passed = ne(prior, end)
            turn = ne(a, b)
            left = mux(passed, end, mux(turn, b, self.spare(end, side, a)))
            right = mux(passed, self.spare(end, side, b), mux(turn, a, end))
            if i < k:
                prior = right

        def apart(*pairs):
            return -self.any(-ne(x, y) for x, y in pairs)

        guard = apart((end, side), (a, end), (a, side), (b, end), (b, side))
        legal = apart((left, prior), (left, right), (left, side), (right, side),
                      (left, a), (right, b))
        state = -self.xor(ne(right, end), self.any([passed, turn]))
        self.args = [self.sym(i) for t in (end, side, prior, a, b) for i in t]
        self.witness = [self.sym(i) for t in (left, right) for i in t]
        self.tests = list(map(self.sym, (guard, legal, state)))
        self.finish([guard, self.any([-legal, -state])])
        self.broken = terms.neg(self.goal)


def inspect(raw, cases):
    require(len(cases) == 6, "six columns")
    read, neg, parts, full = decode(raw, cases, width=20)
    signals = list(columns(20))
    end, side, prior, *posts = [signals[i:i+2] for i in range(0, 20, 2)]

    def ne(x, y):
        return (x[0] ^ y[0]) | (x[1] ^ y[1])

    def spare(x, y, z):
        rest = full
        result = [0, 0]
        for c in range(4):
            candidate = [full if c & mask else 0 for mask in (1, 2)]
            take = rest & ne(candidate, x) & ne(candidate, y) & ne(candidate, z)
            rest ^= take
            for i, bit in enumerate(candidate):
                result[i] |= take & bit
        require(not rest, "four colours")
        return result

    # Read the full stream without using the generator's selector logic.
    initial = prior
    valid = ne(end, side)
    changed = ne(prior, end)
    for k, case in enumerate(cases):
        a, b = posts[k:k+2]
        guard = ne(end, side) & ne(a, end) & ne(a, side) & ne(b, end) & ne(b, side)
        valid &= guard
        require(list(map(read, case.args)) == end+side+prior+a+b, "boundary data")
        if k:
            require(case.args[4:6] == cases[k-1].witness[2:], "same petal wire")
            require(case.args[6:8] == cases[k-1].args[8:], "same post wire")
        u, v, w, z = map(read, case.witness)
        left, right = [u, v], [w, z]
        before = full ^ ne(prior, end)
        pivot = before & ne(a, b)
        first = before ^ pivot
        last = full ^ before
        for mask, x, y in ((first, spare(end, side, a), end), (pivot, b, a),
                           (last, end, spare(end, side, b))):
            require(not (mask & (ne(x, left) | ne(y, right))), "actual chosen pair")
        legal = (ne(left, prior) & ne(left, right) & ne(left, side) &
                 ne(right, side) & ne(left, a) & ne(right, b))
        same = full ^ (ne(right, end) ^ (ne(prior, end) | ne(a, b)))
        condition, error = parts(neg(case.goal))
        require([condition, *parts(neg(error))] == case.tests, "implication")
        require(list(map(read, case.tests)) == [guard, legal, same], "state and edges")
        require(not (guard & ~(legal & same)), "transfer")
        changed |= ne(a, b)
        require(not (valid & (ne(right, end) ^ changed)), "full path")
        require(read(case.goal) == full and read(case.broken) == 0, "assertion")
        prior = right
    starts = valid & ~ne(initial, end)
    print(len(cases), "pairs,", full.bit_length(), "assignments,",
          starts.bit_count(), "admitted starts,", (starts & changed).bit_count(), "turns")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    for name in ("micromath", "curriculum", "dk", "output"):
        parser.add_argument(name, type=lambda s: Path(s).resolve())
    args = parser.parse_args()
    prove_chain(args.micromath, args.curriculum, args.dk, args.output, Pivot, 6, 10, inspect)
