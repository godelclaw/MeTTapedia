"""The six-switch circuit at a triangle of pentagons, in both directions."""

from argparse import ArgumentParser
from pathlib import Path

from midpoint import prove_laws
from phase_splice_law import decode
from port_laws import measure
from readback import require
from rim_floor import Rim
from three_fives import language


# Each move specifies a difference and two pairs of separated rim runs.
# The first member of each pair represents its run.
WORDS = [tuple(map(int, w)) for w in
         ("012012", "312012", "212013", "012013", "021013", "021012")]
STEPS = [(3, 0, 3, 1, 4), (1, 0, 2, 1, 3), (2, 0, 2, 1, 4),
         (3, 1, 4, 0, 3), (1, 5, 1, 0, 2), (3, 1, 4, 0, 3)]


def row(t):
    step = t % 6
    v = (step + 1) % 6
    if t >= 6:
        step, v = v, step
    return WORDS[step], WORDS[v], *STEPS[t % 6]


class Blocks(Rim):
    def __init__(self, terms, force):
        super().__init__(terms, "anchor" if force else "return")
        m = range(2, 8)
        premise, failures, control = [], [], []
        for t in range(12):
            w, target, d, i, k, j, l = row(t)
            if force and w == WORDS[0]:
                continue
            r = j if force else i
            guards = [m[r]]
            for a in range(6):
                if w[a] ^ w[r] not in (0, d):
                    guards.append(-m[a])
                if w[a] ^ w[a-1] == d:
                    guards.append(-self.xor(m[a], m[a-1]))
            address = self.all_of(b+8 if t >> b & 1 else -(b+8) for b in range(4))
            weak = self.all_of([address, *guards])
            if force:
                def equal(a, b):
                    c = w[a] ^ w[b]
                    if c not in (0, d):
                        return -1
                    return self.xor(m[a], m[b]) * (1 if c else -1)

                ab, bc, ca = equal(0, 2), equal(2, 4), equal(4, 0)
                all_mids = self.both(equal(1, 3), equal(3, 5))
                across = [equal(0, 3), equal(2, 5), equal(4, 1)]
                all_corners = self.both(ab, bc)
                some_pair = self.any([ab, bc, ca])
                lone = self.any([self.both(pair, bit)
                                 for pair, bit in zip([bc, ca, ab], across, strict=True)])
                accepted = self.any([self.both(some_pair, all_mids),
                                     self.all_of([some_pair, -all_corners, lone]),
                                     self.both(-some_pair, self.at_least(across, 2))])
                legal, bad = self.both(weak, accepted), -m[l]
            else:
                legal = self.both(weak, -m[k])
                wrong = []
                for a in range(6):
                    assert w[a] ^ target[a] in (0, d)
                    wrong.append(m[a] if w[a] == target[a] else -m[a])
                bad = self.any(wrong)
            premise.append(legal)
            control.append(weak)
            failures.append(self.both(address, bad))
        reject = self.any(failures)
        self.control = terms.neg(self.sym(self.both(self.any(control), reject)))
        self.finish([self.any(premise), reject])


def obligations(code):
    t = code >> 6
    m = {a for a in range(6) if code >> a & 1}
    for force in (True, False):
        if t >= 12 or (force and t in (0, 11)):
            yield False, False
            continue
        w, goal, d, i, k, j, l = row(t)
        start = j if force else i
        new = tuple(c ^ d if a in m else c for a, c in enumerate(w))
        right_pair = {w[a] for a in m} <= {w[start], w[start] ^ d}
        proper = all(c != new[a-1] for a, c in enumerate(new))
        ok = start in m and right_pair and proper
        if force:
            yield ok and language(new), l not in m
        else:
            yield ok and k not in m, new != goal


def inspect(raw, cases):
    read, neg, parts, full = decode(raw, cases)
    expected = [[0, 0] for _ in cases]
    for code in range(1 << 10):
        for row, pair in zip(expected, obligations(code), strict=True):
            for i, value in enumerate(pair):
                row[i] |= value << code
    for case, (legal, bad) in zip(cases, expected, strict=True):
        x, y = parts(neg(case.goal))
        require(read(x) == legal and read(y) == bad, case.n + " statement")
        require(read(case.goal) == full, case.n + " implication")
        require(read(case.control) != full, case.n + " omitted condition")


def main(um, bridge, dk, folder):
    def cases(terms):
        return [Blocks(terms, True), Blocks(terms, False)]

    prove_laws(um, bridge, dk, folder, 4, cases, inspect, lambda laws: laws[1].control)
    measure(um, folder)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    for name in ("micromath", "curriculum", "dk", "output"):
        parser.add_argument(name, type=lambda s: Path(s).resolve())
    args = parser.parse_args()
    main(args.micromath, args.curriculum, args.dk, args.output)
