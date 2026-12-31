"""Two-colour locks and three rounds on a diamond with two folded caps.

The numbered sites are those of LocalDoorScripts.lean. A row is a
permutation followed by the entire field after the simultaneous change.
Equal-rail caps also cover the single-pole case. Unused rounds are identities.
"""

from argparse import ArgumentParser
from itertools import combinations
from pathlib import Path

from layer_laws import Law
from midpoint import prove_laws
from phase_splice_law import decode
from port_laws import measure
from readback import require
from strand_laws import broken_join


# Indexed by 2*north + south, with 1 for unequal rails.
PLANS = (
    (("0123", "0012121203333021333012"),
     ("0132", "0013121302333021222013"),
     ("1203", "0123102310333102222013"),
     ("0123", "0123102310333102222013")),
    (("0123", "0012121203333021021303"),
     ("0132", "0013121302333021031202"),
     ("1302", "0132103210222103033012"),
     ("0123", "0132103210222103033012")),
    (("0123", "0012121203021303333012"),
     ("0132", "0013121302021303222013"),
     ("2130", "2213131002031020333210"),
     ("0231", "3221231003011020111320")),
    (("0123", "0012121203021303021303"),
     ("1230", "0012131203022013021303"),
     ("1203", "0112132003022013022303"),
     ("0123", "0112132003022013022303")),
)


def contacts():
    """Each triple gives an edge and the cap whose split disables it."""
    for chain in ((0, 2, 3, 4, 0, 3), (1, 5, 6, 7, 1, 6), (2, 5), (4, 7), (8, 9)):
        for i, j in zip(chain, chain[1:]):
            yield i, j, None
    for i, rim in ((8, (2, 3, 5, 6)), (9, (3, 4, 6, 7))):
        for j in rim:
            yield i, j, None
    for k, (a, b) in enumerate(((2, 5), (4, 7))):
        h, u, v, s, m, t = range(10+6*k, 16+6*k)
        for i in (0, 1, a, b):
            yield h, i, k
        yield s, t, k
        for rail, end, side in ((u, 0, a), (v, 1, b)):
            for j in (end, side, s, m, t):
                yield rail, j, None
        for i, j in ((s, a), (s, b), (t, 0), (t, 1), (s, m), (t, m)):
            yield i, j, None


def digits(w):
    return [(w >> (2*i)) & 3 for i in range(5)]


class Door(Law):
    def equal(self, a, b):
        return -self.any(self.xor(x, y) for x, y in zip(a, b, strict=True))

    def clash(self, row):
        return self.any(self.equal(a, b) for a, b in combinations(row, 2))

    def __init__(self, terms, name, direct_comparisons):
        super().__init__(terms, name)
        x, y, a, b, c = ins = [(k, k+1) for k in range(2, 12, 2)]
        if name == "parity":
            self.wires = []
            self.finish([-self.equal(x, y), -self.equal(a, b), -self.equal(b, c),
                         -self.equal(a, c), *(-self.equal(i, j) for i in (x, y) for j in (a, b, c))])
        elif name == "hold":
            self.wires = []
            # A walk of four edges entirely in a two-colour pair.
            path = (x, a, b, c, y)
            self.finish([-i[1] for i in path] +
                        [-self.equal(i, j) for i, j in zip(path, path[1:])] + [-self.equal(x, y)])
        elif name == "fold":
            # Rails x,y and row sites a,b,c (near, far and arbitrary).
            def isval(u, k):
                return self.equal(u, tuple(1 if (k >> t) & 1 else -1 for t in (0, 1)))

            distinct = self.both(isval(x, 2), isval(y, 1))
            split = self.both(distinct, self.both(isval(a, 3), isval(b, 3)))
            split = self.both(split, self.any([isval(c, 0), isval(c, 3)]))
            joined = self.both(isval(x, 3), isval(y, 3))
            joined = self.both(joined, self.both(isval(a, 0), -isval(c, 3)))
            joined = self.both(joined, self.any([isval(b, 1), isval(b, 2)]))
            self.wires = [split, joined]
            self.finish([-isval(x, 0), -isval(x, 1), -isval(y, 0), -isval(y, 2),
                         -isval(a, 1), -isval(a, 2), -isval(b, 0),
                         *(-self.equal(i, j) for i in (x, y) for j in (a, b, c)),
                         self.any([self.equal(x, y), self.equal(a, b)]), -split, -joined])
        elif name == "escape":
            frame, flags = ins[:4], c
            selectors = [self.both(c[0] if k & 2 else -c[0], c[1] if k & 1 else -c[1])
                         for k in range(4)]

            def choose(column):
                return tuple(self.any(self.both(flag, frame[int(d)][bit])
                                      for flag, d in zip(selectors, column, strict=True))
                             for bit in (0, 1))

            if direct_comparisons:
                rows, errors, wires = [], [], []
                for t in range(4):
                    images, word = [[choose(col) for col in zip(*(s[t][j] for s in PLANS),
                                                               strict=True)] for j in (0, 1)]
                    errors.append(self.clash(images))
                    for i, j, k in contacts():
                        errors.append(self.both(self.equal(word[i], word[j]), 1 if k is None else -flags[k]))
                    if t:
                        for old, new in zip(rows[-1], word, strict=True):
                            changed = -self.equal(old, new)
                            correct = self.any(self.both(self.equal(old, f), self.equal(new, g))
                                               for f, g in zip(frame, images, strict=True))
                            errors.append(self.both(changed, -correct))
                    rows.append(word)
                    wires.extend(bit for value in images + word for bit in value)
                errors += [-self.equal(rows[0][0], rows[0][1]), self.equal(rows[-1][0], rows[-1][1])]
                distinct = -self.clash(frame)
                self.wires = wires
                self.finish([distinct, self.any(errors)])
                self.broken = terms.neg(terms.conjoin([self.sym(distinct), self.sym(-errors[-1])]))
                return

            # Distribute the conjunction over the two independent cap choices.
            # The frame and the entire row are shared by all edge tests.
            wires = []
            for t in range(4):
                parts = (zip(*(s[t][j] for s in PLANS), strict=True) for j in (0, 1))
                wires.extend(bit for part in parts for col in part for bit in choose(col))

            def branch(which):
                bad, rows = [], []
                for move, word in PLANS[which]:
                    images, paint = [[frame[int(i)] for i in col] for col in (move, word)]
                    bad.append(self.clash(images))
                    for i, j, k in contacts():
                        if k is None or not (which & (2 >> k)):
                            bad.append(self.equal(paint[i], paint[j]))
                    if rows:
                        for i, new in zip(rows[-1], paint, strict=True):
                            old, moved = frame[int(i)], images[int(i)]
                            bad.append(self.both(-self.equal(old, new), -self.equal(moved, new)))
                    else:
                        bad.append(-self.equal(paint[0], paint[1]))
                    rows.append(word)
                bad.append(self.equal(paint[0], paint[1]))
                return self.any(bad), bad[-1]

            errors, ends = zip(*(branch(k) for k in range(4)), strict=True)

            def project(bits):
                return self.any(self.both(x, y) for x, y in zip(selectors, bits, strict=True))

            distinct = -self.clash(frame)
            self.wires = wires
            self.finish([distinct, project(errors)])
            self.broken = terms.neg(terms.conjoin([self.sym(distinct), self.sym(-project(ends))]))
        else:
            raise ValueError(name)


def direct(w, n):
    x, y, a, b, c = digits(w)
    if n == 0:
        return [x != y, a != b, b != c, a != c,
                *(i != j for i in (x, y) for j in (a, b, c))], []
    if n == 1:
        path = (x, a, b, c, y)
        return [*(i < 2 for i in path), *(i != j for i, j in zip(path, path[1:])), x != y], []
    if n == 2:
        split = (x, y, a, b) == (2, 1, 3, 3) and c in (0, 3)
        joined = x == y == 3 and a == 0 and b in (1, 2) and c != 3
        return [x != 0, x != 1, y != 0, y != 2, a != 1, a != 2, b != 0,
                *(i != j for i in (x, y) for j in (a, b, c)), x == y or a == b,
                not split, not joined], [split, joined]
    frame, north, south = (x, y, a, b), c & 1, c >> 1
    wires, wrong = [], False
    plan = PLANS[2*north+south]
    for k, (permutation, word) in enumerate(plan):
        images, paint = [[frame[int(z)] for z in col] for col in (permutation, word)]
        wires.extend((v >> d) & 1 for v in images + paint for d in (0, 1))
        wrong |= len(set(images)) < 4
        wrong |= any(paint[i] == paint[j] for i, j, g in contacts()
                     if g is None or not (north, south)[g])
        if k:
            relation = set(zip(frame, images, strict=True))
            wrong |= any(i != j and (i, j) not in relation for i, j in zip(old, paint, strict=True))
        wrong |= (k == 0 and paint[0] != paint[1]) or (k == 3 and paint[0] == paint[1])
        old = paint
    return [len(set(frame)) == 4, wrong], wires


def readback(raw, cases):
    read, neg, parts, full = decode(raw, cases)
    require(len(cases) == 4, "number of assertions")

    def gates(t, row):
        if len(row) == 1:
            require(t == row[0], "guard")
        else:
            a, b = parts(t)
            m = (len(row)+1)//2
            gates(a, row[:m])
            gates(b, row[m:])

    for n, case in enumerate(cases):
        expected = [direct(w, n) for w in range(1024)]
        for k, row in enumerate([case.constraints, case.wires]):
            targets = zip(*(e[k] for e in expected), strict=True)
            for x, column in zip(row, targets, strict=True):
                value = read(case.symbols[abs(x)]) ^ (full if x < 0 else 0)
                require(value == sum(int(b) << t for t, b in enumerate(column)), "wire")
        gates(neg(case.goal), list(map(case.sym, case.constraints)))
        require(read(case.goal) == full, "law")
    expect = sum(1 << w for w in range(1024) if len(set(digits(w)[:4])) < 4)
    require(read(cases[3].broken) == expect != full, "final equality is false")


def main(um, bridge, dk, folder, direct_comparisons):
    def laws(t):
        return [Door(t, label, direct_comparisons) for label in ("parity", "hold", "fold", "escape")]

    prove_laws(um, bridge, dk, folder, 4, laws, readback, lambda c: c[3].broken)
    measure(um, folder)
    broken_join(um, folder)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    for argument in ("micromath", "curriculum", "dk", "output"):
        parser.add_argument(argument, type=lambda s: Path(s).resolve())
    parser.add_argument("--direct", action="store_true", help="compare after expanding the frame")
    args = parser.parse_args()
    main(args.micromath, args.curriculum, args.dk, args.output, args.direct)
