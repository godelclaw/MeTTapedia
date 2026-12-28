"""Kempe closure and exact support at three pairwise adjacent pentagons."""

from argparse import ArgumentParser
from itertools import permutations, product
from pathlib import Path

from midpoint import prove_laws
from phase_splice_law import decode
from port_laws import measure
from readback import require
from rim_floor import Rim

RING = range(6)
COLOURS = range(4)


def relabel(w):
    # Relabel by first appearance reading 0,5,1,2,3,4.
    order = list(dict.fromkeys((w[0], w[-1], *w)))
    return tuple(order.index(c) for c in w)


def fills(w):
    return any(a not in w[:3] and b not in w[2:5] and c not in w[4:]+w[:1]
               for a, b, c in permutations(COLOURS, 3))


def language(w):
    corners, opposite = w[::2], w[3::2]+w[1:2]
    distinct = len(set(corners))
    if distinct == 3:
        return sum(a == b for a, b in zip(corners, opposite)) >= 2
    if len(set(opposite)) == 1:
        return True
    return any(corners.count(a) == 1 and a == b for a, b in zip(corners, opposite))


def candidates():
    for path in product(COLOURS, repeat=4):
        w = (0, *path, 1)
        if all(w[i] != w[i-1] for i in RING) and w == relabel(w) and not fills(w):
            yield w


def replies(w, shift):
    # A cut from i must reach some other turn j. On its interval
    # either colour pair or both pairs can be switched.
    turns = [i for i in RING if w[i] ^ w[(i+1) % 6] != shift]
    for i in turns:
        row = []
        for j in turns:
            if j == i:
                continue
            inside = range(min(i, j)+1, max(i, j)+1)
            replies_at_j = set()
            for group in (0, 1, 2):
                new = tuple(c ^ shift if k in inside and
                            (group == 2 or (c not in (0, shift)) == group) else c
                            for k, c in enumerate(w))
                replies_at_j.add(relabel(new))
            row.append(replies_at_j)
        yield row


class Support(Rim):
    """One free bit per nonfilling pattern, modulo the palette."""

    def __init__(self, terms, missing):
        super().__init__(terms, "all" if missing else "only")
        bit = {w: i for i, w in enumerate(candidates(), start=2)}
        laws = [self.any(bit.values())]
        for w, flag in bit.items():
            for a in range(1, 4):
                for row in replies(w, a):
                    legal = self.any([self.all_of([bit.get(t, -1) for t in sorted(block)])
                                      for block in row])
                    laws.append(self.any([-flag, legal]))
        fail = self.any([-i if missing else i for w, i in bit.items()
                         if language(w) == missing])
        self.clauses = [self.sym(i) for i in laws]
        self.finish([self.all_of(laws), fail])
        self.control = terms.neg(self.sym(self.both(laws[0], fail)))


def canonical(w):
    return min(tuple(perm[c] for c in w) for perm in permutations(COLOURS)
               if perm[w[0]] == 0 and perm[w[5]] == 1)


def failed_words():
    # Independently try the three lists left by each cyclic spelling.
    rows = set()
    for w in product(COLOURS, repeat=6):
        if any(w[i] == w[i-1] for i in RING):
            continue
        options = [set(COLOURS)-{w[i], w[i+1], w[(i+2) % 6]} for i in (0, 2, 4)]
        if not any(len(set(t)) == 3 for t in product(*options)):
            rows.add(canonical(w))
    return sorted(rows)


def review_rows(w, bit, full):
    # Work with actual transpositions and walk clockwise from the turn.
    for a in range(1, 4):
        left = {0, a}
        right = set(COLOURS)-left
        x, y = sorted(right)
        turns = [i for i in RING if (w[i] in left) != (w[(i+1) % 6] in left)]
        for i in turns:
            good = 0
            for j in turns:
                if i == j:
                    continue
                reply = full
                for pairs in (((0, a),), ((x, y),), ((0, a), (x, y))):
                    v = list(w)
                    k = i
                    while k != j:
                        k = (k+1) % 6
                        for c, d in pairs:
                            if w[k] in (c, d):
                                v[k] = d if w[k] == c else c
                    reply &= bit.get(canonical(v), 0)
                good |= reply
            yield (full ^ bit[w]) | good


def inspect(raw, cases):
    read, neg, parts, full = decode(raw, cases, width=20)
    rows = failed_words()
    require(len(rows) == 17 and rows == list(candidates()), "boundary indexing")
    bit = {w: full // ((1 << (1 << i))+1) << (1 << i) for i, w in enumerate(rows)}
    # The unlabelled patterns are one alternating word, nine two-corner
    # patterns and four with three distinct corners.
    active = 0
    missing, extra = 0, 0
    for i, w in enumerate(rows):
        a, b, c, d, e, f = w
        if a == c == e:
            keep = b == d == f
        elif a == c or c == e or e == a:
            keep = (b == d == f or (a == c and e == b) or
                    (c == e and a == d) or (e == a and c == f))
        else:
            keep = (a == d)+(c == f)+(e == b) >= 2
        if keep:
            active |= 1 << i
            missing |= full ^ bit[w]
        else:
            extra |= bit[w]
    require(active.bit_count() == 14, "class size")
    # Recover and compare every individual implication, not only the conclusion.
    clauses = [full ^ sum(1 << (j << 17) for j in range(8))]
    for w in rows:
        clauses.extend(review_rows(w, bit, full))
    stable = full
    for clause in clauses:
        stable &= clause
    require(stable == sum(1 << (active+(j << 17)) for j in range(8)), "unique support")
    for case, bad in zip(cases, (missing, extra), strict=True):
        x, y = parts(neg(case.goal))
        require(read(x) == stable and read(y) == bad, case.n + " support statement")
        require([read(t) for t in case.clauses] == clauses, "all requests and answers")
        require(read(case.goal) == full, "support implication")
        require(read(case.control) != full, "closure is needed")


def main(um, bridge, dk, folder):
    def cases(terms):
        return [Support(terms, True), Support(terms, False)]

    prove_laws(um, bridge, dk, folder, 5, cases, inspect, lambda laws: laws[0].control)
    measure(um, folder)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    for name in ("micromath", "curriculum", "dk", "output"):
        parser.add_argument(name, type=lambda s: Path(s).resolve())
    args = parser.parse_args()
    main(args.micromath, args.curriculum, args.dk, args.output)
