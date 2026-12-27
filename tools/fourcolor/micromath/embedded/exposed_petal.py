"""A six-site boundary with four missing pentagons and one exposed neighbour."""

from argparse import ArgumentParser
from itertools import combinations, product
from pathlib import Path

from layer_laws import Law
from midpoint import prove_laws
from phase_splice_law import decode
from port_laws import measure
from readback import require


# Equality patterns, distance to a direct fill, requested difference.
# The request starts at edge 1 for difference 1 and at edge 0 otherwise.
ROWS = [
    ("010123", 1, 2), ("010201", 1, 3), ("012121", 1, 2), ("012303", 1, 2),
    ("012021", 2, 2), ("012132", 2, 2), ("012313", 2, 1),
    ("012012", 3, 3), ("012013", 3, 3), ("012032", 3, 1), ("012131", 3, 2),
    ("012031", 4, 2),
]


class Opening(Law):
    def __init__(self, terms, name):
        super().__init__(terms, name)
        # Name colours in order of first appearance. The third site
        # can only be 0 or 2. Three more pairs encode the rest.
        self.word = [(-1, -1), (1, -1), (-1, 2), (3, 4), (5, 6), (7, 8)]
        w = self.word
        self.row = [self.all([self.is_name(x, int(c)) for x, c in zip(w, key)])
                    for key, _, _ in ROWS]
        self.listed = self.any(self.row)
        self.evidence = {}

    def record(self, key, wire):
        self.evidence[key] = self.sym(wire)
        return wire

    def all(self, row):
        return -self.any([-i for i in row])

    def is_name(self, x, i):
        return self.all([t if i >> j & 1 else -t for j, t in enumerate(x)])

    def equal(self, a, b):
        return self.all([-self.xor(x, y) for x, y in zip(a, b)])

    def proper(self, w):
        return self.all([-self.equal(x, w[i-1]) for i, x in enumerate(w)])


class Cover(Opening):
    def __init__(self, terms):
        super().__init__(terms, "cover")
        w = self.word
        seen_two = -1
        ordered = []
        for x in w:
            ordered.append(self.any([seen_two, -self.is_name(x, 3)]))
            seen_two = self.any([seen_two, self.is_name(x, 2)])
        legal = self.record("legal", self.all([self.proper(w), *ordered]))
        # Retain the same hub all along the path. The path starts
        # and ends next to site zero, which is already coloured zero.
        hubs = []
        for c in (1, 2, 3):
            reach = [1, -1, -1, -1]
            for i in range(1, 5):
                reach = [-1 if a == c else self.all([
                    -self.is_name(w[i], a), -self.is_name(w[i+1], a),
                    self.any([r for b, r in enumerate(reach) if b != a])
                ]) for a in range(4)]
            hubs.append(self.any(reach[1:]))
        fill = self.record("fill", self.any(hubs))
        listed = self.record("listed", self.listed)
        self.finish([legal, -self.xor(listed, fill)])
        self.control = terms.neg(self.sym(self.both(legal, -fill)))


class Exchange(Opening):
    def __init__(self, terms):
        super().__init__(terms, "exchange")
        w = self.word
        d = tuple(self.record(("axis", k), self.any([
            r for r, (_, _, a) in zip(self.row, ROWS) if a >> k & 1
        ])) for k in (0, 1))
        start = self.is_name(d, 1)
        ends = [self.is_name((9, 10, 11), j) for j in range(6)]
        last = self.any([r for r, (_, n, _) in zip(self.row, ROWS) if n == 1])

        def cross(j):
            return -self.equal(d, tuple(self.xor(a, b) for a, b in zip(w[j], w[(j+1) % 6])))

        first = self.record("start", self.both(self.any(d),
                            self.any([self.both(-start, cross(0)), self.both(start, cross(1))])))
        good = self.record("exit", self.any([
            self.all([ends[j], cross(j), start if j == 0 else -start if j == 1 else 1])
            for j in range(6)]))
        out = []
        for k, x in enumerate(w):
            inside = self.xor(-start if k == 1 else (1 if k > 1 else -1), self.any(ends[:k]))
            pair = self.any([self.is_name(x, 0), self.equal(x, d)])
            swap = self.both(inside, self.any([-last, -self.xor(ends[5], pair)]))
            out.append(tuple(self.record((k, l), self.xor(b, self.both(swap, v)))
                             for l, (b, v) in enumerate(zip(x, d))))
        # The new names need not be canonical. Compare equality
        # partitions so a global permutation costs no extra choice.
        eq = {(i, j): self.equal(out[i], out[j]) for i, j in combinations(range(6), 2)}
        failures = []
        for key, n, _ in ROWS:
            hit = self.all([e if key[i] == key[j] else -e for (i, j), e in eq.items()])
            nondecrease = self.any([r for r, (_, m, _) in zip(self.row, ROWS) if m <= n])
            failures.append(self.both(nondecrease, hit))
        lower = self.record("lower", self.all([self.proper(out), -self.any(failures)]))
        valid = self.record("valid", self.both(first, self.any([-good, lower])))
        self.finish([self.listed, -valid])


def direct(word):
    choices = [set(range(4)) - set(word[i:i+2]) for i in range(1, 5)]
    for x in product(*choices):
        ring = (*x, word[0])
        if len(set(ring)) < 4 and all(v != ring[i-1] for i, v in enumerate(ring)):
            return True
    return False


def pattern(w):
    names = list(dict.fromkeys(w))
    return "".join(str(names.index(x)) for x in w)


def inspect(raw, cases):
    read, neg, parts, full = decode(raw, cases)
    cover, exchange = cases
    legal, clash = map(read, parts(neg(cover.goal)))
    listed, fail = map(read, parts(neg(exchange.goal)))
    require(legal == read(cover.evidence["legal"]), "domain")
    require(listed == read(cover.evidence["listed"]), "source")
    require(clash == (full ^ listed ^ read(cover.evidence["fill"])), "exclusive choice")
    require(fail == (full ^ read(exchange.evidence["valid"])), "rule")
    ranks = {w: n for w, n, _ in ROWS}
    require(len(ranks) == 12, "distinct words")
    proper_count, answers = 0, 0
    for bits in range(1024):
        def check(law, name, value):
            require((read(law.evidence[name]) >> bits) & 1 == value, str(name))

        w = (0, 1, 2*(bits & 1), *((bits >> k) & 3 for k in (1, 3, 5)))
        name = "".join(map(str, w))
        proper = all(x != w[i-1] for i, x in enumerate(w))
        normal = name == pattern(w)
        check(cover, "legal", proper and normal)
        check(cover, "listed", name in ranks)
        check(cover, "fill", direct(w))
        proper_count += int(bits < 128 and proper and normal)
        if name not in ranks:
            continue
        n, a = next((r, z) for s, r, z in ROWS if s == name)
        i, j = int(a == 1), bits >> 7
        check(exchange, ("axis", 0), a & 1)
        check(exchange, ("axis", 1), a >> 1)
        first = a != 0 and w[i] ^ w[i+1] != a
        good = i != j and j < 6 and w[j] ^ w[(j+1) % 6] != a
        check(exchange, "start", first)
        check(exchange, "exit", good)
        if not good:
            check(exchange, "valid", first)
            continue
        answers += 1
        out = []
        for k, x in enumerate(w):
            swap = min(i, j) < k <= max(i, j) and (n > 1 or ((x in (0, a)) == (j == 5)))
            y = x ^ a if swap else x
            out.append(y)
            check(exchange, (k, 0), y & 1)
            check(exchange, (k, 1), y >> 1)
        lower = all(x != out[k-1] for k, x in enumerate(out)) and ranks.get(pattern(out), 0) < n
        check(exchange, "lower", lower)
        check(exchange, "valid", first and lower)
    require((proper_count, answers) == (31, 44), "domain or exits")
    require(all(read(c.goal) == full for c in cases), "cover and escape")
    require(read(cover.control) != full, "direct extension alone")
    print("31 proper patterns, 19 direct, 12 requests, 44 exits")


def main(um, bridge, dk, folder):
    def cases(terms):
        return [Cover(terms), Exchange(terms)]

    prove_laws(um, bridge, dk, folder, 4, cases, inspect, lambda laws: laws[0].control)
    measure(um, folder)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    for name in ("micromath", "curriculum", "dk", "output"):
        parser.add_argument(name, type=lambda s: Path(s).resolve())
    args = parser.parse_args()
    main(args.micromath, args.curriculum, args.dk, args.output)
