"""One layer of edge payments and the surviving large-vertex allowance."""

from argparse import ArgumentParser
from itertools import product
from pathlib import Path

from cyclic_fee import Budget, CASES
from midpoint import prove_laws
from phase_splice_law import decode
from port_laws import measure
from readback import require
from replay import rejected
from rim_floor import Rim


class Capacity(Rim):
    """Five flags come first. A large flag is used only at a non-five."""

    def __init__(self, terms, n, exposed, direct, joint=False):
        super().__init__(terms, ("open" if exposed else "closed") + str(n))
        self.size = n
        self.unit, self.max_fee, extra = (57, 29, 12) if joint else (36, 18, 8)
        self.joint = joint
        maximum = self.max_fee
        count = n - int(exposed)
        p = list(range(2, 2+count))
        big = [self.both(-p[i], 8+i) if n <= 7 else -1 for i in range(count)]
        six = [self.both(-p[i], -big[i]) for i in range(count)]
        if exposed:
            p.append(-1)
            big.append(1)
            six.append(-1)
        flags = {"5": p, "6": six, "7": big}

        def match(word, start=0):
            return self.all_of(flags[c][(start+i) % n] for i, c in enumerate(word) if c != ".")

        def contains(*words):
            return self.any(match(w, i) for w in words for i in range(n))

        many = self.at_least(big, 2)
        some = self.any(big)
        alone = self.both(some, -many)
        rows = []
        for i in range(n):
            j = (i+1) % n
            far = self.any([p[i-2], p[(j+1) % n]])
            group = {}

            def put(k, *tests):
                if k:
                    bit = self.all_of(tests)
                    if bit != -1:
                        group.setdefault(k, []).append(bit)

            for l, r in product(flags, repeat=2):
                m, x = (l+r).count("7"), (l+r).count("6")
                gate = self.both(flags[l][i-1], flags[r][j])
                # All four fees use just the two faces flanking an edge.
                if joint:
                    unshared = 29
                    shared = ((29, 21, 6), (22, 21), (13,))[m][x]
                    from_six = ((29, 21, 14), (9, 12), (24,))[m][x]
                    to_six = ((0, 7, 0), (14, 21), (16,))[m][x]
                else:
                    unshared = 17 if m == 0 and x == 1 else 18
                    shared = ((18, 15, 4), (15, 12), (8,))[m][x]
                    from_six = 14 if m == 2 else 7 if m else 18-4*x
                    to_six = 8 if m == 2 else 9+5*x if m else 5*int(x == 1)
                if n == 5:
                    put(unshared, gate, big[i], alone)
                    put(shared, gate, big[i], many)
                    put(to_six, gate, six[i])
                elif n == 6:
                    put(maximum-from_six, gate, big[i])
                    if direct:
                        put(maximum, gate, six[i])
                        put(maximum+to_six, gate, p[i])
                        continue
                    put(to_six, gate, p[i])
                    if x == 2:
                        put(extra, gate, p[i], -far)
                else:
                    must_share = 1 if m or not x else far if n == 7 else -1
                    if direct:
                        put(shared, gate, p[i], must_share)
                        put(unshared, gate, p[i], -must_share)
                        put(from_six, gate, six[i])
                        continue
                    put(maximum-shared, gate, p[i], must_share)
                    put(maximum-unshared, gate, p[i], -must_share)
                    put(maximum-from_six, gate, six[i])
            if group:
                rows.append(group)
            if n == 6 and direct:
                rows.append({extra: [self.all_of([six[i-1], p[i], six[j], -far])]})
        if n == 6 and not direct:
            # One offset per large neighbour, combined into a single row.
            h = [self.at_least(big, k) for k in range(1, 7)]
            rows.insert(0, {maximum*(6-i): [self.both(-h[i], h[i-1] if i else 1)]
                            for i in range(6)})

        if n == 5:
            rows.append({5*extra: [-some]})
        if n == 7:
            limit = (62, 62, 60, 40, 16, 0, 0, 0) if joint else (43, 43, 42, 26, 12, 0, 0, 0)
        if direct and n == 7:
            # Add the discount to the bill so the limit is independent of the word.
            h = [self.at_least(big, k) for k in range(2, 6)]
            steps = [limit[i-1]-limit[i] for i in range(2, 6)]
            rows.extend({k: [bit]} for k, bit in zip(steps, h, strict=True))
        elif n == 7:
            # One missing maximum fee per large neighbour, less the allowance discount.
            h = [self.at_least(big, k) for k in range(1, 8)] + [-1]
            loss = [maximum*i-limit[0]+limit[i] for i in range(1, 8)]
            rows.insert(0, {k: [self.both(h[i], -h[i+1])]
                            for i, k in enumerate(loss)})
        elif exposed and not direct:
            rows.append({maximum: [1]})
        packed = [[(k, self.any(bits)) for k, bits in group.items()] for group in rows]
        self.savings = n >= 7 and not direct
        self.sums = [[(k, self.sym(bit)) for k, bit in group] for group in packed]

        def above(limit):
            if direct:
                return Budget.above(self, rows, limit)
            return self.over(packed, limit)

        if n <= 6:
            common = [self.any([-self.any(p), some]), self.any([-contains("575"), many]),
                      -contains("555")]
            if n == 5:
                normal = self.all_of(common + [-contains("565")])
                self.finish([normal, -above(self.unit-1)])
                broken = -above(self.unit)
            else:
                normal = self.all_of(common + [-contains("5565", "5655", "5665")])
                self.finish([normal, above(6*maximum)])
                broken = above(6*maximum-1)
            self.control = terms.neg(self.sym(self.both(normal, broken)))
            return

        def exceeds(k):
            return above(k) if direct else -above(maximum*n-1-k)

        cap = self.unit*(n-6) + (62 if joint else 43)
        breach = exceeds(cap)
        if n == 7:
            seen = self.any([contains("5555", "5565", "5655"), self.any(
                match(w) for w in ("655655", "556556", "556655", "556555", "555655",
                                   "556656", "656655", "566556", "655665"))])
            new = self.any(match(w) for w in ("555665", "566555", "556665", "566655"))
        elif exposed:
            seen = self.any([contains(".555.555"), match("5555655"),
                             match("5565555"), match("5565655")])
            new = self.any(match(w) for w in ("5555565", "5655555", "5556565", "5656555"))
        elif n == 8:
            seen = contains("55...5", "55..5", "5.5.5.5", "55.5..5", "5.5.5", "5.5..5")
            new = contains("55.5", "5.55")
        else:
            seen = contains("55..55", "55.55.55")
            new = contains("5.5.5.5")
        if joint and n == 7:
            # At either middle five of 665566, charging the shared fee
            # replaces 29 by 21 (flanks 56). At the single middle five
            # of either other row it replaces 29 by 6 (flanks 66).
            seen = self.any([seen, new])
            adjacent = self.both(match("665566"), -exceeds(cap+8))
            apart = self.both(self.any([match("566566"), match("665665")]), -exceeds(cap+23))
            new = self.any([adjacent, apart])
        elif joint and exposed:
            seen = self.any([seen, new])
            new = self.any(match(w) for w in ("5565565", "5655565", "5655655", "5656565"))
        elif joint and n == 9:
            seen = self.any([seen, new])
            new = contains("55.55.5", "5.55.55")
        self.finish([breach, -self.any([seen, new])])
        self.control = terms.neg(self.sym(self.both(breach, -seen)))


def scan(code, joint=False):
    """An independent integer evaluation in the degree alphabet."""
    for n, exposed in CASES:
        w = "".join("5" if code >> i & 1 else "7" if n <= 7 and code >> (6+i) & 1 else "6"
                    for i in range(n-int(exposed))) + ("7" if exposed else "")
        h = w.count("7")
        total = 0
        for i, c in enumerate(w):
            pair = "".join(sorted((w[i-1], w[(i+1) % n])))
            far = "5" in w[i-2] + w[(i+2) % n]
            if joint:
                single = 29
                shared = {"55": 29, "56": 21, "57": 22, "66": 6, "67": 21, "77": 13}[pair]
                loss = {"55": 29, "56": 21, "57": 9, "66": 14, "67": 12, "77": 24}[pair]
                gain = {"55": 0, "56": 7, "57": 14, "66": 0, "67": 21, "77": 16}[pair]
            else:
                shared = {"55": 18, "56": 15, "57": 15, "66": 4, "67": 12, "77": 8}[pair]
                single = 17 if pair == "56" else 18
                loss = {"55": 18, "56": 14, "57": 7, "66": 10, "67": 7, "77": 14}[pair]
                gain = {"55": 0, "56": 5, "57": 9, "66": 0, "67": 14, "77": 8}[pair]
            if n == 5:
                if c == "7":
                    total += single if h == 1 else shared
                if c == "6":
                    total += gain
                if not h:
                    total += 12 if joint else 8
            elif n == 6:
                total += 29 if joint else 18
                if c == "7":
                    total -= loss
                elif c == "5":
                    total += gain + (12 if joint else 8)*int(pair == "66" and not far)
            elif c == "5":
                total += shared if pair not in ("56", "66") or (n == 7 and far) else single
            elif c == "6":
                total += loss
        if n < 7:
            forbidden = ("555", "565") if n == 5 else ("555", "5565", "5655", "5665")
            ok = not any(t in w*2 for t in forbidden)
            ok &= "5" not in w or h > 0
            ok &= "575" not in w*2 or h >= 2
            breach = total < (57 if joint else 36) if n == 5 else total > (174 if joint else 108)
            yield total, ok, breach
            continue

        if n == 7:
            if joint:
                total += 62-(62, 62, 60, 40, 16, 0, 0, 0)[h]
            else:
                total += 43-(43, 43, 42, 26, 12, 0, 0, 0)[h]
            hit = any(t in w*2 for t in ("5555", "5565", "5655"))
            for half in (w[:-1], w[-2::-1]):
                hit |= half in {"655655", "556655", "556555", "556656",
                                "566556", "555665", "556665"}
            if joint:
                # Read the fee at each exceptional position directly.
                for word, indices in [("665566", (2, 3)), ("566566", (3,)), ("665665", (2,))]:
                    if w[:-1] == word:
                        hit |= all(total-29+(21 if "5" in w[i-1]+w[i+1] else 6) <= 119
                                   for i in indices)
        elif exposed:
            hit = (w[:-1] in {"5555655", "5565555", "5565655"} or
                   any(half in {"5555565", "5556565"} for half in (w[:-1], w[-2::-1])) or
                   any(all(w[(i+j) % n] == "5" for j in (1, 2, 3, 5, 6, 7)) for i in range(n)))
            if joint:
                hit |= w[:-1] in {"5565565", "5655565", "5655655", "5656565"}
        else:
            windows = ("55666566", "55665666", "56565656", "55656656",
                       "56565666", "56566566", "55656666", "55666656")
            if n == 9:
                windows = ("556655666", "556556556", "565656566")
                if joint:
                    windows += ("556556566", "665655655")
            hit = any(all(u != "5" or w[(i+j) % n] == "5" for j, u in enumerate(row))
                      for i in range(n) for row in windows)
        cap = 57*(n-6)+62 if joint else 36*(n-6)+43
        yield total, total > cap, not hit


def inspect(raw, cases):
    read, neg, parts, full = decode(raw, cases, 20)
    period = (1 << (1 << 12))-1
    repeat = full // period
    expected = [[0, 0] for _ in cases]
    totals = []
    for case in cases:
        table = []
        for group in case.sums:
            terms = []
            seen = 0
            for k, bit in group:
                pattern = read(bit)
                require(not (seen & pattern), case.n + " exclusive charges")
                seen |= pattern
                pattern &= period
                require(pattern*repeat == read(bit), "padded bits in a charge")
                terms.append((k, pattern))
            table.extend(terms)
        totals.append(table)
    for code in range(1 << 12):
        for case, table, row, (s, a, b) in zip(cases, totals, expected, scan(code, cases[0].joint), strict=True):
            value = sum(k for k, t in table if t >> code & 1)
            if case.savings:
                value = case.max_fee*case.size-value
            require(value == s, f"{case.n} charge {code}")
            row[0] |= a << code
            row[1] |= b << code
    for case, (a, b) in zip(cases, expected, strict=True):
        x, y = parts(neg(case.goal))
        require(read(x) == a*repeat, case.n + " bound or hypothesis")
        require(read(y) == b*repeat, case.n + " alternatives")
        require(read(case.goal) == full, "rim implication")
        require(read(case.control) != full, case.n + " altered bound or missing repair")


def main(um, bridge, dk, folder, direct, joint=False):
    more = {}

    def cases(terms):
        return [Capacity(terms, n, exposed, direct, joint) for n, exposed in CASES]

    def controls(row):
        for case in row[1:]:
            more[case.n] = case.terms.dump(case.control)
        return row[0].control

    prove_laws(um, bridge, dk, folder, 5, cases, inspect, controls)
    for name, altered in more.items():
        broken = folder / ("broken-" + name)
        broken.mkdir()
        (broken / "challenge.umd").write_bytes(altered)
        rejected(um, broken, folder / "all.ump")
    measure(um, folder)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    for name in ("micromath", "curriculum", "dk", "output"):
        parser.add_argument(name, type=lambda s: Path(s).resolve())
    parser.add_argument("--direct", action="store_true", help="use explicit binary addition")
    parser.add_argument("--joint", action="store_true", help="use the shared outer-contact bound")
    args = parser.parse_args()
    main(args.micromath, args.curriculum, args.dk, args.output, args.direct, args.joint)
