"""Cyclic fees and the packing of five independent large vertices."""

from argparse import ArgumentParser
from itertools import product
from pathlib import Path

from midpoint import prove_laws
from phase_splice_law import decode
from port_laws import measure
from readback import require
from rim_floor import Rim


def solar(m, x):
    return 44 + 12*x


def shared(m, x):
    return 18 if m == 2 else 39 if m == 1 else 35 if x == 2 else 44


def hexagon(m, x):
    return 20 + 2*x if not m else 16 if m+x == 2 else 12


def side(m, x):
    return 10 + 10*x if m == 1 else 12 if x == 1 else 0


class Budget(Rim):
    def above(self, rows, limit):
        """Add one mutually exclusive list of payments per row, low bit first."""
        width = sum(max(row) for row in rows).bit_length()
        bits = [-1]*width
        for row in rows:
            carry = -1
            for i, a in enumerate(bits):
                flags = [self.any(v) for k, v in row.items() if k >> i & 1]
                b = self.any(flags) if flags else -1
                digit = self.xor(a, b)
                bits[i] = self.xor(digit, carry)
                carry = self.any([self.both(a, b), self.both(digit, carry)])
        test = -1
        for i, bit in enumerate(bits):
            test = self.both(test, bit) if limit >> i & 1 else self.any([test, bit])
        return test

    def __init__(self, terms, n, exposed):
        super().__init__(terms, ("open" if exposed else "closed") + str(n))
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
            return self.any([match(w, i) for w in words for i in range(n)])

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
                    group.setdefault(k, []).append(self.all_of(tests))

            for l, r in product(flags, repeat=2):
                m, x = (l+r).count("7"), (l+r).count("6")
                gate = self.both(flags[l][i-1], flags[r][j])
                if n == 5:
                    put(solar(m, x), gate, big[i], alone)
                    put(shared(m, x), gate, big[i], many)
                    put(side(m, x), gate, six[i], alone)
                    put(10 if m == 1 else 0, gate, six[i], many)
                    put(18, gate, -some)
                elif n == 6:
                    put(24-hexagon(m, x), gate, big[i])
                    put(24, gate, six[i])
                    put(24+side(m, x), gate, p[i])
                else:
                    joint = 1 if m or not x else far if n == 7 else -1
                    put(shared(m, x), gate, p[i], joint)
                    put(solar(m, x), gate, p[i], -joint)
                    put(hexagon(m, x), gate, six[i])
            rows.append(group)
            if n == 6:
                rows.append({18: [self.all_of([six[i-1], p[i], six[j], -far])]})
            elif n == 7:
                gap = self.all_of([p[i-1], -p[i], p[j]])
                # Add six per site to make the signed request nonnegative.
                rows.append({6: [-gap], 12: [self.both(gap, -far)]})
            elif n >= 8 and exposed:
                rows.append({6: [self.all_of([p[i-1], big[i], p[j]])]})

        if n <= 6:
            common = [self.any([-self.any(p), some]), self.any([-contains("575"), many]),
                      -contains("555")]
            if n == 5:
                self.finish([self.all_of(common + [-contains("565")]), -self.above(rows, 87)])
            else:
                extra = -contains("5565", "5655", "5665")
                over = self.above(rows, 144)
                self.control = terms.neg(self.sym(self.all_of(common + [over])))
                self.finish([self.all_of(common + [extra]), over])
            return

        over = self.above(rows, 88*n-412+(42 if n == 7 else 0))
        if n == 7:
            four = contains("5555")
            arc = self.any([match(w) for w in (
                "655655", "556556", "556655", "556555", "555655",
                "556656", "656655", "566556", "655665")])
            # Keep each threshold conditional on the associated repair.
            # The signed bill has been shifted by 42.
            fail = self.both(over, -arc)
            strong = self.any([self.both(self.at_least(big, d), self.above(rows, 42+limit))
                               for d, limit in ((2, 188), (3, 152), (4, 124), (5, 88))])
            corner = self.all_of([many, -self.at_least(big, 3), contains("77"),
                                  self.above(rows, 42+175)])
            self.control = terms.neg(self.sym(self.both(-four, self.any([fail, strong, corner]))))
            spill = contains("55565", "56555", "55665", "56655", "55655")
            self.finish([-four, self.any([fail, strong, self.both(corner, -spill)])])
            return
        elif exposed:
            hits = self.any([contains(".555.555"), match("5555655"),
                             match("5565555"), match("5565655")])
        elif n == 8:
            hits = contains("55...5", "55..5", "5.5.5.5", "55.5..5", "5.5.5", "5.5..5")
        else:
            hits = contains("55..55", "55.55.55", "5.5.5.5")
        self.finish([over, -hits])


CASES = ((5, False), (6, False), (7, True), (8, True), (8, False), (9, False))


def obligations(code):
    """Integer reading of each operand, independent of the binary sum circuit."""
    for n, exposed in CASES:
        w = "".join("5" if code >> i & 1 else "7" if n <= 7 and code >> (6+i) & 1 else "6"
                    for i in range(n-int(exposed))) + ("7" if exposed else "")
        total = 0
        for i, c in enumerate(w):
            sides = w[i-1] + w[(i+1) % n]
            far = "5" in w[i-2] + w[(i+2) % n]
            sx = sides.count("6")
            h = sides.count("7")
            if n < 7:
                v = w.count("7")
                if n == 5 and not v:
                    total -= 18
                elif c == "7":
                    if n == 6:
                        total -= (12 if "5" in sides else 16) if h else 20+2*sx
                    elif v == 1:
                        total -= 44+12*sx
                    else:
                        total -= {"55": 44, "56": 44, "57": 39,
                                  "66": 35, "67": 39, "77": 18}["".join(sorted(sides))]
                elif int(c)+n == 11:
                    cost = 10*int(h == 1)
                    if n == 6 or v == 1:
                        cost = 20 if h == sx == 1 else 12 if sx == 1 else cost
                    total += cost if n == 6 else -cost
                    if n == 6 and sx == 2 and not far:
                        total += 18
            else:
                if c == "5":
                    if h or not sx or (n == 7 and far):
                        total += 18 if h == 2 else 39 if h else 35 if sx == 2 else 44
                    else:
                        total += 44+12*sx
                elif c == "6":
                    total += 20+2*sx if not h else 16 if "5" not in sides else 12
                if sides == "55" and c != "5":
                    if n == 7:
                        total += -6 if far else 6
                    elif c == "7":
                        total += 6
        if n < 7:
            forbidden = ("555", "565") if n == 5 else ("555", "5565", "5655", "5665")
            ok = not any(t in w*2 for t in forbidden)
            ok &= "5" not in w or "7" in w
            ok &= "575" not in w*2 or w.count("7") >= 2
            yield ok, total > (-88 if n == 5 else 0)
            continue
        if n == 7:
            fail = total > 204 and w[:-1] not in {
                "655655", "556556", "556655", "556555", "555655",
                "556656", "656655", "566556", "655665"}
            h = w.count("7")
            if h >= 2:
                fail |= total > (188 if h == 2 else 152 if h == 3 else 124 if h == 4 else 88)
                if h == 2 and "77" in w*2 and total > 175:
                    band = w[1:-1] if w[0] == "7" else w[:-2]
                    fail |= band not in {"55565", "56555", "55665", "56655", "55655"}
            yield "5555" not in w*2, fail
            continue
        elif exposed:
            hit = w[:-1] in {"5555655", "5565555", "5565655"} or any(
                all(w[(i+j) % n] == "5" for j in (1, 2, 3, 5, 6, 7)) for i in range(n))
        else:
            rows = ("55666566", "55665666", "56565656", "55656656", "56565666", "56566566")
            if n == 9:
                rows = ("556655666", "556556556", "565656566")
            hit = any(all(u != "5" or w[(i+j) % n] == "5" for j, u in enumerate(row))
                      for i in range(n) for row in rows)
        yield total > 88*n-412, not hit


    for p in range(3):
        u, d = code & 127, (code >> 7) & 7
        ok = p <= d <= 4 and u <= 116 and (d < 2 or u <= 100)
        ok &= (d != 3 or u <= 64) and (d != 4 or u <= 36)
        ok &= d != 2 or p != 2 or u <= 87
        yield ok, not (p <= d <= 4 and (2+2*p)*u + 100*(d-p) <= 522)


class Load(Rim):
    """Seven bits give the weight, three give the bound on large neighbours."""

    def __init__(self, terms, p):
        super().__init__(terms, ("none", "one", "two")[p])

        def le(n):
            if n < 0:
                return -1
            if n >= 127:
                return 1
            test = 1
            for i in range(7):
                bit = 2+i
                test = self.any([-bit, test]) if n >> i & 1 else self.both(-bit, test)
            return test

        def degree(d):
            return self.all_of(bit if (d >> i) & 1 else -bit
                               for i, bit in enumerate((9, 10, 11)))

        ds = range(p, 5)
        limits = (116, 116, 87 if p == 2 else 100, 64, 36)
        legal = self.any(self.both(degree(d), le(limits[d])) for d in ds)

        def covered(k):
            return self.any(self.both(degree(d), le((k-100*(d-p)) // (2+2*p))) for d in ds)

        if p == 2:
            self.control = terms.neg(self.sym(self.both(legal, -covered(521))))
        self.finish([legal, -covered(522)])


def inspect(raw, cases):
    read, neg, parts, full = decode(raw, cases, 20)
    # The operands have period 2^12. Check this too, covering all pad bits.
    period = (1 << (1 << 12))-1
    repeat = full // period
    expected = [[0, 0] for _ in cases]
    for code in range(1 << 12):
        for row, pair in zip(expected, obligations(code), strict=True):
            for i, value in enumerate(pair):
                row[i] |= value << code
    for case, (a, b) in zip(cases, expected, strict=True):
        x, y = parts(neg(case.goal))
        require(read(x) == a*repeat, case.n + " hypothesis")
        require(read(y) == b*repeat, case.n + " alternatives")
        require(read(case.goal) == full, "rim implication")
    require(read(cases[1].control) != full, "dropping the hexagon exclusions must fail")
    require(read(cases[2].control) != full, "dropping the five-site repairs must fail")
    require(not (read(cases[-1].control) >> (87+2*128) & 1), "521 fails at a triangle")


def main(um, bridge, dk, folder):
    def cases(terms):
        return [Budget(terms, n, exposed) for n, exposed in CASES] + [
            Load(terms, p) for p in range(3)]

    prove_laws(um, bridge, dk, folder, 5, cases, inspect, lambda laws: laws[2].control)
    measure(um, folder)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    for name in ("micromath", "curriculum", "dk", "output"):
        parser.add_argument(name, type=lambda s: Path(s).resolve())
    args = parser.parse_args()
    main(args.micromath, args.curriculum, args.dk, args.output)
