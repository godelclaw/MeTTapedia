"""Ten rim laws for the five-switch alternative at a five-six contact.

Each input bit selects a site of the component. Planarity supplies the
exclusions in Lean. Here we verify exactly what the resulting switch does.
"""

from argparse import ArgumentParser
from pathlib import Path

from layer_laws import Law
from midpoint import prove_laws
from phase_splice_law import decode
from port_laws import measure
from readback import require


# Rows read u,j,b,k,v,z,w. In each branch record the pair, root, excluded sites.
# A successful branch also specifies the colours of the two removed vertices.
ROWS = ("0212012", "0210212", "0210213", "0230213", "0230203", "0232023")
EXIT = (("13", 2, (5,), "31"), ("01", 5, (0,), "13"), ("02", 4, (0,), "23"),
        ("23", 6, (4,), "31"), ("13", 2, (6,), "13"))
NEXT = (("02", 4, (0,)), ("23", 6, (1, 4)), ("13", 2, (5, 6)),
        ("01", 5, (0, 3)), ("02", 4, (0,)))


class Switch(Law):
    def __init__(self, terms, i, leave):
        super().__init__(terms, ("exit" if leave else "next") + str(i))
        self.i, self.leave = i, leave
        pair, root, away = (EXIT if leave else NEXT)[i][:3]
        row = ROWS[i]
        sw = list(range(2, 9))
        exclusions = [-sw[j] for j in away]
        tests = [sw[root]]
        for j, x in enumerate(row):
            if x not in pair:
                tests.append(-sw[j])
            elif row[j-1] in pair:
                tests.append(-self.xor(sw[j-1], sw[j]))

        def is_colour(j, target):
            x = row[j]
            y = pair[1-pair.index(x)] if x in pair else x
            if x == y:
                return 1 if x == target else -1
            if x == target:
                return -sw[j]
            return sw[j] if y == target else -1

        if leave:
            a, y = EXIT[i][3]
            bad = [1 if a == y else -1] + [is_colour(j, a) for j in (0, 4, 5, 6)]
            bad += [is_colour(j, y) for j in range(5)]
        else:
            bad = [-is_colour(j, x) for j, x in enumerate(ROWS[i+1])]
        tests.append(self.any(bad))
        self.finish(exclusions + tests)
        self.weaker = terms.neg(terms.conjoin([self.sym(t) for t in tests]))


def expected(i, leave, bits):
    pair, root, away = (EXIT if leave else NEXT)[i][:3]
    active = {j for j in range(7) if bits >> j & 1}
    row = ROWS[i]
    checks = [j not in active for j in away] + [root in active]
    for j in range(7):
        if row[j] not in pair:
            checks.append(j not in active)
        elif row[j-1] in pair:
            checks.append(((j-1) % 7 in active) == (j in active))
    trans = str.maketrans(pair, pair[::-1])
    out = "".join(x.translate(trans) if j in active else x for j, x in enumerate(row))
    if leave:
        a, y = EXIT[i][3]
        bad = a == y or a in out[4:] + out[0] or y in out[:5]
    else:
        bad = out != ROWS[i+1]
    return checks + [bad]


def inspect(raw, cases):
    read, neg, parts, full = decode(raw, cases)

    def inputs(t, n):
        if n == 1:
            return [read(t)]
        a, b = parts(t)
        return inputs(a, (n+1)//2) + inputs(b, n//2)

    for law in cases:
        fields = inputs(neg(law.goal), len(law.constraints))
        feasible = set()
        for bits in range(1024):
            actual = [(mask >> bits) & 1 for mask in fields]
            require(actual == expected(law.i, law.leave, bits), "serialized switch")
            if all(actual[:-1]):
                feasible.add(bits % 128)
        require(feasible and read(law.goal) == full, law.n)
        require(read(law.weaker) != full, "lost exclusion")


def main(um, bridge, dk, folder):
    def cases(terms):
        return [Switch(terms, i, leave) for i in range(5) for leave in (True, False)]

    prove_laws(um, bridge, dk, folder, 4, cases, inspect, lambda laws: laws[-1].weaker)
    measure(um, folder)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    for name in ("micromath", "curriculum", "dk", "output"):
        parser.add_argument(name, type=lambda s: Path(s).resolve())
    args = parser.parse_args()
    main(args.micromath, args.curriculum, args.dk, args.output)
