"""Stock Boolean proofs for signed site choices and the two-cut repair."""

from argparse import ArgumentParser
from pathlib import Path

from layer_laws import Law
from midpoint import prove_laws
from phase_splice_law import decode
from port_laws import measure
from readback import require
from replay import rejected
from strand import fails, reductions


class System(Law):
    """The independent nonzero readings are arbitrary signs modulo three."""

    def __init__(self, terms, i, forms):
        super().__init__(terms, f"rows{i}")
        self.forms = forms
        positive = []
        for row in forms:
            q = [1, -1, -1]
            for t, w in enumerate(row, start=2):
                if w:
                    q = [self.any((self.both(t, q[(j-w) % 3]),
                                   self.both(-t, q[(j+w) % 3]))) for j in range(3)]
            positive.append(-q[0])
        self.finish(positive)
        if len(forms[0]) == 2:
            self.broken = terms.neg(self.sym(positive[0]))


class Site(Law):
    def __init__(self, terms):
        super().__init__(terms, "choice")

        def trit(i):
            return [-self.xor(i, i+1), self.both(i, -(i+1)), self.both(-i, i+1)]

        def keep(x, flag):
            return [self.any((-flag, x[0])), self.both(flag, x[1]), self.both(flag, x[2])]

        def add(x, y):
            return [self.any(self.both(x[i], y[(j-i) % 3]) for i in range(3)) for j in range(3)]

        a, b, c = trit(2), trit(4), trit(6)
        u, v = 8, 9
        ab = add(b, a)
        gates = [b[0], ab[0], add(b, c)[0], add(ab, c)[0]]
        actual = add(add(b, keep(a, u)), keep(c, v))[0]
        conflict = self.any(self.both(k, self.both(x, y)) for k, (x, y) in
                            zip(gates, [(-u, -v), (u, -v), (-u, v), (u, v)], strict=True))
        self.wires = list(map(self.sym, [*gates, actual, conflict]))
        self.finish([self.any((actual, conflict)), -self.both(actual, conflict)])


def values(m):
    def bit(i):
        return (m >> i) & 1

    a, b, c = (bit(i)-bit(i+1) for i in (0, 2, 4))
    u, v = bit(6), bit(7)
    r = [x % 3 == 0 for x in (b, b+a, b+c, b+a+c)]
    return [*r, (b+u*a+v*c) % 3 == 0, r[u+2*v]]


def readback(raw, cases):
    read, neg, _, full = decode(raw, cases)
    first, *systems = cases
    masks = range(1024)
    for t, column in zip(first.wires, zip(*(values(m) for m in masks)), strict=True):
        require(read(t) == sum(1 << m for m, v in enumerate(column) if v), "trit semantics")
    require(read(first.goal) == full, "site law")
    for s in systems:
        terms = s.terms
        require(terms.conjoin([s.sym(x) for x in s.constraints]) == neg(s.goal), "site list")
        for row, w in zip(s.forms, s.constraints, strict=True):
            vector = sum(1 << m for m in masks if not fails([row], m))
            require(vector == read(s.sym(w)), "linear form")
        require(read(s.goal) == full, "one zero is forced")
    require(read(broken(cases)) != full, "dropping a line form destroys the obstruction")


def broken(cases):
    return next(s.broken for s in cases if hasattr(s, "broken"))


def broken_join(um, folder):
    """Reuse the left operand in the right slot of the last binary substitution."""
    from repack_micromath import read_proof, write_proof
    header, code = read_proof((folder / "all.ump").read_bytes())
    op, fields = code[-1]
    require(op == 7 and fields[1] != fields[2], "root uses two distinct operands")
    code[-1] = op, (fields[0], fields[1], fields[1], *fields[3:])
    bad = folder / "wrong-join.ump"
    bad.write_bytes(write_proof(header, code))
    require(read_proof(bad.read_bytes()) == (header, code), "negative control encoding")
    rejected(um, folder, bad)


def main(um, bridge, dk, folder):
    systems = list(reductions())
    require(len(systems) == 33 and max(len(g[0]) for g in systems) == 10, "basis size")

    def build(terms):
        return [Site(terms), *(System(terms, i, g) for i, g in enumerate(systems))]

    prove_laws(um, bridge, dk, folder, 4, build, readback, broken)
    measure(um, folder)
    broken_join(um, folder)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    for argument in ("micromath", "curriculum", "dk", "output"):
        parser.add_argument(argument, type=lambda s: Path(s).resolve())
    args = parser.parse_args()
    main(args.micromath, args.curriculum, args.dk, args.output)
