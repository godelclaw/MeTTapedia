"""Preserve a chosen singleton through arbitrary colour inputs.

Each assertion checks a single insertion. Some neighbours are outputs
of previous insertions. The shared proof plugs those signals directly
into the same three-colour avoidance theorem. No properness premise is
needed for the individual assertions.
"""
from argparse import ArgumentParser
from itertools import product
from pathlib import Path
import shutil

from circuit import AND
from compose import link
from layer_laws import Law
from midpoint import prove_laws
from pentagon_laws import wrong_projection
from phase_splice_law import decode
from port_laws import measure
from readback import require
from reindex import Reindex
from replay import rejected, verify

# Around each pentagon an instruction adds a new site between two
# existing positions, or copies one site and inserts between the copies.
# Numbering agrees with LocalPortPackHexagon and LocalPortPackHeptagon.
SHAPES = (
    "12345", "01235", "01245", "01345", "02345", "01234",
    "23456=02", "23456=16", "23456!16", "23456!02", "12345=05",
    "12345!05", "12346", "12356", "12456", "13456", "12345!16",
)


def programs():
    """Each leaf of a term is a core index. A branch inserts between two terms."""
    for index, shape in enumerate(SHAPES):
        n = 6 if index < 6 else 7
        core = tuple(map(int, shape[:5]))
        for anchor in range(5):
            term = dict(zip(core, range(5), strict=True))
            if '=' in shape:
                i, j = map(int, shape[-2:])
                if term[j] == anchor:
                    continue
                term[i] = term[j]
            if '!' in shape:
                i, j = map(int, shape[-2:])
                a, b = (i, j) if j in term else (j, i)
                ends = [(a-1) % n, (a+1) % n]
                require(sum(k in term for k in ends) == 1, "first ear")
                other = next(k for k in ends if k in term)
                term[a] = (term[other], term[b])
            for i in range(n):
                if i not in term:
                    term[i] = (term[(i-1) % n], term[(i+1) % n])
            yield shape, anchor, tuple(term[i] for i in range(n))


def compare(lean):
    """Match the two core projections, extra edges and folded terms to Lean."""
    def token(t):
        if isinstance(t, int):
            return f".base {t}"
        a, b = map(token, t)
        return f".add ({a}) ({b})"

    def array(items):
        return "![" + ",".join(items) + "]"

    def shape(s):
        link = ".none"
        if len(s) > 5:
            kind = "fold" if s[5] == '=' else "edge"
            link = f".{kind} {s[6]} {s[7]}"
        return "⟨" + array(s[:5]) + "," + link + "⟩"

    def check(file, header, target):
        source = (lean / ("LocalPortPack"+file+".lean")).read_text()
        require(source.count(header) == 1, "declaration")
        block = source.split(header)[1].split("\n\n")[0]
        require("".join(block.split()) == "".join(target.split()), header)

    words = {s: w for s, _, w in programs()}
    for n, file, shapes in [(6, "Hexagon", SHAPES[:6]), (7, "Heptagon", SHAPES[6:])]:
        hdr = f"def pieces : Fin {len(shapes)} → Pattern {n} := "
        check(file, hdr, array(map(shape, shapes)))
        hdr = f"def sites : Fin {len(shapes)} → Fin {n} → Site := "
        check("Spots", hdr, array(array(map(token, words[s])) for s in shapes))


def distinct():
    todo = {}

    def visit(t, anchor):
        if isinstance(t, tuple):
            for v in t:
                visit(v, anchor)
            todo[t, anchor] = None

    # Start with three different inputs. Substitution also allows
    # collisions between the input wires.
    for _, anchor, word in programs():
        for t in word:
            visit(t, anchor)
    key = next(x for x in todo if len({x[1], *x[0]}) == 3 and
               all(isinstance(y, int) for y in x[0]))
    yield key
    yield from (x for x in todo if x != key)


class Insert(Law):
    def both(self, a, b):
        # Keep the application tree even on coincident input signals.
        if a == 1:
            return b
        if b == 1:
            return a
        if (a, b) not in self.gates:
            self.gates[a, b] = len(self.symbols)
            self.symbols.append(self.terms.define(AND, self.sym(a), self.sym(b)))
        return self.gates[a, b]

    def spare(self, u, v, mark):
        def has(c):
            return self.any([self.both(x if c & 1 else -x, y if c & 2 else -y)
                             for x, y in (u, v, mark)])

        # The first unused colour. If 0,1,2 all occur, use 3.
        a, b, c = map(has, range(3))
        return self.both(a, self.any([-b, c])), self.both(a, b)

    def __init__(self, terms, i, task):
        super().__init__(terms, f"ear{i}")
        self.task = (tree, anchor) = task
        inputs = [(2*i+2, 2*i+3) for i in range(5)]
        mark = inputs[anchor]

        def get(t):
            if isinstance(t, int):
                return inputs[t]
            u, v = map(get, t)
            return self.spare(u, v, mark)

        u, v = map(get, tree)
        w = get(tree)
        self.args = [self.sym(i) for t in (u, v, mark) for i in t]
        self.bits = [self.sym(i) for i in w]

        def same(o):
            return -self.any([self.xor(a, b) for a, b in zip(o, w, strict=True)])

        self.clashes = [same(o) for o in (u, v, mark)]
        self.finish([1, self.any(self.clashes)])
        self.broken = terms.neg(self.goal)


def inspect(raw, cases):
    read, neg, parts, full = decode(raw, cases)
    rows = list(programs())
    require(len(rows) == 82 and len(cases) == len(set(distinct())), "insertion coverage")
    # Read each function and both sides of each disjunction from the
    # serialized declaration graph. Code i indexes one assignment of five colours.
    for case in cases:
        tree, anchor = case.task
        expected = [0]*8
        for code in range(1024):
            colours = [(code >> (2*i)) & 3 for i in range(5)]

            def value(t):
                if isinstance(t, int):
                    return colours[t]
                a, b = map(value, t)
                return min(set(range(4)) - {a, b, colours[anchor]})

            for i, t in enumerate((*tree, anchor, tree)):
                x = value(t)
                for j in range(2):
                    expected[2*i+j] |= ((x >> j) & 1) << code
        require(list(map(read, case.args+case.bits)) == expected, "inputs and witness")
        guard, violation = parts(neg(case.goal))
        require(read(guard) == full, "unconditional")
        t, z = parts(neg(violation))
        x, y = parts(t)
        require([x, y, z] == [case.sym(-a) for a in case.clashes], "three inequalities")
        require(all(read(v) == full for v in (x, y, z)), "forbidden colour")
        require(read(case.goal) == full and read(case.broken) == 0, "assertion")
    by_task = {case.task: case for case in cases}
    applications = 0
    for shape, anchor, word in rows:
        core = tuple(map(int, shape[:5]))
        for u in product(range(4), repeat=5):
            if len(set(u)) != 4 or any(u[i] == u[i-1] for i in range(5)):
                continue
            if u.count(u[anchor]) != 1:
                continue
            code = sum(c << (2*i) for i, c in enumerate(u))

            def value(t):
                if isinstance(t, int):
                    return u[t]
                lo, hi = by_task[t, anchor].bits
                return ((read(lo) >> code) & 1) + 2*((read(hi) >> code) & 1)

            w = tuple(map(value, word))
            require(tuple(w[i] for i in core) == u, "core colours")
            require(all(c != w[i-1] for i, c in enumerate(w)), "rim properness")
            require(w.count(u[anchor]) == 1, "reserved singleton")
            if len(shape) > 5:
                i, j = map(int, shape[-2:])
                require((w[i] == w[j]) == ('=' in shape), "chord or fold")
            applications += 1
    print(len(cases), "distinct insertions,", len(rows), "targets,", applications, "extensions")


def main(um, bridge, dk, folder):
    compare(Path(__file__).resolve().parents[4] / "lean/fourcolor-classical/MettapediaFourColor")
    direct, shared = folder / "direct", folder / "shared"
    cases = []
    transport = None

    def make(terms):
        nonlocal transport
        cases.extend(Insert(terms, i, task) for i, task in enumerate(distinct()))
        base = cases[0]
        inputs = list(terms.inputs.values())

        def wires(case):
            moves = dict(zip(base.args, case.args, strict=True))
            require(len(moves) == 6, "generic inputs")
            return [moves.get(x, x) for x in inputs]

        transport = Reindex(terms, ((base.goal, row.goal, wires(row)) for row in cases[1:]))
        return cases

    prove_laws(um, bridge, dk, direct, 4, make, inspect, lambda row: row[0].broken)
    shared.mkdir()
    for name in ("join", "challenge.umd", "all.umd"):
        shutil.copy2(direct / name, shared / name)
    unit = cases[0]
    (shared / unit.n).mkdir()
    shutil.copy2(direct / unit.n / "proof.ump", shared / unit.n / "proof.ump")
    terms = unit.terms
    root = terms.conjoin([case.goal for case in cases])
    require(terms.dump(root) == (shared / "challenge.umd").read_bytes(), "same target")
    steps = link(bridge, dk, shared, [unit], root, derived=transport)
    print(steps, "linking instructions", verify(um, shared, shared / "all.ump"))
    wrong_projection(um, shared, steps)
    for output in (direct, shared):
        rejected(um, direct / "broken", output / "all.ump")
        measure(um, output)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    for name in ("micromath", "curriculum", "dk", "output"):
        parser.add_argument(name, type=lambda s: Path(s).resolve())
    args = parser.parse_args()
    main(args.micromath, args.curriculum, args.dk, args.output)
