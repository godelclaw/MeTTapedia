"""Link the tube obstruction to the joint exchange laws in Micromath."""

from argparse import ArgumentParser
from itertools import product
from pathlib import Path
import re
from struct import iter_unpack, unpack_from

from augment_laws import Exchange, laws
from augment_tube import tube
from augment import check, edge
from circuit import NOT, AND, LEFT, RIGHT, TRUE
from layer_laws import Law
from midpoint import prove_laws


def records():
    g, m, _, _ = tube(1)
    for x in range(66):
        a, b, c = sorted(g[x], key=lambda y: (edge(x, y) not in m, y))
        yield x, a, b, c, int(edge(x, a) in m)


class Prefix(Law):
    """The sign bits are followed by one retention bit per old pair."""

    def __init__(self, terms):
        super().__init__(terms, "prefix")
        self.keep = {}
        constraints = []
        for x, a, b, c, old in records():
            def pair(y):
                return -self.xor(x+2, y+2)
            selected = pair(a)
            if old:
                selected = self.keep.setdefault(edge(x, a), 79+len(self.keep))
                constraints.append(self.any([selected, -pair(a)]))
            constraints.append(Exchange.one(self, selected, pair(b), pair(c)))
        self.finish(constraints)


def readback(blob, cases):
    # Reconstruct the UMD projections. For each output compute the Boolean
    # function on its entire support, including any unexpected inputs.
    end = 24 + 32*unpack_from("<Q", blob, 16)[0]
    goal = unpack_from("<QQQ", blob, end)[2]
    definitions = dict((z, (op, i, j)) for z, op, i, j in iter_unpack("<4Q", blob[24+32*22:end]))
    names = {0: range(60), 1: range(60, 120)}
    support = {TRUE: set()}
    for z, (op, i, j) in definitions.items():
        if op in (LEFT, RIGHT):
            check(i == j and len(names[i]) > 1)
            part = names[i]
            k = (len(part)+1)//2
            names[z] = part[:k] if op == LEFT else part[k:]
            if len(names[z]) == 1:
                support[z] = set(names[z])
        elif op in (NOT, AND):
            check(op == AND or i == j)
            support[z] = support[i] | support[j]
        else:
            raise ValueError(op)

    def evaluate(z, assignment):
        if z == TRUE:
            return 1
        if z in names:
            return assignment[names[z][0]]
        op, i, j = definitions[z]
        if op == NOT:
            return 1-evaluate(i, assignment)
        check(op == AND)
        return evaluate(i, assignment) & evaluate(j, assignment)

    def test(root, wanted, predicate):
        keys = sorted(support[root] | set(wanted))
        check(len(keys) <= 10)
        for bits in product(range(2), repeat=len(keys)):
            d = dict(zip(keys, bits))
            check(evaluate(root, d) == predicate(d))

    def verify_root(root, leaves):
        if len(leaves) == 1:
            check(root == leaves[0])
            return
        op, i, j = definitions[root]
        check(op == AND)
        k = (len(leaves)+1)//2
        verify_root(i, leaves[:k])
        verify_root(j, leaves[k:])

    verify_root(goal, [case.goal for case in cases])
    for case in cases:
        check(definitions[case.goal] == (NOT, case.bad, case.bad))
        verify_root(case.bad, [case.sym(x) for x in case.constraints])
    prefix = cases[-1]
    for law in cases[:-1]:
        for i, t in enumerate(law.constraints):
            test(law.sym(t), range(10), lambda d: law.inspect(None, [d[j] for j in range(10)])[i])

    source = (Path(__file__).resolve().parents[4] / "lean/fourcolor-classical" /
              "MettapediaFourColor/AugmentPrefix.lean").read_text()
    rows = [(int(x), int(a), int(b), int(c), int(k == "true")) for x, a, b, c, k in
            re.findall(r"\bp (\d+) (\d+) (\d+) (\d+) (true|false)", source)]
    check(rows == list(records()))
    keep = {}
    todo = iter(prefix.sym(t) for t in prefix.constraints)
    for x, a, b, c, old in rows:
        if old:
            h = keep.setdefault(edge(x, a), 77+len(keep))
            test(next(todo), (x, a, h), lambda d: d[h] or d[x] != d[a])
        else:
            h = a
        test(next(todo), (x, h, b, c),
             lambda d: (d[h] if old else d[x] == d[a]) + (d[x] == d[b]) + (d[x] == d[c]) == 1)
    check(next(todo, None) is None and len(keep) == 34)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    for name in ("micromath", "curriculum", "dk", "output"):
        parser.add_argument(name, type=lambda s: Path(s).resolve())
    args = parser.parse_args()
    prove_laws(args.micromath, args.curriculum, args.dk, args.output, 9,
               lambda t: [*laws(t), Prefix(t)], readback,
               lambda cases: cases[-1].sym(cases[-1].constraints[0]))
