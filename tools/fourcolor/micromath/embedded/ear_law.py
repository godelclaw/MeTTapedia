"""Two six-cycle interfaces, with one and two movable tip positions.

Read the choices of contraction centres and directed crossings from
the Lean declarations. Reconstruct the entire set of legal outputs for
each choice, then check the symbolic support-set argument in Micromath.
"""

from argparse import ArgumentParser
from ast import literal_eval
from collections import Counter
from itertools import permutations, product
from pathlib import Path
from struct import iter_unpack, unpack_from

import circuit
from circuit import AND, LEFT, NOT, RIGHT
from layer_laws import Law
from midpoint import prove_laws
from port_laws import measure
from readback import require
from strand_laws import broken_join


ROOT = Path(circuit.__file__).resolve().parents[4] / "lean/fourcolor-classical/MettapediaFourColor"
SITES = range(6)
COLOURS = range(4)
FRAMES = tuple(permutations(COLOURS))
RIM = [(i, (i+1) % 6) for i in SITES]
EDGES = RIM + [(6, i) for i in (0, 1, 5)] + [(7, i) for i in (1, 2, 3)] + [
    (8, i) for i in (3, 4, 5)] + [(6, 7), (6, 8), (7, 8)]


def table(module, name):
    text = (ROOT / f"{module}.lean").read_text()
    body = text.split(f"\ndef {name} :", 1)[1].split(":=", 1)[1].split("\n\n", 1)[0]
    return literal_eval(body.strip())


def canonical(row):
    seen = list(dict.fromkeys(row))
    return int("".join(str(1 + seen.index(c)) for c in row))


def word(n):
    return tuple(int(c)-1 for c in str(n))


NAMES = sorted({canonical(w) for w in product(COLOURS, repeat=6)
                if all(w[i] != w[j] for i, j in RIM)})


def requested(code):
    f = list(map(int, f"{code:09d}"))
    require(len(f) == 9 and all(f[i] != f[j] for i, j in RIM), "visible ring")
    for root in set(f):
        pending = {i for i in range(9) if f[i] == root}
        require(root in pending, "centre in fibre")
        reached = {root}
        for _ in range(8):
            for i, j in EDGES:
                if i in pending and j in pending and reached.intersection((i, j)):
                    reached.update((i, j))
        require(reached == pending, "connected fibre")
    # Edges within each branch are collapsed. All other contacts
    # require distinct colours, even when both ends are hidden.
    return {n for n in NAMES if any(
        all((v[i] == v[j]) == (f[i] == f[j]) for i, j in EDGES)
        for t in product(COLOURS, repeat=3) for v in [word(n) + t])}


def returns(n, digit, start, domain=NAMES):
    w, shift = word(n), digit-1
    require(shift in (1, 2, 3) and 0 <= start < len(w), "turn parameters")
    b = [v not in (0, shift) for v in w]
    turns = [i for i in range(len(w)) if b[i] != b[(i+1) % len(w)]]
    require(start in turns, "directed crossing")
    answers = set()
    for j in turns:
        if b[j] != b[start]:
            lo, hi = sorted((start, j))
            answers.add(canonical([v ^ shift if lo < k <= hi else v
                                   for k, v in enumerate(w)]))
    require(answers and answers.issubset(domain), "legal returns")
    return answers


def joins(tips):
    def fits(u, v):
        return any(all((u[i] != p[v[i]]) == (i in tips) for i in SITES) for p in FRAMES)
    return {(n, m) for n in NAMES for m in NAMES if fits(word(n), word(m))}


def clauses(twin):
    # Each input tree has 42 leaves. Its first 31 entries say whether
    # the corresponding canonical six-cycle colouring extends.
    require(NAMES == table("HexEarNames", "names") and len(NAMES) == 31, "canonical orbits")
    ask, turn, end = (("TwinEarAsk", "TwinEarAsk", "TwinEarClasp") if twin else
                      ("HexEarAsk", "HexEarMoves", "HexEarClasp"))
    replies, moves = table(ask, "requests"), table(turn, "questions")
    conclusion = table(end, "joins")
    for code, allowed in replies:
        require(set(allowed) == requested(code), "contraction answers")
    for n, d, i, allowed in moves:
        require(set(allowed) == returns(n, d, i), "exchange answers")
    require(set(conclusion) == joins({0, 3} if twin else {0}), "join relation")
    index = {n: 2+i for i, n in enumerate(NAMES)}
    for offset in (0, 42):
        for _, allowed in replies:
            yield [offset+index[n] for n in allowed]
        for n, _, _, allowed in moves:
            yield [-(offset+index[n]), *(offset+index[m] for m in allowed)]
    for n, m in conclusion:
        yield [-index[n], -42-index[m]]


class Interface(Law):
    def __init__(self, terms, twin):
        super().__init__(terms, "double" if twin else "single")
        require(len(terms.inputs) == 84, "independent input trees")
        self.finish([self.any(row) for row in clauses(twin)])
        self.missing = terms.neg(terms.conjoin([self.sym(t) for t in self.constraints[1:]]))


def inspect(raw, cases, capacity=84, generate=clauses):
    """Recover signed clauses directly from the serialized challenge."""
    end = 24 + 32*unpack_from("<Q", raw, 16)[0]
    root = unpack_from("<QQQ", raw, end)[2]
    definitions = {t: (op, x, y) for t, op, x, y in iter_unpack("<4Q", raw[24+32*22:end])}

    def split(t):
        op, a, b = definitions[t]
        require(op == AND, "conjunction")
        return a, b

    def neg(t):
        op, a, b = definitions[t]
        require(op == NOT and a == b, "negation")
        return a

    def literals(t, sign):
        op, x, y = definitions[t]
        if op == NOT:
            return literals(neg(t), -sign)
        if op == AND:
            require(sign == -1, "disjunction of literals")
            return literals(x, -1) + literals(y, -1)
        path = []
        while t not in (0, 1):
            op, x, y = definitions[t]
            require(x == y and op in (LEFT, RIGHT), "input projection")
            path.append(op == RIGHT)
            t = x
        left = (capacity+1)//2
        width, first = (capacity-left, 2+left) if t else (left, 2)
        for right in reversed(path):
            require(width > 1, "projection below leaf")
            half = (width+1)//2
            if right:
                first += half
                width -= half
            else:
                width = half
        require(width == 1, "complete input path")
        return [sign*first]

    def rows(t):
        if definitions[t][0] == AND:
            a, b = split(t)
            return rows(a) + rows(b)
        return [tuple(sorted(literals(t, 1)))]

    goals = (root,) if len(cases) == 1 else split(root)
    require(goals == tuple(c.goal for c in cases), "interface goals")
    for twin, g in enumerate(goals):
        require(Counter(rows(neg(g))) == Counter(tuple(sorted(r)) for r in generate(twin)),
                "all signed support clauses")


def main(um, bridge, dk, folder):
    prove_laws(um, bridge, dk, folder, 8, lambda t: [Interface(t, b) for b in (False, True)],
               inspect, lambda cases: cases[0].missing)
    measure(um, folder)
    broken_join(um, folder)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    for argument in ("micromath", "curriculum", "dk", "output"):
        parser.add_argument(argument, type=lambda s: Path(s).resolve())
    args = parser.parse_args()
    main(args.micromath, args.curriculum, args.dk, args.output)
