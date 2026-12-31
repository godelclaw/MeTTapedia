"""Two opposite requests for two pentagon pairs with outside tips.

A support is a nonempty collection of boundary words avoiding all
fillings. A request at gap 0 or 4 leaves its partner to the exterior.
For every possible partner one of the two single-pair exchanges suffices.
Compare keeping the anchor labels with quotienting by the half-turn and
palette relabelling.
"""

from argparse import ArgumentParser
from functools import cache
from itertools import permutations, product
from pathlib import Path
from struct import iter_unpack, unpack_from
import sys

from circuit import AND, LEFT, NOT, RIGHT
from layer_laws import Law
from midpoint import prove_laws
from port_laws import measure
from readback import require

COLOURS = range(4)
SITES = range(8)
PASSES = ((4, 2), (0, 3), (4, 1), (0, 2), (4, 3), (0, 1))


@cache
def arm(path):
    """Hub colours supported by the triangle on one arm."""
    a, b, c, d, e = path
    return {h for h in COLOURS if h not in (a, e)
            and any(x not in (a, b, h) and y not in (d, e, h) and t not in (b, c, d)
                    for x, y, t in permutations(COLOURS, 3))}


def fills(w):
    return bool(arm(w[:5]) & arm(w[4:]+w[:1]))


def index(w, fold):
    if not fold:
        return w

    def anchor(v):
        order = list(dict.fromkeys((v[0], v[7], *v)))
        return tuple(order.index(c) for c in v)

    return min(anchor(w), anchor(w[4:]+w[:4]))


def anchored():
    for path in product(COLOURS, repeat=6):
        w = (0, *path, 1)
        if all(w[i] != w[i-1] for i in SITES):
            yield w


def options(w, i, shift):
    for j in SITES:
        if i == j or w[j] ^ w[(j+1) % 8] == shift:
            continue
        row = []
        for use in ((0, shift), tuple(c for c in (1, 2, 3) if c != shift)):
            # Use the shore that preserves 0 and 1 at the two anchors.
            flip = j == 7 and 1 in use
            y = tuple(c ^ shift if c in use and (min(i, j) < k <= max(i, j)) != flip else c
                      for k, c in enumerate(w))
            require(y[0] == 0 and y[7] == 1, "fixed anchor")
            row.append(y)
        yield row


def strategy(fold):
    words = [w for w in anchored() if not fills(w)]
    bad = sorted({index(w, fold) for w in words})
    todo = set(bad)
    rules = {}
    progress = []
    for i, shift in PASSES * 5:
        for w in words:
            source = index(w, fold)
            if source not in todo or w[i] ^ w[i+1] == shift:
                continue
            targets = set()
            for row in options(w, i, shift):
                if any(map(fills, row)):
                    continue
                choices = {index(y, fold) for y in row} - todo
                if not choices:
                    break
                targets.add(min(choices))
            else:
                if source not in rules or len(targets) < len(rules[source]):
                    rules[source] = sorted(targets)
        todo.difference_update(rules)
        progress.append(len(todo))
    require(not todo, "both arms deliver")
    print("unresolved after each pass", progress[5::6])
    return bad, rules


class Support(Law):
    def __init__(self, terms, fold):
        super().__init__(terms, "support")
        self.fold = fold
        bad, rules = strategy(fold)
        ids = {w: i for i, w in enumerate(bad, 2)}
        laws = [self.any(ids.values())]
        for w in bad:
            laws.append(self.any([-ids[w], *(ids[v] for v in rules[w])]))
        self.finish(laws)
        self.control = terms.neg(terms.conjoin([self.sym(k) for k in laws[:1]+laws[2:]]))


def clauses(raw, width, goal):
    """Read the actual challenge as clauses on the original input leaves."""
    end = 24 + 32*unpack_from("<Q", raw, 16)[0]
    nodes = {t: (op, x, y) for t, op, x, y in iter_unpack("<4Q", raw[24 + 32*22:end])}
    children = {(op, x): t for t, (op, x, y) in nodes.items() if op in (LEFT, RIGHT) and x == y}
    leaves = {}

    def walk(t, n):
        if n == 1:
            leaves[t] = 1+len(leaves)
        else:
            walk(children[LEFT, t], (n+1)//2)
            walk(children[RIGHT, t], n//2)

    walk(0, (width+1)//2)
    walk(1, width//2)
    require(len(leaves) == width, "distinct support bits")

    def meet(t):
        op, x, y = nodes[t]
        if op == AND:
            yield from meet(x)
            yield from meet(y)
        else:
            yield t

    def neg(t):
        op, x, y = nodes[t]
        require(op == NOT and x == y, "negation")
        return x

    def lit(t):
        return -leaves[t] if t in leaves else leaves[neg(t)]

    if goal is None:
        goal = unpack_from("<3Q", raw, end)[2]
    return [[lit(y) for y in meet(neg(x))] for x in meet(neg(goal))]


# The independent reading below uses the full interior adjacency, actual
# transpositions and all palette permutations preserving the two anchors.
@cache
def direct(w):
    contacts = ((0, 4), (0, 1), (3, 4), (4, 5), (7, 0), (1, 2, 3), (5, 6, 7))
    prior = ((), (0,), (0, 1), (0,), (0, 3), (1, 2), (3, 4))

    def visit(prefix):
        i = len(prefix)
        return i == 7 or any(visit(prefix+(c,)) for c in COLOURS
                             if all(w[k] != c for k in contacts[i])
                             and all(prefix[k] != c for k in prior[i]))

    return visit(())


@cache
def key(w, fold):
    if not fold:
        return w
    return min(tuple(p[v] for v in u) for u in (w, w[4:]+w[:4]) for p in permutations(COLOURS)
               if p[u[0]] == 0 and p[u[7]] == 1)


def covers(w, i, partition, allowed, fold):
    turns = [k for k in SITES if (w[k] in partition[0]) != (w[(k+1) % 8] in partition[0])]
    if i not in turns or len(turns) < 2:
        return False
    for j in turns:
        if j == i:
            continue
        inside = set()
        k = i
        while k != j:
            k = (k+1) % 8
            inside.add(k)
        if 0 in inside:
            inside = set(SITES)-inside
        for a, b in partition:
            region = inside
            if 7 in inside and 1 in (a, b):
                region = set(SITES)-inside
            swap = {a: b, b: a}
            v = tuple(swap.get(c, c) if t in region else c for t, c in enumerate(w))
            require(v[0] == 0 and v[7] == 1, "transposition anchors")
            if direct(v) or key(v, fold) in allowed:
                break
        else:
            return False
    return True


def inspect(raw, cases):
    case, = cases
    fold = case.fold
    proper = [w for w in product(COLOURS, repeat=8)
              if w[0] == 0 and w[7] == 1 and all(w[i] != w[(i+1) % 8] for i in SITES)]
    require(len(proper) == 547 and all(fills(w) == direct(w) for w in proper), "joint filling")
    bad = [w for w in proper if not direct(w)]
    names = sorted({key(w, fold) for w in bad})
    require(len(bad) == 325 and len(names) == (90 if fold else 325), "support domain")
    width = 120 if fold else 364
    nonempty, *rows = clauses(raw, width, None)
    require(nonempty == list(range(1, len(names)+1)) and len(rows) == len(names), "nonempty")
    require(clauses(raw, width, case.control) == [nonempty, *rows[1:]], "omitted implication")
    targets = {}
    for j, (head, *hits) in enumerate(rows):
        require(head == -j-1 and all(0 < t <= len(names) for t in hits), "implication")
        targets[names[j]] = {names[t-1] for t in hits}
    splits = (((0, 1), (2, 3)), ((0, 2), (1, 3)), ((0, 3), (1, 2)))
    for w in bad:
        require(any(covers(w, i, s, targets[key(w, fold)], fold)
                    for i in (0, 4) for s in splits), "every partner has a single-pair reply")


def main(um, bridge, dk, folder):
    sys.path.insert(0, str(bridge))
    for fold in (False, True):
        dest = folder / ("shared" if fold else "direct")
        prove_laws(um, bridge, dk, dest, 9 if fold else 13,
                   lambda t: [Support(t, fold)], inspect, lambda cases: cases[0].control)
        measure(um, dest)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    for argument in ("micromath", "curriculum", "dk", "output"):
        parser.add_argument(argument, type=lambda s: Path(s).resolve())
    args = parser.parse_args()
    main(args.micromath, args.curriculum, args.dk, args.output)
