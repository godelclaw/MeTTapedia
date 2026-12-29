"""One destination within five changes, and no pointwise colour rule on any region."""

from argparse import ArgumentParser
from pathlib import Path
from struct import iter_unpack, unpack_from

from circuit import AND, FALSE, LEFT, NOT, RIGHT, TRUE
from layer_laws import Law
from midpoint import prove_laws
from port_laws import measure
from port_surface import sphere
from readback import require

OLD = tuple(map(int, "0120320332101210023022113103"))
CHANGE = {0: 3, 1: 0, 2: 1, 4: 1, 6: 2}
TARGET = tuple(CHANGE.get(i, c) for i, c in enumerate(OLD))
EDGES = (
    (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (1, 4),
    (1, 6), (1, 8), (1, 9), (2, 3), (2, 6), (2, 7), (3, 5),
    (3, 7), (3, 10), (4, 5), (4, 9), (4, 11), (5, 10), (5, 11),
    (6, 7), (6, 8), (6, 12), (7, 10), (7, 12), (7, 13), (8, 9),
    (8, 12), (8, 14), (8, 15), (8, 16), (8, 17), (9, 11), (9, 14),
    (9, 18), (10, 11), (10, 13), (10, 24), (11, 18), (11, 23), (11, 24),
    (12, 13), (12, 16), (13, 16), (13, 24), (13, 25), (14, 15), (14, 18),
    (14, 19), (14, 20), (15, 17), (15, 20), (15, 27), (16, 17), (16, 25),
    (17, 25), (17, 27), (18, 19), (18, 21), (18, 23), (19, 20), (19, 21),
    (19, 22), (20, 22), (20, 27), (21, 22), (21, 23), (21, 26), (22, 26),
    (22, 27), (23, 24), (23, 26), (24, 25), (24, 26), (25, 26), (25, 27),
    (26, 27),
)


def patch():
    sphere(28, EDGES)
    require([e for e in EDGES if OLD[e[0]] == OLD[e[1]]] == [(0, 3)], "one defect")
    adjacent = [set() for _ in OLD]
    for i, j in EDGES:
        adjacent[i].add(j)
        adjacent[j].add(i)
    seeds, middle, last = {0: 3, 6: 2}, 1, 0
    direct = {j for i, c in seeds.items() for j in adjacent[i] if OLD[j] == c}
    behind = {j for i in direct for j in adjacent[i] if OLD[j] == middle}
    demand = {j for i in behind for j in adjacent[i] if OLD[j] == last}
    require(demand == seeds.keys(), "all conflicts behind the requests handled")
    require(not any(i in direct and j in direct for i, j in EDGES), "targets separated")
    require(CHANGE == seeds | dict.fromkeys(direct, middle) | dict.fromkeys(behind, last),
            "three layers")
    require(all(TARGET[i] != TARGET[j] for i, j in EDGES), "new field")


class Field(Law):
    def __init__(self, terms, name):
        super().__init__(terms, name)

        def at(i):
            return 2 + 2*i, 3 + 2*i

        def same(i, const):
            x, y = at(i)
            return self.both(x if const & 1 else -x, y if const & 2 else -y)

        def differ(i, j):
            return self.any(map(self.xor, at(i), at(j)))

        proper = [differ(i, j) for i, j in EDGES]
        if name == "minimum":
            diff = [-same(i, old) for i, old in enumerate(OLD)]
            row = [1] + [-1] * 6
            for t in diff:
                for j in range(6, 0, -1):
                    row[j] = self.any([row[j], self.both(t, row[j-1])])
            fits = -self.any([-edge for edge in proper] + [row[6]])
            exact = -self.any(-same(i, val) for i, val in enumerate(TARGET))
            self.finish([self.any([fits, exact]), -self.both(fits, exact)])
        elif name == "function":
            choices = [self.any([same(i, c), -differ(i, 28+c)]) for i, c in enumerate(OLD)]
            self.finish(proper + choices)
        else:
            raise ValueError(name)


def inspect(raw, cases):
    """Recover the two assertions using the serialized terms, with 64 independent bits."""
    source = cases[0].terms.base
    end, size = unpack_from("<QQ", raw, 8)
    mark = 24 + 32*size
    require(raw[:8] == b"MiMATH\0\4" and raw[24:24+len(source)] == source, "foundation")
    require((end, size) == (size-4, size), "signature")
    truth, false, goal = unpack_from("<QQQ", raw, mark)
    require((truth, false) == (TRUE, FALSE), "roles")
    names = {}
    for k, (t, op, x, y) in enumerate(iter_unpack("<4Q", raw[24+len(source):mark]), 19):
        require(t == k and max(x, y) < t, "definition order")
        require(op == AND or (op in (LEFT, RIGHT, NOT) and x == y), "primitive")
        names[op, x, y] = t

    def position(k):
        count, root = 84, None
        while count > 1:
            half = (count+1)//2
            right = int(k >= half)
            root = right if root is None else names[LEFT+right, root, root]
            if right:
                k -= half
            count = count-half if right else half
        return root

    def read(w):
        return w if w > 0 else names[NOT, -w, -w]

    def meet(a, b):
        if a == TRUE or a == b:
            return b
        if b == TRUE:
            return a
        if a == -TRUE or b == -TRUE or a == -b:
            return -TRUE
        return names[AND, read(a), read(b)]

    def join(a, b):
        return -meet(-a, -b)

    def different(a, b):
        return meet(join(a, b), -meet(a, b))

    def unequal(i, j):
        x = different(position(2*i), position(2*j))
        y = different(position(2*i+1), position(2*j+1))
        return join(x, y)

    def test(i, c):
        return meet(*[position(2*i+t)*(1 if c & (1 << t) else -1) for t in (0, 1)])

    def tree(row):
        if len(row) == 1:
            return read(row[0])
        mid = (len(row)+1)//2
        return names[AND, tree(row[:mid]), tree(row[mid:])]

    def serial(row):
        a = TRUE
        for bit in row:
            a = meet(a, bit)
        return a

    require(len({position(i) for i in range(64)}) == 64, "distinct slots")
    edges = [unequal(i, j) for i, j in EDGES]
    uses = [join(test(i, c), -unequal(i, 28+c)) for i, c in enumerate(OLD)]
    uniform = -tree(edges + uses)

    memo = {}

    def atleast(k, t):
        if t == 0:
            return TRUE
        if k < t:
            return -TRUE
        if (k, t) not in memo:
            changes = -test(k-1, OLD[k-1])
            memo[k, t] = join(atleast(k-1, t), meet(changes, atleast(k-1, t-1)))
        return memo[k, t]

    target = serial([test(i, c) for i, c in enumerate(TARGET)])
    short = serial(edges + [-atleast(28, 6)])
    minimum = -read(different(short, target))
    require(goal == tree([minimum, uniform]), "minimum and uniform proposal")
    print("Decoded both claims with 56 field bits and eight proposal bits")


def certify(um, curriculum, dk, output):
    patch()
    prove_laws(um, curriculum, dk, output, 8,
               lambda terms: [Field(terms, name) for name in ("minimum", "function")],
               inspect, lambda row: row[0].bad)
    measure(um, output)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    for name in ("micromath", "curriculum", "dk", "output"):
        parser.add_argument(name, type=lambda s: Path(s).resolve())
    args = parser.parse_args()
    certify(args.micromath, args.curriculum, args.dk, args.output)
