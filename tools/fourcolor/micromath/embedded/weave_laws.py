"""Finite base, repeated block and head of a two-proposal obstruction."""

from argparse import ArgumentParser
from functools import cache
from itertools import permutations
from pathlib import Path
from struct import iter_unpack, unpack_from

from circuit import AND, FALSE, LEFT, NOT, RIGHT, TRUE
from layer_laws import Law
from midpoint import prove_laws
from port_laws import measure
from readback import require
from strand_laws import broken_join
from weave_tube import BORDER, starts, trials, tube


def data():
    edges = {e for e in tube() if e[1] < 59}
    fields = starts(edges)
    return edges, [(tuple(fields[i][u] for u in range(59)),
                    tuple(s[fields[j][u]] for u in range(59)), relay)
                   for (i, j, s), relay in trials(fields, edges)]


def instance(edges, part):
    if part == "head":
        return 40, sorted(e for e in edges if e[1] < 40), list(range(40))
    tail = sorted((i-31, j-31) for i, j in edges if i >= 31)
    if part == "cap":
        return 28, tail, list(range(31, 59))
    mid = [(i, j) for i, j in tail if j < 18]
    back = [(i+18, j+18) if j < 9 else (j, i+18) for i, j in mid if i < 9]
    return 27, sorted(mid+back), [*range(31, 49), *range(31, 40)]


class Panel(Law):
    def __init__(self, terms, part, edges, cases):
        super().__init__(terms, part)
        require(len(cases) == 504 and len(terms.inputs) == 56, "input layout")
        n, links, at = instance(edges, part)
        owner = list(range(15, 15+n))
        cache = {}

        def split(bits, k=9):
            if bits == 0:
                return -1
            if bits == (1 << (1 << k)) - 1:
                return 1
            if (bits, k) not in cache:
                m = 1 << (k-1)
                a, b = split(bits & ((1 << m) - 1), k-1), split(bits >> m, k-1)
                cache[bits, k] = a if a == b else self.any(
                    [self.both(-(1+k), a), self.both(1+k, b)])
            return cache[bits, k]

        def flag(test):
            return split(sum(1 << i for i, row in enumerate(cases) if test(*row)))

        works = [flag(lambda p, q, rel: True)]

        def clash(test, i, j):
            return self.both(test, self.both(owner[i], -owner[j]))

        for i, j in links:
            for a, b in ((i, j), (j, i)):
                bit = flag(lambda p, q, rel: p[at[a]] == q[at[b]])
                if bit != -1:
                    works.append(-clash(bit, a, b))

        local = list(works)
        out = []
        relays = sorted(set().union(*(rel for p, q, rel in cases)))
        for i, j in relays:
            bit = flag(lambda p, q, rel: (i, j) in rel)
            if part != "head":
                out.append(clash(bit, i, j))
            if part != "cap":
                start = 31 if part == "head" else 18
                works.append(-clash(bit, i+start, j+start))

        if part == "head":
            works.append(self.any([self.xor(11, 13), self.xor(12, 14)]))
            for slot, arc in enumerate(BORDER):
                for i in arc:
                    bits = []
                    for bit in (0, 1):
                        l = flag(lambda p, q, rel: (p[i] >> bit) & 1)
                        r = flag(lambda p, q, rel: (q[i] >> bit) & 1)
                        choice = self.any([self.both(owner[i], l), self.both(-owner[i], r)])
                        bits.append(self.xor(choice, 11+slot*2+bit))
                    works.append(self.any(bits))
        else:
            works.append(self.any(out))
        self.finish(works)
        if part == "head":
            self.cut = terms.neg(terms.conjoin([self.sym(t) for t in local + works[-9:]]))


def build(terms):
    edges, cases = data()
    a, b, c = [Panel(terms, part, edges, cases) for part in ("cap", "block", "head")]
    c.broken = terms.conjoin([a.goal, b.goal, c.cut])
    return [a, b, c]


def readback(raw, panels):
    """Read the three formulae back, using local truth tables on their supports.

    A row packs 512 possible selector codes. Check every assignment to the
    remaining inputs of each conjunct, including all 512 patterns on A for
    the disjunction of relay violations.
    """
    top, count = unpack_from("<QQ", raw, 8)
    end = 24 + 32*count
    require(top + 4 == count and raw[:8] == b"MiMATH\0\4", "header")
    definitions = {}
    codes = {}
    for k, (t, op, x, y) in enumerate(iter_unpack("<4Q", raw[24+32*22:end]), 19):
        require(t == k and max(x, y) < t, "fresh")
        require(op == AND or (op in (NOT, LEFT, RIGHT) and x == y), "primitive")
        definitions[t] = op, x, y
        codes[op, x, y] = t
    yes, no, root = unpack_from("<QQQ", raw, end)
    require((yes, no) == (TRUE, FALSE), "roles")

    def leaves(t, n):
        if n == 1:
            return [t]
        op, l, r = definitions[t]
        require(op == AND, "conjunction")
        return leaves(l, n-n//2) + leaves(r, n//2)

    def inputs(t, n):
        if n == 1:
            return [t]
        return inputs(codes[LEFT, t, t], n-n//2) + inputs(codes[RIGHT, t, t], n//2)

    projections = {t: k for k, t in enumerate(inputs(0, 28) + inputs(1, 28))}
    lookup = {TRUE: (1 << 512)-1, FALSE: 0}
    for t, (op, x, y) in definitions.items():
        if t in projections:
            k = projections[t]
            if k < 9:
                lookup[t] = sum(1 << i for i in range(512) if i & (1 << k))
        elif op == AND and x in lookup and y in lookup:
            lookup[t] = lookup[x] & lookup[y]
        elif op == NOT and x in lookup:
            lookup[t] = lookup[TRUE] ^ lookup[x]

    def check(t, variables, reference):
        # Indices outside 0..503 already fail the separate domain test.
        trial = 1 << len(variables)
        unit = ((1 << (512*trial))-1) // lookup[TRUE]
        full = unit * lookup[TRUE]
        memo = {}
        for j, k in enumerate(variables):
            stride = 512 << j
            period = (1 << stride) + 1
            memo[k] = (full // period) << stride

        @cache
        def value(u):
            if u in lookup:
                return lookup[u] * unit
            if u in projections:
                return memo[projections[u]]
            op, x, y = definitions[u]
            if op == NOT:
                return full ^ value(x)
            require(op == AND, "unexpected wire")
            return value(x) & value(y)

        got = value(t)
        mask = (1 << 504)-1
        for n in range(trial):
            require(got & mask == reference(n), "semantic clause mismatch")
            got >>= 512
        value.cache_clear()

    graph = {e for e in tube() if 59 not in e and 60 not in e}
    colours = starts(graph)
    records = list(trials(colours, graph))
    require([key for key, rel in records] == [
        (a, b, s) for a in range(6) for b in range(a, 6)
        for s in permutations(range(4))], "selector coverage")

    def mask(test):
        return sum(1 << k for k, ((a, b, s), rel) in enumerate(records)
                   if test(colours[a], colours[b], s, rel))

    all_rows = (1 << len(records))-1
    relays = {e: mask(lambda a, b, s, r: e in r)
              for e in sorted(set().union(*(r for key, r in records)))}
    require(any(relays.values()), "head really needs the cap")
    for t, name in zip(leaves(root, 3), ("cap", "block", "head"), strict=True):
        op, bad, _ = definitions[t]
        require(op == NOT, "law polarity")
        if name == "head":
            coords = list(range(40))
        elif name == "cap":
            coords = list(range(31, 59))
        else:
            coords = [*range(31, 49), *range(31, 40)]
        checks = []
        for i, u in enumerate(coords):
            for j, v in enumerate(coords):
                if name == "block" and i < 9 and j >= 18:
                    continue  # The two A rows are separated by B.
                if i < j and (min(u, v), max(u, v)) in graph:
                    for l, r in ((i, j), (j, i)):
                        m = mask(lambda a, b, s, rel: a[coords[l]] == s[b[coords[r]]])
                        if m:
                            checks.append((l, r, m))
        local = len(checks)
        if name != "cap":
            off = 31 if name == "head" else 18
            checks.extend((i+off, j+off, m) for (i, j), m in relays.items())
        row = leaves(bad, len(checks) + (10 if name == "head" else 2))
        require(lookup[row[0]] == all_rows, "504 legal indices")
        for (i, j, m), v in zip(checks, row[1:1+len(checks)], strict=True):
            check(v, [13+i, 13+j], lambda n: all_rows ^ (m if n == 1 else 0))
        if name == "head":
            check(row[-9], range(9, 13), lambda n: all_rows if n % 4 != n//4 else 0)
            for k, u in enumerate((0, 1, 2, 3, 3, 4, 5, 0)):
                z = 9 if k < 4 else 11
                check(row[-8+k], [z, z+1, 13+u], lambda n: mask(
                    lambda a, b, s, rel: (a[u] if n >= 4 else s[b[u]]) != n % 4))
            stripped = row[:1+local] + row[-9:]
        else:
            def violation(n):
                result = 0
                for (i, j), flag in relays.items():
                    if ((n >> i) & 1) and not ((n >> j) & 1):
                        result |= flag
                return result
            check(row[-1], range(13, 22), violation)
    # The false challenge drops all relay assumptions at the head.
    cap, block, wrong = leaves(panels[-1].broken, 3)
    require([cap, block] == leaves(root, 3)[:2] and definitions[wrong][0] == NOT,
            "control scope")
    require(leaves(definitions[wrong][1], len(stripped)) == stripped, "control omission")


def main(um, bridge, dk, folder):
    prove_laws(um, bridge, dk, folder, 7, build, readback, lambda c: c[-1].broken)
    measure(um, folder)
    broken_join(um, folder)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    for argument in ("micromath", "curriculum", "dk", "output"):
        parser.add_argument(argument, type=lambda s: Path(s).resolve())
    args = parser.parse_args()
    main(args.micromath, args.curriculum, args.dk, args.output)
