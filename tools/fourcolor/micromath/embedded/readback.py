"""Audit the submitted .umd at formula level without the solver, gates file or generator."""

from functools import cache, reduce
from itertools import combinations
from struct import iter_unpack, unpack_from


def require(ok, what):
    if not ok:
        raise ValueError(what)


def check(base, blob, orders, policies):
    require(blob[:8] == base[:8] == b"MiMATH\0\4", "snapshot version")
    end, size = unpack_from("<QQ", blob, 8)
    require((end, size) == (size - 4, size) and size >= 22, "declaration count")
    mark = 24 + 32 * size
    require(blob[24 : 24 + 32 * 22] == base[24 : 24 + 32 * 22], "changed foundation")
    require(blob[mark + 24 :] == base[24 + 32 * 22 + 24 :], "changed metadata")
    truth, false, challenge = unpack_from("<QQQ", blob, mark)
    require((truth, false) == (8, 7), "changed roles")
    definitions = {}
    for expected, (out, op, x, y) in enumerate(iter_unpack("<4Q", blob[24 + 32 * 22 : mark]), 19):
        require(out == expected and x < out and y < out, "not a fresh definition")
        require(op == 3 or (op in (2, 5, 6) and x == y), "unexpected primitive")
        definitions[op, x, y] = out

    def symbol(i):
        return i if i > 0 else definitions[2, -i, -i]

    def meet(a, b):
        if a == -8 or b == -8 or a == -b:
            return -8
        if a == 8:
            return b
        if b == 8 or a == b:
            return a
        return definitions[3, symbol(a), symbol(b)]

    def union(a, b):
        return -meet(-a, -b)

    def exists(xs):
        return reduce(union, xs, -8)

    def tree(row):
        if len(row) == 1:
            return row[0]
        i = len(row) - len(row) // 2
        return definitions[3, tree(row[:i]), tree(row[i:])]

    def leaf(index, count):
        # Trace one projection path at a time in the two argument trees.
        current = None
        while count > 1:
            pivot = count - count // 2
            right = index >= pivot
            if current is None:
                current = int(right)
            else:
                current = definitions[5 + right, current, current]
            if right:
                index -= pivot
            count = count // 2 if right else pivot
        return current

    labels = [*combinations(range(18), 2), *combinations(range(18), 3)]
    inputs = {key: leaf(i, len(labels)) for i, key in enumerate(labels)}
    require(len(set(inputs.values())) == 969, "input alias")

    def get(*items):
        return inputs[tuple(sorted(items))]

    def count(row, lo, hi):
        @cache
        def at_least(i, k):
            if k == 0:
                return 8
            if k > i:
                return -8
            return union(at_least(i - 1, k), meet(row[i - 1], at_least(i - 1, k - 1)))

        clauses.extend((at_least(len(row), lo), -at_least(len(row), hi + 1)))
        return at_least(len(row), hi)

    def fail(seed, mask):
        prefix, errors = [], []
        for j in vertices:
            used = [exists(meet(get(i, j), prefix[i][c]) for i in range(j)) for c in range(4)]
            if j < 6:
                here = [8 if c == int(seed[j]) else -8 for c in range(4)]
            else:
                order = [3, 2, 1, 0] if mask & (1 << ((j - 6) % 5)) else [0, 1, 2, 3]
                here = [
                    meet(reduce(meet, (used[b] for b in order[: order.index(c)]), 8), -used[c])
                    for c in range(4)
                ]
            prefix.append(here)
            errors += [-exists(here)] + list(map(meet, here, used))
        return exists(errors)

    roots = []
    for n in orders:
        vertices = range(n)
        clauses = [get(0, j, k) for j, k in ((1, 2), (2, 3), (3, 4), (4, 5), (5, 1))]
        degrees = [count([get(i, j) for j in vertices if j != i], 5, 6) for i in vertices]
        clauses.append(-degrees[0])
        count(degrees, n - 12, n - 12)
        previous = {k: [] for k in range(6, n)}
        for i, j in combinations(vertices, 2):
            edge = get(i, j)
            count([get(i, j, k) for k in vertices if k not in (i, j)] + [-edge] * 2, 2, 2)
            for k in range(max(j + 1, 6), n) if i else ():
                face = get(i, j, k)
                if k > 6:
                    clauses.append(union(-face, exists(previous[k - 1])))
                previous[k].append(face)
        clauses.extend(exists(xs) for xs in previous.values())
        clauses.extend(fail(seed, mask) for seed, mask in policies)
        roots.append(symbol(-tree(list(map(symbol, clauses)))))
    require(challenge == tree(roots), "wrong challenge")
    return roots
