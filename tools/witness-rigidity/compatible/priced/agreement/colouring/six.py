"""Reconstruct level-six counts from independent entries and check every face."""

from collections import Counter
from functools import lru_cache
from itertools import combinations, permutations, product
from math import factorial, gcd
from check import HERE, COLOURS, pairs, order, proper, standard, sub, admissible


def matrix(n, s):
    d = [[0] * n for _ in range(n)]
    for (i, j), v in zip(pairs(n), s):
        d[i][j] = d[j][i] = v
    return tuple(map(tuple, d))


def short(d):
    if not admissible(d):
        return False
    return len(d) < 4 or sorted(d[i][j] for i, j in pairs(4)) != [2, 3, 3, 3, 3, 3]


def task(d):
    # The four tests in the six-point score question restricted to one quadruple.
    if not all(d[i][k] <= d[i][j] + d[j][k] for i, j, k in product(range(4), repeat=3)):
        return False
    for i, j, k in product(range(4), repeat=3):
        sides = (d[i][j], d[j][k], d[i][k])
        if max(sides) < 4 and sum(sides) < 9 and sum(sides) % 2:
            return False
    for i, j, k, l in product(range(4), repeat=4):
        s = (d[i][j], d[j][k], d[k][l], d[i][l])
        if (
            max(s) < 4
            and sum(s) < 9
            and d[i][k] + d[j][l] > max(s[0] + s[2], s[1] + s[3])
        ):
            return False
        if d[i][j] == 2 and (d[i][k], d[i][l], d[j][k], d[j][l], d[k][l]) in (
            (2, 3, 2, 3, 4),
            (2, 3, 4, 3, 3),
            (3, 3, 3, 3, 3),
            (3, 3, 3, 4, 2),
        ):
            return False
    return True


@lru_cache(None)
def labelings(signatures):
    groups = [
        [i for i, t in enumerate(signatures) if t == s] for s in sorted(set(signatures))
    ]
    return tuple(
        sum(blocks, ()) for blocks in product(*(permutations(a) for a in groups))
    )


def ordered(d):
    options = labelings(tuple(tuple(sorted(row)) for row in d))
    return min((sub(d, p), p) for p in options)


def all_types():
    # Every entry is in 1..4. Check the entire language on up to four marks.
    ts = []
    for n in range(5):
        allowed = set()
        for s in product(range(1, 5), repeat=len(pairs(n))):
            d = matrix(n, s)
            ok = short(d)
            if n == 4:
                assert ok == task(d)
            if ok:
                allowed.add(d)
        ts.append(sorted({ordered(d)[0] for d in allowed}))
    # Every restriction to four marks must be admitted, even in a larger type.
    for n in (5, 6):
        types = set()
        vectors = 0
        triples = list(combinations(range(n - 1), 3))
        for d in ts[-1]:
            restrictions = []
            for i, j, k in triples:
                valid = {
                    (a[0][3], a[1][3], a[2][3])
                    for a in allowed
                    if (a[0][1], a[0][2], a[1][2]) == (d[i][j], d[i][k], d[j][k])
                }
                restrictions.append((i, j, k, valid))
            for x in product(range(1, 5), repeat=n - 1):
                if all((x[i], x[j], x[k]) in valid for i, j, k, valid in restrictions):
                    vectors += 1
                    h = tuple(r + (s,) for r, s in zip(d, x)) + (x + (0,),)
                    types.add(ordered(h)[0])
        ts.append(sorted(types))
        print("Marked", n, "admissible extensions", vectors, "types", len(types))
    return ts


@lru_cache(None)
def words(n):
    return [c for c in product(COLOURS, repeat=n) if c == standard(c)]


def classes(d):
    n = len(d)
    aut = [p for p in labelings(tuple(tuple(sorted(r)) for r in d)) if sub(d, p) == d]
    index = {}
    reps = []
    for c in words(n):
        if c in index or not proper(d, c):
            continue
        for p in aut:
            t = standard(order(c, p))
            assert index.setdefault(t, len(reps)) == len(reps)
        reps.append(c)
    return reps, index, len(aut)


def equations(d, index, known):
    n = len(d)
    for i in range(n):
        cut = tuple(j for j in range(n) if i != j)
        h = sub(d, cut)
        base, p = ordered(h)
        for c in words(n - 1):
            if not proper(h, c):
                continue
            columns = []
            for value in COLOURS:
                t = standard(c[:i] + (value,) + c[i:])
                if t in index:
                    columns.append(index[t])
            target = known[base][standard(order(c, p))]
            yield tuple(columns), target


def reduce_rows(eqs):
    # Each row has at most three terms before elimination.
    pivots = {}
    for cols, b in eqs:
        row = Counter(cols)
        while row:
            j = max(row)
            if j not in pivots:
                pivots[j] = row, b
                break
            other, target = pivots[j]
            x, y = row[j], other[j]
            t = gcd(x, y)
            x, y = x // t, y // t
            b = b * y - target * x
            row = {i: v * y for i, v in row.items()}
            for i, v in other.items():
                row[i] = row.get(i, 0) - v * x
                if row[i] == 0:
                    del row[i]
        else:
            assert b == 0
    return pivots


def fill(pivots, seeds, size):
    row = []
    for j in range(size):
        if j in pivots:
            terms, b = pivots[j]
            q, r = divmod(
                b - sum(x * row[i] for i, x in terms.items() if i != j), terms[j]
            )
            assert r == 0
        else:
            q = next(seeds)
        assert q >= 0
        row.append(q)
    return row


def score(d, c):
    # Diagonal entries of the cube. Both orientations of a triangle contribute.
    sums = [0] * len(d)

    def edge(i, j):
        return ((0, 0), (3, 3), (13, 101), (37, 173), (71, 239))[d[i][j]][c[i] == c[j]]

    for i, j, k in combinations(range(len(d)), 3):
        t = 2 * edge(i, j) * edge(j, k) * edge(k, i)
        sums[i] += t
        sums[j] += t
        sums[k] += t
    return sum(t * t for t in sums)


def verify(total, seeds):
    tables = {}
    known = {(): {(): total}}
    assert next(seeds) == total > 0
    for n, level in enumerate(all_types()):
        if not n:
            continue
        labelled = atoms = free = tests = 0
        seen = {}
        for d in level:
            reps, index, h = classes(d)
            labelled += factorial(n) // h
            atoms += len(reps)
            eqs = list(equations(d, index, known))
            pivots = reduce_rows(eqs)
            free += len(reps) - len(pivots)
            row = fill(pivots, seeds, len(reps))
            # Verification uses all original equations.
            for cols, target in eqs:
                assert sum(row[j] for j in cols) == target
                tests += 1
            counts = {c: row[i] for c, i in index.items()}
            assert (
                sum(v * (3 if len(set(c)) == 1 else 6) for c, v in counts.items())
                == total
            )
            if n < 6:
                known[d] = counts
            if n >= 5:
                for c, z in zip(reps, row):
                    key = score(d, c)
                    assert seen.setdefault(key, z) == z
        if n >= 5:
            tables[n] = seen
        print(
            n,
            "labels",
            labelled,
            "classes",
            atoms,
            "free",
            free,
            "tests",
            tests,
            "scores",
            len(seen),
        )
    assert next(seeds, None) is None

    return tables[6], tables[5]


def solution():
    """Return dictionaries T and U. Use zero outside the listed scores."""
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    seeds = map(int, (HERE / "six9.tsv").read_text(encoding="ascii").split())
    return verify(209537280, seeds)


if __name__ == "__main__":
    solution()
