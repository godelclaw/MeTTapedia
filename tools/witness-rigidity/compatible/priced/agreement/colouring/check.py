"""Exact level-five marginal certificates. Only Python's standard library is needed."""

from collections import Counter, deque
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, permutations, product
from pathlib import Path

HERE = Path(__file__).resolve().parent
COLOURS = range(3)
TOTAL = 27360


def lines(name):
    for line in (HERE / (name + ".tsv")).read_text(encoding="ascii").splitlines():
        yield line.split("\t")


def word(s):
    return () if s == "_" else tuple(map(int, s))


@lru_cache(None)
def pairs(n):
    return tuple(combinations(range(n), 2))


def matrix(s):
    a = word(s)
    (n,) = (i for i in range(1, 6) if len(pairs(i)) == len(a))
    d = [[0] * n for _ in range(n)]
    for (i, j), t in zip(pairs(n), a):
        d[i][j] = d[j][i] = t
    return tuple(map(tuple, d))


def sub(d, p):
    return tuple(tuple(d[i][j] for j in p) for i in p)


def order(c, p):
    return tuple(c[i] for i in p)


def proper(d, c):
    return all(d[i][j] != 1 or c[i] != c[j] for i, j in pairs(len(c)))


@lru_cache(None)
def standard(c):
    # Relabel colours in order of first use.
    seen = list(dict.fromkeys(c))
    return tuple(seen.index(x) for x in c)


def admissible(d):
    # The input is symmetric with zero diagonal by construction.
    n = len(d)
    if any(not (1 <= d[i][j] <= 4) for i, j in pairs(n)):
        return False
    for i, j, k in combinations(range(n), 3):
        a, b, c = sorted((d[i][j], d[i][k], d[j][k]))
        if a + b < c or a + b + c in (3, 5, 7):
            return False
    for x, y in pairs(n):
        short = [
            i for i in range(n) if i not in (x, y) and d[x][y] + d[x][i] + d[y][i] <= 8
        ]
        for u, v in combinations(short, 2):
            if d[x][y] + d[u][v] > max(d[x][u] + d[y][v], d[x][v] + d[y][u]):
                return False
    return True


def positive():
    levels = [[()], [((0,),)], [], [], [], []]
    counts = {(): {(): TOTAL}, ((0,),): {(i,): TOTAL // 3 for i in COLOURS}}
    for key, *weights in lines("level5"):
        d = matrix(key)
        n = len(d)
        assert 2 <= n <= 5 and admissible(d) and d not in counts
        levels[n].append(d)
        cs = list(product(COLOURS, repeat=n))
        ordered = [c for c in cs if c == standard(c) and proper(d, c)]
        assert len(ordered) == len(weights)
        data = dict(zip(ordered, map(int, weights)))
        row = {c: data.get(standard(c), 0) for c in cs}
        assert min(row.values()) >= 0 and sum(row.values()) == TOTAL
        assert all(w == 0 or proper(d, c) for c, w in row.items())
        counts[d] = row
    labelled = {}
    deletes = stabilizers = 0
    for n, level in enumerate(levels):
        for d in level:
            row = counts[d]
            for p in permutations(range(n)):
                h = sub(d, p)
                if h == d:
                    # Check all automorphisms, including colourings of zero mass.
                    assert all(row[order(c, p)] == w for c, w in row.items())
                    stabilizers += 1
                if h in labelled:
                    assert labelled[h][0] == d
                else:
                    labelled[h] = (d, p)
            for i in range(n):
                e = tuple(j for j in range(n) if j != i)
                base, p = labelled[sub(d, e)]
                projection = Counter()
                for c, w in row.items():
                    projection[order(c, e)] += w
                assert len(projection) == 3 ** (n - 1)
                for c, w in counts[base].items():
                    assert projection[order(c, p)] == w
                    deletes += 1
    # Induction on the number of labels. Reorder the first n points
    # to a representative, then try EVERY vector to the last point.
    attempts = accepted = 0
    for n, level in enumerate(levels[:-1]):
        for d in level:
            for x in product(range(1, 5), repeat=n):
                h = tuple(r + (a,) for r, a in zip(d, x)) + (x + (0,),)
                attempts += 1
                if admissible(h):
                    assert h in labelled
                    accepted += 1
    print("Mass", TOTAL, "types", list(map(len, levels)), "labelled", len(labelled))
    print(
        "Extensions",
        accepted,
        "of",
        attempts,
        "automorphisms",
        stabilizers,
        "scalar marginal identities",
        deletes,
    )


def distance(edges, u, v):
    seen = {u}
    todo = deque([(u, 0)])
    while todo:
        a, k = todo.popleft()
        if a == v:
            return k
        for edge in edges:
            if a in edge:
                for b in edge:
                    if b not in seen:
                        seen.add(b)
                        todo.append((b, k + 1))
    return float("inf")


def models(tag, limit):
    checked = {}
    for key, *words in lines("models" + tag):
        d = matrix(key)
        edges = {tuple(map(int, item.split("-"))) for item in words}
        assert len(edges) == len(words)
        for e in edges:
            i, j = e
            assert 0 <= i < j
            length = distance(edges - {e}, i, j)
            assert length == float("inf") if tag == "F" else length >= 7
        for i, j in pairs(len(d)):
            assert d[i][j] == min(limit, distance(edges, i, j))
        assert key not in checked
        checked[key] = d
    return checked


@lru_cache(None)
def orbit(d, c):
    # A variable is the probability of one specified colouring.
    return min((sub(d, p), standard(order(c, p))) for p in permutations(range(len(d))))


def negative(tag, limit, required):
    examples = models(tag, limit)
    lhs = Counter()
    used = set()
    equations = 0
    cost = Fraction()
    for key, site, small, coeff in lines("obstruction" + tag):
        d = examples[key]
        used.add(key)
        n = len(d)
        i = int(site)
        c = word(small)
        t = int(coeff)
        assert t and 0 <= i < n and n <= 5 and len(c) == n - 1
        e = tuple(j for j in range(n) if j != i)
        b = sub(d, e)
        if len(c) >= 2:
            # Number of colour names for this equality pattern.
            cost += Fraction(abs(t), 3 if len(set(c)) == 1 else 6)
        assert set(c) <= set(COLOURS) and proper(b, c)
        lhs[orbit(b, c)] -= t
        for colour in COLOURS:
            w = c[:i] + (colour,) + c[i:]
            if proper(d, w):
                lhs[orbit(d, w)] += t
        equations += 1
    assert used == set(examples)
    mass = lhs.pop(((), ()))
    assert mass == required and min(lhs.values()) >= 0
    print(
        tag,
        "models",
        len(used),
        "equations",
        equations,
        "positive constant",
        mass,
        "other positive terms",
        sum(x > 0 for x in lhs.values()),
        "variation at least",
        mass / cost,
    )


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions are needed.")
    positive()
    negative("F", 3, 1)
    negative("8", 4, 40)
