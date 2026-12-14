"""Finite check of necessary inequalities at a diagonal front.

Run python3 averaged_front.py with the standard library.
The front and its sources are those of the four-mark exterior test.
Coordinates are unbounded integers. Each atomic condition is a lower
bound on a signed spatial displacement or a sum of two such terms.
Deductions use only addition, integer division rounded up, and the
exhaustion of finite lists of possible sources.
"""

from itertools import combinations, combinations_with_replacement, product

AXES = range(3)
DIRECTIONS = [a for a in product((-1, 0, 1), repeat=3) if 1 <= sum(map(abs, a)) <= 2]
FORM = [(i, j, a) for i, j in combinations(range(4), 2) for a in DIRECTIONS]
ID = {value: k for k, value in enumerate(FORM)}


def atom(i, j, a):
    """The form a.(x_j - x_i) for the four face bases."""
    if i > j:
        return ID[j, i, tuple(-t for t in a)]
    return ID[i, j, tuple(a)]


def vec(i, s=1):
    return tuple(s * int(j == i) for j in AXES)


def plus(x, y):
    return tuple(a + b for a, b in zip(x, y))


def deductions(i, j, a):
    """Other summand, result, and divisor in an addition rule."""
    for k in set(range(4)) - {i, j}:
        yield atom(j, k, a), atom(i, k, a), 1
        yield atom(k, i, a), atom(k, j, a), 1
    for b in DIRECTIONS:
        c = plus(a, b)
        if c in DIRECTIONS:
            yield atom(i, j, b), atom(i, j, c), 1
        if 2 in map(abs, c) and 1 not in map(abs, c):
            yield atom(i, j, b), atom(i, j, [t // 2 for t in c]), 2


NEG = [atom(j, i, a) for i, j, a in FORM]
RULES = [list(deductions(*v)) for v in FORM]


def extend(bounds, conditions):
    """Return False only if the given bounds imply 0 >= 1."""
    stack = list(conditions)
    while stack:
        u, value = stack.pop()
        if bounds[u] is not None and bounds[u] >= value:
            continue
        if bounds[NEG[u]] is not None and bounds[NEG[u]] + value > 0:
            return False
        bounds[u] = value
        for v, w, d in RULES[u]:
            if bounds[v] is not None:
                low = (value + bounds[v] + d - 1) // d
                if bounds[w] is None or bounds[w] < low:
                    stack.append((w, low))
    return True


def refute(clauses, bounds):
    """Each clause offers a choice between conjunctions of bounds."""
    nodes = 1
    while True:
        work = []
        unit = []
        for clause in clauses:
            options = []
            for option in clause:
                if any(
                    bounds[NEG[u]] is not None and bounds[NEG[u]] > -c
                    for u, c in option
                ):
                    continue
                if all(bounds[u] is not None and bounds[u] >= c for u, c in option):
                    break
                options.append(option)
            else:
                if len(options) == 0:
                    return nodes
                if len(options) == 1:
                    unit.extend(options[0])
                else:
                    work.append(options)
        if not work and not unit:
            raise ValueError("unresolved branch")
        if not unit:
            break
        if not extend(bounds, unit):
            return nodes
        clauses = work
    work.sort(key=len)
    for option in work[0]:
        branch = bounds.copy()
        if extend(branch, option):
            nodes += refute(work[1:], branch)
    return nodes


# In the bottom plane there may be one marked square. The five
# representatives are its possible nonempty subsets of active edges.
H = [((0, 0, 0), 0), ((0, 0, 0), 1), ((0, 1, 0), 0), ((1, 0, 0), 1)]
ORIGIN = (0, 0, 0)


def conditions(subset, bottom, top):
    """Generate the ray and tip clauses of one geometric pattern.

    Each entry gives the face index, position relative to its base,
    axes spanned in the projection, and a lower bound on its height.
    The adjacent pair has a tip clause at each of its two loose ends.
    """
    items = [(0, x, (i,), 0) for j, (x, i) in enumerate(H) if subset & (1 << j)]
    start = int(bool(subset))
    first = len(items)
    for i in bottom:
        items.append((start, ORIGIN, (i,), 0))
        start += 1
    for i in top:
        items.append((start, ORIGIN, tuple(k for k in AXES if k != i), 1))
        start += 1
    assert start == 4
    for num, (q, x, f0, height) in enumerate(items):
        if height:
            continue
        (i,) = f0
        for k, s, b in product(set(AXES) - {i}, (1, -1), range(2)):
            l = 3 - i - k
            clause = []
            for alt, (r, y, f, h) in enumerate(items):
                if alt == num:
                    continue
                offset = s * (y[k] - x[k]) + int(k in f and s == 1) - h
                u = y[l] - x[l]
                # The three lower bounds are on p, p-u and p+u+n_l.
                # A parallel crossing may attain equality on both rays.
                a, c, d = (1 - h, 0, 0) if i in f else (1, 1 - b, b)
                parts = [
                    (vec(k, s), a - offset),
                    (plus(vec(k, s), vec(l, -1)), c - offset + u),
                    (plus(vec(k, s), vec(l)), d - offset - u - int(l in f)),
                ]
                if q == r:
                    if all(low <= 0 for v, low in parts):
                        break
                else:
                    clause.append([(atom(q, r, v), low) for v, low in parts])
            else:
                yield clause
    if subset == 3:
        for tip in [(1, 0, 0), (0, 1, 0)]:
            yield [
                [
                    (atom(0, r, vec(k, s)), s * tip[k] - int(s == 1 and k in f))
                    for k, s in product(AXES, (1, -1))
                ]
                for r, _, f, _ in items[first:]
            ]


def run():
    expected = {0: 111, 1: 56, 3: 56, 5: 56, 7: 56, 15: 56}
    for mask, patterns in expected.items():
        total = count = 0
        for k in range(1 if mask == 0 else 0, 5 if mask == 0 else 4):
            for bottom in combinations_with_replacement(AXES, k):
                for top in combinations_with_replacement(AXES, 4 - int(mask != 0) - k):
                    try:
                        cost = refute(
                            list(conditions(mask, bottom, top)), [None] * len(FORM)
                        )
                    except ValueError:
                        print("investigate", mask, bottom, top, flush=True)
                        raise
                    total += cost
                    count += 1
        assert count == patterns
        print("subset", mask, "patterns", count, "nodes", total, flush=True)


if __name__ == "__main__":
    run()
