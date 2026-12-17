"""Independently solve the six-site orbits over Q and test every gluing."""

from collections import Counter
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
import sys

if not __debug__:
    raise RuntimeError("Run without -O so catalogue checks are enabled.")

BAD = {-3, -1, 1, 3}
N = 6


def symbol(w, i):
    return (0, 1, -1)[w // 3**i % 3]


def action():
    """Generators as (permutation of words, sign of parity)."""
    words = range(3**N)
    for i in range(N):
        yield [w + symbol(w, i) * 3**i for w in words], -1
    for i in range(N - 1):
        yield [w + 2 * 3**i * (w // 3**i % 3 - w // 3 ** (i + 1) % 3) for w in words], 1


def value(w, x):
    t = 1
    for i, b in enumerate(x):
        t *= 1 + b * symbol(w, i)
    return t


def solve(row):
    """Solve A lambda = chi + c on the sign cube. Return c (or None), lambda."""
    m = len(row)
    mat = []
    for x in product((1, -1), repeat=N):
        parity = (-1) ** x.count(-1)
        mat.append([Q(value(w, x)) for w in row] + [Q(parity), Q(1)])
    for i in range(m):
        j = next(j for j in range(i, len(mat)) if mat[j][i])
        mat[i], mat[j] = mat[j], mat[i]
        p = mat[i][i]
        mat[i] = [v / p for v in mat[i]]
        for j, r in enumerate(mat):
            if j != i and r[i]:
                mat[j] = [a - r[i] * b for a, b in zip(r, mat[i])]
    c = None
    for r in mat[m:]:
        a, b = r[-2:]
        if b:
            assert c is None or c == -a / b
            c = -a / b
        else:
            assert not a
    assert c not in BAD
    ans = tuple(
        (r[-2], r[-1]) if c is None else (r[-2] + c * r[-1], Q(0)) for r in mat[:m]
    )
    assert all(a or b for a, b in ans)
    assert (c is None) == (0 in row)
    for w, (a, b) in zip(row, ans):
        assert b == int(w == 0)
        if b:
            assert -a / b in BAD
        assert (16 * a).denominator == 1
    for x in product((1, -1), repeat=N):
        lhs = [sum(v[j] * value(w, x) for w, v in zip(row, ans)) for j in (0, 1)]
        assert lhs == [(-1) ** x.count(-1) + (c or 0), int(c is None)]
    return c, ans


def orbits(catalogue):
    gens = list(action())
    remaining = set(catalogue)
    reps, solved = [], {}
    for row in sorted(catalogue):
        if row not in remaining:
            continue
        remaining.remove(row)
        reps.append(row)
        c, ab = solve(row)
        todo = [(row, c, ab)]
        before = len(remaining) + 1
        while todo:
            s, shift, v = todo.pop()
            solved[s] = shift, v
            for perm, sign in gens:
                w = tuple(sorted(perm[i] for i in s))
                if w not in remaining:
                    assert w in catalogue
                    continue
                remaining.remove(w)
                new = {perm[i]: (sign * a, b) for i, (a, b) in zip(s, v)}
                target = None if shift is None else sign * shift
                todo.append((w, target, tuple(new[i] for i in w)))
        print(
            "orbit", before - len(remaining), "shift", str(c), "row", *row, flush=True
        )
    assert solved.keys() == catalogue
    assert len(reps) == 50
    assert Counter(c for c, _ in solved.values()) == {
        None: 52320,
        5: 187560,
        -5: 187560,
        7: 80640,
        -7: 80640,
        9: 5760,
        -9: 5760,
    }
    return reps, solved


def matches(u, v, a, b, *, zero=False):
    """Max number of common terms with compatible coefficients over legal shifts."""
    h = -a - b
    ca, x = u
    cb, y = v
    forced = {0} if zero else set()
    for c, d in ((ca, a), (cb, b)):
        if c is not None:
            if not d:
                if c:
                    return -1
            else:
                forced.add(-c / d)
    if len(forced) > 1 or forced & BAD:
        return -1
    same = 0
    roots = Counter()
    # Solve f + g*c = 0 for each common projected word. The same c
    # must work simultaneously on all eleven shared projections.
    for w in x.keys() & y.keys():
        p, q = x[w]
        r, s = y[w]
        f = (h - b) * p - (h - a) * r
        g = -(h - b) * a * q + (h - a) * b * s
        if not g:
            same += int(not f)
        else:
            t = -f / g
            if t not in BAD and (not forced or t in forced):
                roots[t] += 1
    return same + max(roots.values(), default=0)


def test(path):
    rows = [
        tuple(map(int, line.split())) for line in Path(path).read_text().splitlines()
    ]
    assert len(set(rows)) == len(rows) == 600240
    assert all(
        len(s) == 23 and tuple(sorted(set(s))) == s and 0 <= s[0] <= s[-1] < 729
        for s in rows
    )
    reps, solved = orbits(set(rows))
    print(
        "number of orbits", len(reps), "shifts", Counter(c for c, _ in solved.values())
    )
    masks = {s: sum(1 << w for w in s) for s in rows}
    pairs = Counter()
    parity = Counter()
    # Normalize only the left support. Negative site flips can negate c.
    for u in reps:
        cu, x = solved[u]
        left = cu, dict(zip(u, x))
        for v in rows:
            if (masks[u] & masks[v]).bit_count() < 11:
                continue
            cv, y = solved[v]
            right = cv, dict(zip(v, y))
            for a, b in [(-1, 1), (-1, 0)]:
                t = matches(left, right, a, b)
                pairs[a, b, t] += 1
                if cu is None and cv is None:
                    parity[a, b, matches(left, right, a, b, zero=True)] += 1
                if t >= 11:
                    raise ValueError((a, b, t, u, v))
    print("ordered tests with intersection >= 11", sum(pairs.values()))
    print("histogram", sorted(pairs.items()))
    print("zero shift only", sorted(parity.items()))
    # A negative score means incompatible shifts.
    assert sum(pairs.values()) == 262518
    assert sum(parity.values()) == 9272
    for counts in (pairs, parity):
        print(
            "maxima for (-1, 1) and (-1, 0)",
            [max(t for a, b, t in counts if b == target) for target in (1, 0)],
        )


if __name__ == "__main__":
    test(sys.argv[1])
