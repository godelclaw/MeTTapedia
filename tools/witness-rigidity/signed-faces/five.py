"""Audit FourProfiles.lean and FiveProfiles.lean using exact rationals."""

from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
import sys

from pairs import BAD, symbol, value
from profiles import orbit

N = 5
AXES = range(N)


def generators(n=N):
    for i in range(n):
        yield [w + symbol(w, i) * 3**i for w in range(3**n)]
    for i in range(n - 1):
        yield [w + 2 * 3**i * (w // 3**i % 3 - w // 3**(i + 1) % 3)
               for w in range(3**n)]


def solve(row, n=N):
    """Solve simultaneously at all shifts. A free shift need not use the constant word."""
    signs = list(product((1, -1), repeat=n))
    m = len(row)
    mat = [[Q(value(w, x)) for w in row] + [Q((-1)**x.count(-1)), Q(1)] for x in signs]
    for i in range(m):
        j = next(j for j in range(i, len(mat)) if mat[j][i])
        mat[i], mat[j] = mat[j], mat[i]
        p = mat[i][i]
        mat[i] = [v / p for v in mat[i]]
        for j, r in enumerate(mat):
            if j != i and r[i]:
                mat[j] = [a - r[i]*b for a, b in zip(r, mat[i])]
    roots = {-r[-2]/r[-1] for r in mat[m:] if r[-1]}
    assert len(roots) <= 1 and not roots & BAD
    assert all(r[-1] or not r[-2] for r in mat[m:])
    shift = next(iter(roots), None)
    a = {w: r[-2] + (shift or 0)*r[-1] for w, r in zip(row, mat)}
    b = {w: (r[-1] if shift is None else Q(0)) for w, r in zip(row, mat)}
    assert all(a[w] and (not b[w] or -a[w]/b[w] in BAD) for w in row)
    for x in signs:
        assert sum(a[w]*value(w, x) for w in row) == (-1)**x.count(-1) + (shift or 0)
        assert sum(b[w]*value(w, x) for w in row) == int(shift is None)
    if n == 4:
        assert all(not b[z] for z in row if all(symbol(z, j) for j in range(n)))
    return shift, a


def pattern(row, c, a):
    supp = {w: frozenset(i for i in AXES if symbol(w, i)) for w in row}
    full = [w for w in row if len(supp[w]) == 5]
    low = [w for w in row if w not in full]
    assert len(full) == 8 and all(len(supp[w]) != 4 for w in low)
    assert any({symbol(w, j) for w in low} >= {-1, 1} for j in AXES)
    assert all(sum(symbol(w, j) for w in full) == 0 for j in AXES)
    if c:
        return
    assert all(sum(symbol(w, i)*symbol(w, j) for w in full) == 0
               for i, j in combinations(AXES, 2))
    assert all(len(supp[w]) <= 2 for w in low)
    assert sum(len(supp[w]) == 2 for w in low) == 4
    if 0 in row:
        return
    for z in low:
        y, = [w for w in low if w != z and supp[w] == supp[z]]
        assert all(symbol(z, j) == -symbol(y, j) for j in supp[z])
        if len(supp[z]) == 1:
            assert abs(a[z] - a[y]) == 1
        else:
            assert a[z] == a[y]
    assert any(len({a[z]*symbol(z, j) for z in full}) == 1 for j in AXES)


def audit(catalogue):
    rows = [tuple(map(int, line.split())) for line in catalogue]
    assert len(rows) == 1360 and rows == sorted(set(rows))
    assert all(len(r) == 14 and tuple(sorted(set(r))) == r
               and 0 <= r[0] <= r[-1] < 3**N for r in rows)
    todo, totals, gens = set(rows), Counter(), list(generators())
    while todo:
        r = min(todo)
        group = orbit(r, gens)
        assert group <= todo
        todo -= group
        shift, a = solve(r)
        pattern(r, shift, a)
        key = 'all' if shift is None else abs(shift)
        totals[key] += len(group)
        print(len(group), 'all' if shift is None else shift, *r)
    assert totals == {'all': 720, 5: 640}
    print('Labelled support counts by absolute shift', dict(totals))


def four(row, shift, a):
    """Match the two predicates Header and AtZero in FourProfiles.lean."""
    axes = range(4)
    supp = {w: frozenset(i for i in axes if symbol(w, i)) for w in row}
    full = [w for w in row if len(supp[w]) == 4]
    low = [w for w in row if w not in full]
    assert len(full) in (4, 8)
    for z in full:
        score = a[z]*len(full)
        for j in axes:
            score *= symbol(z, j)
        assert score == 1
    if len(full) == 8:
        assert low == [0]
        return
    assert sum({symbol(w, j) for w in low} >= {-1, 1} for j in axes) >= 2
    if shift:
        return
    assert all(sum(symbol(w, j) for w in full) == 0 for j in axes)
    assert all(len(supp[w]) != 3 for w in row)
    doubles = [w for w in low if len(supp[w]) == 2]
    assert len(doubles) >= 2
    for z in doubles:
        assert any(z != y and supp[y] == supp[z] and
                   (0 in row or a[y] == a[z])
                   for y in doubles)
    if 0 not in row:
        for x, y in combinations(low, 2):
            if supp[x] == supp[y] and len(supp[x]) == 1:
                assert abs(a[x] - a[y]) == 1


def audit_four(catalogue):
    rows = [tuple(map(int, line.split())) for line in catalogue]
    assert len(rows) == 690 and rows == sorted(set(rows))
    assert all(len(r) == 9 and tuple(sorted(set(r))) == r
               and 0 <= r[0] <= r[-1] < 81 for r in rows)
    # Solve all labelled sets as well as identifying the orbits.
    totals = Counter()
    for r in rows:
        c, a = solve(r, 4)
        four(r, c, a)
        totals['all' if c is None else abs(c)] += 1
    todo, gens = set(rows), list(generators(4))
    count = 0
    while todo:
        r = min(todo)
        group = orbit(r, gens)
        assert group <= todo
        todo -= group
        count += 1
        print(len(group), *r)
    assert count == 13
    print('Four-site labelled counts by absolute shift', dict(totals))


if __name__ == '__main__':
    with open(sys.argv[1]) as catalogue:
        (audit_four if '--four' in sys.argv[2:] else audit)(catalogue)
