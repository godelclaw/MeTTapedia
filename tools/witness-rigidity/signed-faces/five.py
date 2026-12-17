"""Audit FiveProfiles.lean on the five-site catalogue using exact rationals."""

from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
import sys

from pairs import BAD, symbol, value
from profiles import orbit

N = 5
AXES = range(N)
SIGNS = list(product((1, -1), repeat=N))


def generators():
    for i in AXES:
        yield [w + symbol(w, i) * 3**i for w in range(3**N)]
    for i in range(N - 1):
        yield [w + 2 * 3**i * (w // 3**i % 3 - w // 3**(i + 1) % 3)
               for w in range(3**N)]


def solve(row):
    """Solve simultaneously at all shifts. A free shift need not use the constant word."""
    m = len(row)
    mat = [[Q(value(w, x)) for w in row] + [Q((-1)**x.count(-1)), Q(1)] for x in SIGNS]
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
    for x in SIGNS:
        assert sum(a[w]*value(w, x) for w in row) == (-1)**x.count(-1) + (shift or 0)
        assert sum(b[w]*value(w, x) for w in row) == int(shift is None)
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


if __name__ == '__main__':
    with open(sys.argv[1]) as catalogue:
        audit(catalogue)
