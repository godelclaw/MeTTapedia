"""Cross-check cuts.csv by generating the two half-colourings separately.

Optional dependency python-flint. Run without -O in the data directory.
Only graph definitions are shared with cut_spectra.py.
"""

from csv import DictReader
from itertools import product, combinations
from flint import fmpz_mat, nmod_mat
from cut_spectra import GRAPHS


def half(side, edges):
    indices = [
        (side.index(x), side.index(y)) for x, y in edges if x in side and y in side
    ]
    for v in product(range(3), repeat=len(side)):
        if all(v[i] != v[j] for i, j in indices):
            yield v


def check(row):
    name = row["graph"]
    n, edges = GRAPHS[name]
    A = tuple(map(int, row["A"].split()))
    B = tuple(map(int, row["B"].split()))
    assert B == tuple(v for v in range(n) if v not in A)
    L = list(half(A, edges))
    R = list(half(B, edges))
    cut = [
        (i, j)
        for i, x in enumerate(A)
        for j, y in enumerate(B)
        if (x, y) in edges or (y, x) in edges
    ]
    assert [f"{A[i]}-{B[j]}" for i, j in cut] == row["cross_edges"].split()
    assert len(cut) == int(row["cut_size"])
    assert len(set(i for i, j in cut)) == int(row["boundary_A"])
    assert len(set(j for i, j in cut)) == int(row["boundary_B"])
    assert len(L) < 3 ** len(A) and len(R) < 3 ** len(B)
    # Invalid half-colourings are all zero. Keep one zero row and column.
    masks = {
        (j, c): sum(1 << k for k, y in enumerate(R) if y[j] != c)
        for j in range(len(B))
        for c in range(3)
    }
    rs = []
    for x in L:
        r = (1 << len(R)) - 1
        for i, j in cut:
            r &= masks[j, x[i]]
        rs.append(r)
    assert len(set(rs) | {0}) == int(row["messages_A"])
    cols = [tuple((r >> j) & 1 for r in rs) for j in range(len(R))]
    assert len(set(cols) | {(0,) * len(rs)}) == int(row["messages_B"])
    m = [list(x) for x in zip(*(y for y in cols if any(y))) if any(x)]
    z = fmpz_mat(m)
    assert z.rank() == int(row["rank_Q"])
    for p in (2, 3, 5):
        assert nmod_mat(m, p).rank() == int(row[f"rank_F{p}"])
    s = z.snf()
    vals = [int(s[i, i]) for i in range(min(s.nrows(), s.ncols())) if s[i, i]]
    assert vals == (
        [1] * int(row["units"])
        + list(map(int, row["nonunit_invariant_factors"].split()))
    )
    return name, A


expected = {
    (name, (0,) + side)
    for name, (n, _) in GRAPHS.items()
    for side in combinations(range(1, n), n // 2 - 1)
}
with open("cuts.csv") as f:
    for row in DictReader(f):
        expected.remove(check(row))
assert not expected
print(
    "Verified 1,050 cuts, both message alphabets, four ranks and all invariant factors."
)
