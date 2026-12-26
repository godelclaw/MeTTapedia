"""Certificates for the Heawood order theorem. Run with assertions enabled."""

from math import gcd
from pathlib import Path
import csv
import re
from itertools import product

from other_cuts import H, proper, table

COLOURS = list(proper(14, H))
ORDER = [13, 5, 12, 6, 11, 4, 9, 8, 2, 10, 7, 3, 1, 0]
MID = sum(1 << v for v in ORDER[:7])
HERE = Path(__file__).resolve().parent
LEAN = HERE.parents[3] / "lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity"


def vertices(m):
    return [v for v in range(14) if m >> v & 1]


def plane(words, step=1):
    return sum(
        1 << (step * ((2 * v + c) * len(words) + i))
        for i, w in enumerate(words)
        for v, c in enumerate(w)
        if c < 2
    )


def tri(m):
    a = vertices(m)
    b = vertices(16383 ^ m)
    t = table(COLOURS, a, b)
    left = {x: set(s) for x, s in t.items()}
    w = []
    while left and len(w) < 105:
        x = min(left, key=lambda x: (len(left[x]), x))
        y = min(left[x])
        row = [0] * 14
        for v, c in zip(a + b, x + y):
            row[v] = c
        w.append(row)
        for z in list(left):
            left[z] -= t[x]
            if not left[z]:
                del left[z]
    w.reverse()
    assert len(w) == 105, (m, len(w))
    for i, x in enumerate(w):
        for j, y in enumerate(w[: i + 1]):
            z = [x[v] if v in a else y[v] for v in range(14)]
            assert all(z[u] != z[v] for u, v in H) == (i == j)
    return plane(w)


def triangles():
    with (HERE / "heawood.csv").open() as f:
        rows = list(csv.reader(f))[1:]
    return [
        (int(m), tri(int(m))) for m, k, _, r, _ in rows if int(k) == 7 and int(r) >= 105
    ]


FACTORS = [1] * 96 + [2] * 3 + [6] * 3 + [120, 360, 1080] + [0] * 27


def sides(m):
    return [bytes(c if m >> v & 1 else 2 for v, c in enumerate(w)) for w in COLOURS]


def half(m):
    a = vertices(m)
    return [
        bytes(w)
        for w in product(*[range(3) if v in a else [2] for v in range(14)])
        if all(w[i] != w[j] for i, j in H if i in a and j in a)
    ]


def short_sides():
    for k in range(15):
        if k == 7:
            continue
        vs = ORDER[:k] if k < 7 else ORDER[k:]
        mask = sum(1 << j for j in vs)
        words = half(mask)
        assert len(words) <= 96
        yield k, mask, len(words), plane(words)


def arrangement(A):
    from flint import fmpz_mat

    rows = A.tolist()
    H = A.hnf().tolist()
    js = [next(j for j, v in enumerate(r) if v) for r in H[:105]]
    js.extend(j for j in range(132) if j not in js)

    def columns():
        return fmpz_mat([[r[j] for j in js] for r in rows])

    for i in range(105):
        H = columns().hnf().tolist()
        _, j = min(
            (g, j)
            for j in range(i, 132)
            if (g := gcd(*(int(H[k][j]) for k in range(i, 105))))
        )
        js.insert(i, js.pop(j))
    H, U = columns().hnf(transform=True)
    assert abs(U.det()) == 1
    assert H == U * columns()
    for i, d in enumerate(FACTORS):
        assert H[i, i] == d and gcd(*map(int, H.tolist()[i])) == d
    return js, H, U


def exceptional():
    from flint import fmpz_mat

    x = list(dict.fromkeys(sides(MID)))
    y = sorted(set(sides(16383 ^ MID)))
    assert set(x) == set(half(MID)) and set(y) == set(half(16383 ^ MID))
    t = set(zip(sides(MID), sides(16383 ^ MID)))
    A = fmpz_mat([[int((u, v) in t) for v in y] for u in x])
    c, H, U = arrangement(A)
    r, G, V = arrangement(A.transpose())
    left = [x[i] for i in r]
    right = [y[j] for j in c]
    M = fmpz_mat([[int(A[i, j]) for j in c] for i in r])
    L = fmpz_mat([[int(row[j]) for j in r] for row in U.tolist()])
    assert L * M == H
    Z = fmpz_mat(
        [
            [int(v) // d for v in row] if d else [int(i == j) for j in range(132)]
            for i, (row, d) in enumerate(zip(G.tolist(), FACTORS))
        ]
    )
    Q = Z.inv(integer=True).transpose()
    D = Q * M
    for i, d in enumerate(FACTORS):
        assert Q[i, i] == 1 and not any(Q[i, j] for j in range(i + 1, 132))
        assert gcd(*map(int, D.tolist()[i])) == d
    return left, right, L, Q, M


def code(row):
    assert all(-2048 <= z < 2048 for z in row)
    return sum((2048 + int(z)) << (12 * i) for i, z in enumerate(row))


def certificates():
    left, right, L, Q, M = exceptional()
    D = M.snf()
    assert [int(D[i, i]) for i in range(132)] == FACTORS
    return {
        "leftPlane": [plane(left)],
        "rightPlane": [plane(right, 20)],
        "bias": [code([0] * 132)],
        "pivotRows": [code(row) for row in L.tolist()[:105]],
        "relationRows": [code(row) for row in Q.tolist()[96:]],
    }


def check(name, key, values):
    text = (LEAN / ("ColourCut" + name + ".lean")).read_text(encoding="utf-8")
    block = text.split(f"def {key} :", 1)[1].split("\n\n", 1)[0].split("\ndef ", 1)[0].split(":=", 1)[1]
    nums = [int(z, 0) for z in re.findall(r"0x[0-9a-f]+|[0-9]+", block)]
    assert nums == values, (name, key)
    print(name, key, len(nums), "packed integers verified")


def rank_mod(data, p):
    piv = {}
    for row in data:
        row = row.copy()
        while row:
            j = min(row)
            if j not in piv:
                inv = pow(row[j], -1, p)
                piv[j] = {k: v * inv % p for k, v in row.items()}
                break
            c = row[j]
            for k, v in piv[j].items():
                a = (row.get(k, 0) - c * v) % p
                if a:
                    row[k] = a
                else:
                    row.pop(k, None)
    return len(piv)


def controls():
    # Build the support afresh from pairs of proper assignments on
    # the two halves. These ranks do not use transformations or FLINT.
    lhs, rhs = half(MID), half(16383 ^ MID)
    assert len(lhs) == len(rhs) == 132
    cross = [
        (i, j) if MID >> i & 1 else (j, i) for i, j in H if (MID >> i ^ MID >> j) & 1
    ]
    data = [
        {k: 1 for k, y in enumerate(rhs) if all(x[i] != y[j] for i, j in cross)}
        for x in lhs
    ]
    assert sum(map(len, data)) == 2106
    fields = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31)
    ranks = [rank_mod(data, p) for p in fields]
    assert ranks == [96, 99, 102] + [105] * (len(fields) - 3)
    print("Independent modular ranks", dict(zip(fields, ranks)))
    # Erasing a word breaks projection coverage even though the
    # duplicated matrix rows can hide its removal in the rank.
    i, j = next((i, j) for i, r in enumerate(data) for j in range(i) if data[j] == r)
    assert lhs[i] != lhs[j] and data[i]
    assert not set(sides(MID)) <= set(lhs[:i] + lhs[i + 1 :])
    assert rank_mod(data[:i] + data[i + 1 :], 2) == 96
    # Trying just the crossing edges would accept the two different
    # constant assignments, which violate internal edges on both sides.
    halves = [
        [c if m >> i & 1 else 2 for i in range(14)]
        for c, m in enumerate((MID, 16383 ^ MID))
    ]
    assert all(halves[0][i] != halves[1][j] for i, j in cross)
    assert all(bytes(w) not in half(m) for w, m in zip(halves, (MID, 16383 ^ MID)))
    for m in (MID, 16383 ^ MID):
        assert any(m >> i & 1 and m >> j & 1 for i, j in H)


def main():
    controls()
    triples = triangles()
    check("Triangles", "masks", [m for m, x in triples])
    check("Triangles", "samples", [x for m, x in triples])
    cuts = list(short_sides())
    check("Order", "counts", [n for k, m, n, x in cuts])
    check("Order", "assignments", [x for k, m, n, x in cuts])
    for key, values in certificates().items():
        name = {"pivotRows": "Pivots", "relationRows": "Relations"}.get(key, "Middle")
        check(name, key, values)


if __name__ == "__main__":
    main()
