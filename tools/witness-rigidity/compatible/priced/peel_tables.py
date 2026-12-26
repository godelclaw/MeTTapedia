"""Reconstruct the numerical inputs to the kernel proof of the upper bounds."""

from itertools import product
from pathlib import Path
import re

from petersen import left, right, supports
from spoke_tables import pack


def generators(words):
    result = []
    for step, offset, colours in [
        (1, 1, (0, 1, 2)),
        (1, 0, (1, 2, 0)),
        (1, 0, (1, 0, 2)),
        (-1, 3, (1, 0, 2)),
    ]:
        perm = []
        for word in words:
            moved = bytes(colours[word[(offset + step * i) % 5]] for i in range(5))
            perm.append(words.index(moved))
        assert sorted(perm) == list(range(30))
        result.append(perm)
    return result


def entries():
    row = generators(left)
    col = generators(right)
    distance = [0] + [30] * 29
    for _ in range(30):
        for j in range(1, 30):
            distance[j] = 1 + min(distance[g[j]] for g in col)
    assert max(distance) < 30
    for f, g in zip(row, col):
        for i, j in product(range(30), repeat=2):
            assert (j in supports[i]) == (g[j] in supports[f[i]])
    port = [[i for i in range(30) if j in supports[i]] for j in range(30)]
    assert port[0] == [17, 26, 27, 28]
    assert col[3][0] == 0 and [row[3][i] for i in port[0]] == port[0][::-1]
    return {
        "data": pack([k for i in range(30) for j in supports[i]
                      for k in port[j] if k != i], 30),
        "rowMaps": pack(sum(row, []), 30),
        "colMaps": pack(sum(col, []), 30),
        "distances": pack(distance, 30),
    }


if __name__ == "__main__":
    root = Path(__file__).resolve().parents[4]
    folder = root / "lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity"
    for key, value in entries().items():
        name = "PeelSpokes" if key == "data" else "PeelAlignment"
        text = (folder / (name + ".lean")).read_text(encoding="utf-8")
        match = re.search(rf"^def {key} : ℕ := (\d+)$", text, re.M)
        assert match and int(match.group(1)) == value
        print(name, key, "verified")
