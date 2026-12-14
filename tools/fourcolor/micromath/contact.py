"""Read the same 16-vertex rotation and test the ordered pair law."""

from itertools import combinations
import json
from pathlib import Path


def edges():
    src = Path(__file__).resolve().parents[3] / "lean/fourcolor-classical/MettapediaFourColor"
    text = (src / "SixteenContact.lean").read_text()
    rows, _ = json.JSONDecoder().raw_decode(text.split("def star :", 1)[1].split("!", 1)[1])
    vertices = set(range(16))
    darts = {(i, j) for i, row in enumerate(rows) for j in row}
    if (len(rows) != len(vertices) or len(darts) != 84 or
            any(set(row) - vertices or i in row or len(set(row)) != len(row)
                or len(row) not in (5, 6) for i, row in enumerate(rows)) or
            any((j, i) not in darts for i, j in darts)):
        raise ValueError("invalid adjacency")
    seen = {0}
    for _ in vertices:
        seen.update(j for i, j in darts if i in seen)
    sixes = {i for i in vertices if len(rows[i]) == 6}
    if seen != vertices or sixes != {1, 5, 10, 14} or any(not sixes.intersection(r) for r in rows):
        raise ValueError("failed connectedness or contact check")
    for start in darts:
        i, j = start
        for _ in range(3):
            i, j = j, rows[j][(rows[j].index(i) + 1) % len(rows[j])]
        if (i, j) != start:
            raise ValueError("nontriangular face")
    return sorted((i, j) for i, j in darts if i < j)


MODELS = {
    "contact_reverse": ((1, 0), "2030313212120103"),
    "contact_disjoint": ((2, 3), "2030312121203031"),
}


def challenge(folder, name):
    def var(i, c):
        return 1 + 4*i + c

    clauses = []
    for i in range(16):
        slots = [var(i, c) for c in range(4)]
        clauses.append(slots)
        clauses.extend([-a, -b] for a, b in combinations(slots, 2))
    for i, j in edges():
        clauses.extend([-var(i, c), -var(j, c)] for c in range(4))
    clauses.extend([[var(1, 0)], [var(5, 1)]])
    if name == "contact_forbidden":
        # Any violation after naming the first ordered edge 01.
        clauses.extend([-var(10, a), -var(14, b)] for a, b in ((1, 0), (2, 3), (3, 2)))
    else:
        (a, b), word = MODELS[name]
        clauses.extend([[var(10, a)], [var(14, b)]])
        chosen = {var(i, int(c)) for i, c in enumerate(word)}
        signed = [v if v in chosen else -v for v in range(1, 65)]
        if not all(set(row).intersection(signed) for row in clauses):
            raise ValueError("the proposed contact colouring failed")
        (folder / "words.model").write_text(
            "s SATISFIABLE\nv " + " ".join(map(str, signed)) + " 0\n")
    (folder / "input.cnf").write_text(
        f"p cnf 64 {len(clauses)}\n" +
        "".join(" ".join(map(str, row)) + " 0\n" for row in clauses))
