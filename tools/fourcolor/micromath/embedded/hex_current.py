"""Check the two weight identities for an arbitrary run of hexagons.

Work in the rational solution space of necessary equations, after
eliminating impossible words. Every check acts on entire linear forms.
A counter in this file stores signed coefficients, not populations.
"""

from collections import Counter
from itertools import product
import json
from pathlib import Path
from runpy import run_path
from types import SimpleNamespace


w = SimpleNamespace(**run_path(str(Path(__file__).with_name("hex_population.py"))))
r = w.r

# The three interior vertices come first, followed by rim sites 0 through 8.
# Each interior edge is stored with its larger index first.
ORDER = ((1, 0), (2, 0), (2, 1), (1, 11), (2, 11), (2, 5), (2, 3), (2, 4), (0, 8))


def read_tile():
    package = Path(__file__).resolve().parents[4] / "lean/fourcolor-classical/MettapediaFourColor"
    source = (package / "LocalPortRollingTile.lean").read_text(encoding="utf-8")
    field = source.split("abbrev tile : Plate where\n")[1].split("  positive :=")[0]
    assert field.startswith("  n := 3\n  k := 9\n")
    rows = json.loads(field.split("row := !")[1])
    assert len(rows) == 3
    for row, links in zip(rows, r.chart("666")):
        assert len(row) == len(links) and set(row) == links
    assert set(ORDER) <= set(r.attachments("666", range(3)))


def send(forms, recipe):
    """Include every filling. The common factor 4^d cancels in each identity."""
    name, kept, start, rim = recipe
    free = [j for j in range(len(name)) if not start <= j < start + len(kept)]
    edges = r.attachments(name, free)
    out = {}
    for word, coeff in forms.items():
        for p in r.fills(name, free, edges, word):
            key = w.rename(p[i] for i in rim)
            out.setdefault(key, Counter()).update(coeff)
    return out


def weights(forms):
    """Count exactly one faulty edge, allowing either endpoint order."""
    edges = r.attachments("666", range(3))
    scores = {e: Counter() for e in edges}
    for word, coeff in forms.items():
        for colours in product(range(4), repeat=3):
            p = colours + word
            fault = [e for e in edges if p[e[0]] == p[e[1]]]
            if len(fault) == 1:
                scores[fault[0]].update(coeff)
    return {j: tuple(scores[e][j] for e in ORDER)
            for j in set().union(*(row.keys() for row in forms.values()))}


def errors(row):
    """Five left sides minus right sides of Current.Rule."""
    a, b, c, d, e, t, u, v, _ = row
    return 4*d - a - 2*c, 2*e - 2*b - c, 2*t - b - 2*c, 2*u - b - c, v - u


def main():
    read_tile()
    first, step, allowed = w.invariant()
    seed, dim = w.kernel(first, expanded=True)
    beginning = send(seed, r.START)
    assert beginning.keys() == allowed
    initial = weights(beginning)
    assert len(initial) == dim == 2
    for row in initial.values():
        a, b, c, *_, t = row
        assert not any(errors(row))
        assert b + 2*a == 4*t and 2*c == 2*t + a
    print("Source and five equations hold on both starting directions.")

    move, dim = w.kernel(step, expanded=True)
    entry, exit_ = send(move, r.BACK), send(move, r.FORWARD)
    assert entry.keys() <= allowed and exit_.keys() == allowed
    before, after = weights(entry), weights(exit_)
    assert before.keys() == after.keys() and len(before) == dim == 19
    assert any(errors(row)[1] for row in before.values())
    for j in before:
        assert errors(after[j]) == (-5 * errors(before[j])[1], 0, 0, 0, 0)
    print("The error map is (e1,e2,e3,e4,e5) -> (-5*e2,0,0,0,0) on all", dim, "directions.")


if __name__ == "__main__":
    main()
