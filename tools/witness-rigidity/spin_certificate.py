"""Generate the hints for the kernel-checked eight-sign classification.

Regenerating the hints is optional. Every proposal, including the list
of orbit representatives, is checked by the Lean kernel.
"""
from functools import lru_cache
from itertools import product
from pathlib import Path

from spins import degree_sequence, evaluate, matrix, next_level, pairs, residue, switches


def large(n):
    left = tuple(1 if i == 0 else -1 if i == 1 else 0 for i, j in pairs(n))
    star = (0, 0) + left[1:]
    linked = (-1,) + left
    clique = (residue(n-1),) + (-1,)*len(left)
    return [star, linked, clique]


def books():
    result = [[(0,)], []]
    p = [(0,)]
    for n in range(2, 7):
        p = list(next_level(n-1, p))
        result.append([q for q in p if all(degree_sequence(matrix(n, q)))])
    return result + [large(7), large(8)]


def code(n, q):
    c = 0
    for v, (i, j) in zip(q, ((0, 0),)+pairs(n), strict=True):
        if v:
            c = 256*c + 128 + (64 if v < 0 else 0) + 8*j + i
    return c


def proposal(n, q, book):
    a = matrix(n, q)
    deg = degree_sequence(a)
    if 0 in deg:
        return deg.index(0), 4
    for tag, rep in enumerate(book):
        b = matrix(n, rep)
        if sorted(degree_sequence(b)) != sorted(deg):
            continue
        for sign in (1, -1):
            if rep[0] != sign*q[0]:
                continue
            match = switches(a, b, sign)
            if match is not None:
                perm, signs = match
                step = sum((i + (8 if signs[i] < 0 else 0)) << (4*j)
                           for i, j in enumerate(perm))
                return (8+tag) + 16*step + (int(sign < 0) << 36), 37
    raise AssertionError((n, q))


@lru_cache(None)
def terms(n):
    rows = []
    for seq in product((0, 1, -1), repeat=n):
        u = seq[::-1]
        rows.append((u, [sum(-v if (x >> i) & 1 else v for i, v in enumerate(u)) % 3
                         for x in range(1 << n)]))
    return rows


def row(n, b, m, q, book):
    parent = matrix(m, q) if m else []
    a = [[parent[i][j] if i < m and j < m else 0 for j in range(n)] for i in range(n)]
    p = (q[0],) + tuple(a[i][j] for i, j in pairs(n))
    pos, neg = evaluate(n, p)
    f = [((pos >> k) & 1) - ((neg >> k) & 1) for k in range(1 << n)]
    limit = (3 << (n+1)) // 8 - (pos | neg).bit_count()
    items = []
    for u, values in terms(n):
        cost = sum(bool((z + (-y if (x >> b) & 1 else y)) % 3)
                   for x, (z, y) in enumerate(zip(f, values, strict=True)))
        if cost > limit:
            continue
        child = (residue(q[0] - u[b]),) + tuple(
            u[i] if j == n else residue(a[i][j] - (u[j] if i == b else u[i] if j == b else 0))
            for i, j in pairs(n+1))
        items.append(proposal(n+1, child, book))
    c = 1
    for v, size in reversed(items):
        c = (c << size) + v
    return c


def all_rows(data):
    for n in range(1, 8):
        for m in range(0, n+1):
            if m == 0 and n >= 3:
                continue
            for i, q in enumerate(data[m]):
                yield n, m, i, code(m, q), [row(n, b, m, q, data[n+1]) for b in range(n)]


NS = "Mettapedia.Combinatorics.WitnessRigidity"


def header(dep, title, description):
    return f"""import {NS}.{dep}

/-!
# {title}

{description}
-/

namespace {NS}.Spin.Packed
"""


def catalogue(data):
    src = header("TritScan", "A short list of ternary quadratics",
                 "These are candidates for the active orbits up to eight signs.\n"
                 "The empty graph contributes only the zero function.\n"
                 "The byte order is specified in TritForms.")
    src += "\ndef catalogue : ℕ → List ℕ\n"
    for m, reps in enumerate(data):
        terms = [hex(code(m, q)) for q in reps]
        if terms:
            src += f"  | {m} => [" + ",\n          ".join(terms) + "]\n"
    src += f"  | _ => []\n\nend {NS}.Spin.Packed\n"
    return src


def hints(data):
    src = header("SpinCatalogue", "Kernel checks for contractions through eight signs",
                 "Each row covers all slots and all ternary coefficient vectors.\n"
                 "The hints can be regenerated with spin_certificate.py.")
    src += "\nset_option maxHeartbeats 4000000\nset_option maxRecDepth 8192\n"
    for n, m, i, p, cs in all_rows(data):
        src += f"\nprivate theorem row_{n}_{m}_{i} : Rows {n} {m} {hex(p)} (catalogue {n+1}) :=\n"
        src += "  rows_of_checks\n    [" + ",\n     ".join(map(hex, cs)) + "] (by decide +kernel)\n"
    for n in range(1, 8):
        ms = list(range(0 if n <= 2 else 1, n+1))
        src += f"\nprivate theorem level_{n} : Level catalogue {n} := by\n"
        src += "  intro m hm gap\n  have split : " + " ∨ ".join(f"m = {m}" for m in ms)
        src += " := by omega\n  rcases split with " + "|".join("rfl" for _ in ms) + "\n"
        for m in ms:
            if not data[m]:
                src += "  · simp [catalogue]\n"
                continue
            src += "  · simp only [catalogue, List.forall_mem_cons, List.not_mem_nil, false_implies,\n"
            src += "      implies_true, and_true]\n"
            names = [f"row_{n}_{m}_{i}" for i in range(len(data[m]))]
            src += "    exact " + (names[0] if len(names) == 1 else "⟨"+", ".join(names)+"⟩") + "\n"
    src += "\ntheorem levels (n : ℕ) (lo : 1 ≤ n) (hi : n < 8) : Level catalogue n := by\n"
    src += "  have split : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 := by omega\n"
    src += "  rcases split with rfl|rfl|rfl|rfl|rfl|rfl|rfl\n"
    for n in range(1, 8):
        src += f"  · exact level_{n}\n"
    src += f"\nend {NS}.Spin.Packed\n"
    return src


if __name__ == "__main__":
    import sys

    out = Path(sys.argv[1])
    data = books()
    (out / "SpinCatalogue.lean").write_text(catalogue(data), encoding="utf-8")
    (out / "SpinHints.lean").write_text(hints(data), encoding="utf-8")
