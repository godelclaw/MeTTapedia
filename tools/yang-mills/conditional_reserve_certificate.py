#!/usr/bin/env python3
"""Check rooted-cell coercivity and the staggered Wilson variance trial.

The default checker reconstructs the Lean cell certificate using Python
integers. The optional staggered test uses SciPy to choose a rational
trial and verifies its energy by integer arithmetic.
"""

from __future__ import annotations

import argparse
from fractions import Fraction
import hashlib
from inspect import signature
import itertools
import json
from pathlib import Path


def bit(vertex: int, direction: int) -> int:
    return (vertex >> (3 - direction)) & 1


def free_edges() -> list[int]:
    return [
        4 * vertex + direction
        for vertex in range(16)
        for direction in range(4)
        if not (
            bit(vertex, direction) == 0
            and all(bit(vertex, later) == 0 for later in range(direction + 1, 4))
        )
    ]


def generated_coefficients() -> list[dict[int, int]]:
    """Twice the 96 curl rows and twice the four rows of 8Q."""
    edges = free_edges()
    assert len(edges) == 49
    columns = {edge: index for index, edge in enumerate(edges)}
    rows: list[dict[int, int]] = []

    def add(row: dict[int, int], block: int, edge: int, value: int) -> None:
        if edge in columns:
            column = 49 * block + columns[edge]
            row[column] = row.get(column, 0) + value

    for mu, nu in itertools.combinations(range(4), 2):
        for vertex in range(16):
            row: dict[int, int] = {}
            add(row, 0, 4 * vertex + mu, 2)
            add(
                row,
                nu + 1 if bit(vertex, nu) else 0,
                4 * (vertex ^ (1 << (3 - nu))) + mu,
                -2,
            )
            add(
                row,
                mu + 1 if bit(vertex, mu) else 0,
                4 * (vertex ^ (1 << (3 - mu))) + nu,
                2,
            )
            add(row, 0, 4 * vertex + nu, -2)
            rows.append(row)
    for mu in range(4):
        row = {}
        for edge in edges:
            if edge % 4 == mu:
                if bit(edge // 4, mu):
                    add(row, 0, edge, 2)
                else:
                    add(row, 0, edge, 1)
                    add(row, mu + 1, edge, 1)
        rows.append(row)
    return rows


def load_rows(source: str, prefix: str, count: int) -> list[int]:
    import re

    pattern = rf'private def {prefix}(\d+) : CheckedHex := checked_hex% "([0-9a-f]*)"'
    entries = {int(index): int(text or "0", 16) for index, text in re.findall(pattern, source)}
    if set(entries) != set(range(count)):
        raise ValueError(f"incomplete {prefix} payload")
    return [entries[index] for index in range(count)]


def signed_field(row: int, width: int, column: int) -> int:
    value = (row >> (width * column)) & ((1 << width) - 1)
    return -(value // 2 + 1) if value & 1 else value // 2


def verify(source: str) -> dict:
    d_rows = load_rows(source, "dRow", 196)
    l_rows = load_rows(source, "lRow", 245)
    g_rows = load_rows(source, "gRow", 245)
    gram = [[0] * 245 for _ in range(245)]
    for row in generated_coefficients():
        for i, a in row.items():
            for j, b in row.items():
                gram[i][j] += a * b
    for i in range(245):
        for j in range(245):
            if gram[i][j] != signed_field(g_rows[i], 6, j):
                raise ValueError(f"coefficient Gram mismatch at {i},{j}")

    def d_entry(mu: int, i: int, j: int) -> int:
        return signed_field(d_rows[49 * mu + max(i, j)], 24, min(i, j))

    lower = [
        [signed_field(l_rows[i], 24, k) for k in range(i + 1)]
        for i in range(245)
    ]
    scale = 5 * 2**40
    residual = [[0] * 245 for _ in range(245)]
    for i in range(245):
        for j in range(245):
            if i < 49 and j < 49:
                correction = -sum(d_entry(mu, i, j) for mu in range(4))
            elif i // 49 == j // 49:
                correction = d_entry(i // 49 - 1, i % 49, j % 49)
            else:
                correction = 0
            gram_lower = sum(lower[i][k] * lower[j][k] for k in range(min(i, j) + 1))
            residual[i][j] = (
                scale // 4 * gram[i][j]
                + scale // 2**20 * correction
                - (scale // 10 if i == j and i < 49 else 0)
                - 5 * gram_lower
            )
    for i in range(245):
        for j in range(245):
            if residual[i][j] != residual[j][i]:
                raise ValueError(f"asymmetric residual at {i},{j}")
    margins = [
        residual[i][i] - sum(abs(residual[i][j]) for j in range(245) if i != j)
        for i in range(245)
    ]
    if min(margins) < 0:
        raise ValueError("residual is not diagonally dominant")
    if max(residual[i][i] for i in range(245)) > 2**31:
        raise ValueError("diagonal certificate bound exceeded")
    return {
        "status": "exact_integer_diagnostic_passed",
        "source_sha256": hashlib.sha256(source.encode()).hexdigest(),
        "free_edges": free_edges(),
        "rows": 100,
        "columns": 245,
        "D_denominator": 2**20,
        "L_denominator": 2**20,
        "residual_denominator": scale,
        "minimum_diagonal_dominance_margin": min(margins),
        "cell_bound": "mass/10 <= curl_squared + 64*average_squared",
        "scope": "finite cell; no assumed commutativity of isometries",
        "limitations": "No nonlinear, spatially weighted or RG conclusion is inferred.",
    }


def verify_staggered() -> dict:
    import numpy as np
    from scipy.sparse import coo_matrix, diags
    from scipy.sparse.linalg import cg

    def step(position, axis):
        return tuple(x + int(k == axis) for k, x in enumerate(position))

    depth = 3
    free = set(free_edges())
    columns = {}
    for level in range(1, depth + 1):
        for position in itertools.product(range(2**level), repeat=4):
            vertex = sum((x % 2) << (3 - axis) for axis, x in enumerate(position))
            for direction in range(4):
                if 4 * vertex + direction in free:
                    columns[level, position, direction] = len(columns)

    def field(level, position, direction, weight):
        side = 2**level
        sign = (-1) ** (sum(x // side for x in position) % 2)
        index = columns.get((level, tuple(x % side for x in position), direction))
        return [] if index is None else [(index, sign * weight)]

    # One cell of the outer torus, with a sign flip across each seam.
    rows = []
    cell_bits = tuple(itertools.product((0, 1), repeat=4))
    for level in range(1, depth + 1):
        for cell in itertools.product(range(2 ** (level - 1)), repeat=4):
            for direction in range(4):
                row = field(level - 1, cell, direction, 16)
                for eps in cell_bits:
                    position = tuple(2 * x + e for x, e in zip(cell, eps))
                    row += field(level, position, direction, -1)
                    row += field(level, step(position, direction), direction, -1)
                rows.append(row)
    for position in itertools.product(range(2**depth), repeat=4):
        for mu, nu in itertools.combinations(range(4), 2):
            rows.append(
                field(depth, position, mu, 8)
                + field(depth, step(position, mu), nu, 8)
                + field(depth, step(position, nu), mu, -8)
                + field(depth, position, nu, -8)
            )

    # The rows are 16 times the kernel mismatches and 8 times the curl.
    # In width units the coefficient of the squared curl is beta/s = 1/4.
    triples = [(r, i, w) for r, row in enumerate(rows) for i, w in row]
    rr, cc, vv = zip(*triples)
    integer = coo_matrix((np.array(vv, dtype=np.int64), (rr, cc)),
                         shape=(len(rows), len(columns))).tocsr()
    selected = columns[1, (1, 1, 1, 1), 3]
    complement = np.array([i for i in range(len(columns)) if i != selected])
    matrix = integer.astype(float)
    minor = matrix[:, complement]
    rhs = -(minor.T @ matrix[:, selected].toarray()).ravel()
    gram = minor.T @ minor
    tolerance = "rtol" if "rtol" in signature(cg).parameters else "tol"
    solve, info = cg(gram, rhs, M=diags(1.0 / gram.diagonal()), maxiter=3000,
                     **{tolerance: 1e-12})
    if info != 0:
        raise ValueError(f"trial search failed with status {info}")

    denominator = 2**16
    rational = np.zeros(len(columns), dtype=np.int64)
    rational[selected] = denominator
    rational[complement] = np.rint(denominator * solve).astype(np.int64)
    if int(np.max(abs(rational))) * max(sum(abs(w) for _, w in row) for row in rows) >= 2**63:
        raise ValueError("integer row evaluation exceeds its storage bound")
    energy = Fraction(sum(int(x)**2 for x in integer @ rational), (16 * denominator)**2)
    current_mass = Fraction(sum(int(rational[i])**2 for (level, _, _), i in columns.items()
                                if level == 1), denominator**2)
    outer_lower = Fraction(4, 9) + Fraction(7, 256) - energy
    sourced_lower = outer_lower - (current_mass + Fraction(1, 2)) / (4 * 10**9)
    if sourced_lower <= Fraction(388, 1000):
        raise ValueError("the rational trial does not certify the staggered variance bound")
    return {
        "depth": depth,
        "selected_rate": 1,
        "trial_denominator": denominator,
        "trial_coordinates": len(columns),
        "matrix_rows": len(rows),
        "exact_energy": str(energy),
        "current_trial_mass": str(current_mass),
        "exact_outer_lower": str(outer_lower),
        "sourced_outer_lower": str(sourced_lower),
        "solve_residual": float(np.linalg.norm(gram @ solve - rhs)),
        "trial_sha256": hashlib.sha256(rational.astype("<i8").tobytes()).hexdigest(),
    }


def main() -> None:
    root = Path(__file__).resolve().parents[2]
    default = root / "lean/mettapedia/Mettapedia/QuantumTheory/YangMills/WilsonConditionalCellData.lean"
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--data", type=Path, default=default)
    parser.add_argument("--staggered", action="store_true", help="check the three-layer staggered trial")
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    certificate = verify_staggered() if args.staggered else verify(args.data.read_text())
    result = json.dumps(certificate, indent=2) + "\n"
    if args.output:
        args.output.write_text(result)
    else:
        print(result, end="")


if __name__ == "__main__":
    main()
