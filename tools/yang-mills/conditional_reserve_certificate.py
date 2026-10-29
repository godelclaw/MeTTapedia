#!/usr/bin/env python3
"""Reconstruct and check the exact rooted-cell coercivity certificate.

Only Python integer arithmetic is used.  The Lean declarations independently
check the decoded data and the inequalities; this script is a reproducible
diagnostic, not an input to those proofs.
"""

from __future__ import annotations

import argparse
import hashlib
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


def main() -> None:
    root = Path(__file__).resolve().parents[2]
    default = root / "lean/mettapedia/Mettapedia/QuantumTheory/YangMills/WilsonConditionalCellData.lean"
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--data", type=Path, default=default)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    result = json.dumps(verify(args.data.read_text()), indent=2) + "\n"
    if args.output:
        args.output.write_text(result)
    else:
        print(result, end="")


if __name__ == "__main__":
    main()
