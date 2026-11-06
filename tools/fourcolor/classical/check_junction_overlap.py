#!/usr/bin/env python3
"""Replay two actual interior exchanges and their induced junction union."""

import argparse
import hashlib
import json
from pathlib import Path

from check_junction_protocol import digit, read_data


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source", type=Path, default=Path(__file__).resolve().parents[3]
                        / "lean/fourcolor-classical/MettapediaFourColor/JunctionFiveData.lean")
    args = parser.parse_args()
    scalar, data = read_data(args.source)
    points = []
    for i in range(97):
        packed = digit(1024, scalar["pointWord"], i)
        points.append((packed % 32 - 8, packed // 32 - 8))
    edges = {(digit(16384, scalar["edgeWord"], i) % 128,
              digit(16384, scalar["edgeWord"], i) // 128) for i in range(249)}
    neighbours = [set() for _ in points]
    for u, v in edges:
        neighbours[u].add(v)
        neighbours[v].add(u)
    directions = {(1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1)}
    assert len(set(points)) == 97 and len(edges) == 249
    assert edges == {(i, j) for i, p in enumerate(points)
                     for j, q in enumerate(points) if i < j
                     and (q[0] - p[0], q[1] - p[1]) in directions}
    fields, old_fields, reports = [], [], []
    choices = [(6, 224, (2, 0, 1, 3), [53, 52, 62]),
               (5, 223, (1, 0, 2, 3), [58, 68, 80, 86])]
    for side, (state, row, palette, chain) in enumerate(choices):
        phase = digit(8, scalar["phaseWord"], 3 * 103) % 6
        starts = [0, 1, 3, 5, 8, 11, 13]
        assert starts[phase] <= state < starts[phase + 1]
        assert (digit(256, scalar["offsetWord"], 103) + state - starts[phase]) % 234 == row
        old = [palette[digit(4, data["witnessCode"][row], i)] for i in range(97)]
        fixed = {i for i in range(97) if digit(5, data["requiredCode"][row], i) != 4}
        assert all(old[u] != old[v] for u, v in edges)
        assert all(old[v] in (1, 3) for v in chain)
        assert all(v in neighbours[u] for u, v in zip(chain, chain[1:]))
        component, pending = {chain[0]}, [chain[0]]
        while pending:
            for v in neighbours[pending.pop()]:
                if old[v] in (1, 3) and v not in component:
                    component.add(v)
                    pending.append(v)
        assert component == set(chain) and component.isdisjoint(fixed)
        new = [4 - c if i in component else c for i, c in enumerate(old)]
        assert all(new[u] != new[v] for u, v in edges)
        for i in fixed:
            assert new[i] == old[i] == palette[digit(5, data["requiredCode"][row], i)]
        coords = [(x - 3, y) if side == 0 else (3 - x, -y) for x, y in points]
        fields.append(dict(zip(coords, new)))
        old_fields.append(dict(zip(coords, old)))
        reports.append(dict(context=103, state=state, row=row, palette=palette,
                            chain=chain, fixed_vertices=len(fixed)))
    shared = fields[0].keys() & fields[1].keys()
    assert len(shared) == 35
    assert all(fields[0][v] == fields[1][v] for v in shared)
    mismatches = sum(old_fields[0][v] != old_fields[1][v] for v in shared)
    assert mismatches > 0
    field = fields[0] | fields[1]
    actual_edges = {(p, q) for p in field for q in field if p < q
                    and (q[0] - p[0], q[1] - p[1]) in directions}
    assert len(field) == 159 and len(actual_edges) == 416
    assert all(field[p] != field[q] for p, q in actual_edges)
    print(json.dumps(dict(status="passed", source_sha256=hashlib.sha256(
        args.source.read_bytes()).hexdigest(), patch_vertices=159, patch_edges=416,
        shared_vertices=35, initial_shared_mismatches=mismatches, exchanges=reports,
        scope="Two supplied overlapping junction fields; universal occurrence and selection remain open."),
        indent=2))


if __name__ == "__main__":
    main()
