#!/usr/bin/env python3
"""Inspect the literal collar where an alternating corridor reaches a pentagon.

The original equal-width candidate and a polygon with consecutive duplicates
removed are tested separately. These are independent finite geometry checks;
no colouring repair, minimal-counterexample status or coverage is inferred.
"""
from __future__ import annotations

import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path

import networkx as nx

from alternating_lobe_probe import data
from alternating_cycle_probe import alternating_orbits, oriented_row, grow

HERE = Path(__file__).resolve().parent

if not __debug__:
    raise SystemExit("Run without Python optimization: assertions are replay checks.")


def condensed_cycle(vertices):
    result = []
    for v in vertices:
        if not result or result[-1] != v:
            result.append(v)
    if len(result) > 1 and result[0] == result[-1]:
        result.pop()
    return tuple(result)


def stopped_collar(graph, alpha, rho, face_of, row):
    k = len(row) // 2
    third = lambda v: next(w for w in graph[v] if w not in row)
    outputs = [(row[2*i+1], third(row[2*i+1])) for i in range(k)]
    x = [alpha[d] for d in outputs]
    y = [alpha[rho[d]] for d in x]
    pentagons = [i for i, d in enumerate(outputs) if len(face_of[d]) == 5]
    assert pentagons
    # These are equations of original darts, including the cyclic star slot.
    for i, d in enumerate(outputs):
        if len(face_of[d]) == 5:
            assert rho[y[i]] == x[(i+1) % k]
        else:
            assert len(face_of[d]) == 6
            assert alpha[rho[y[i]]] == rho[rho[x[(i+1) % k]]]
    raw = tuple(v for i in range(k) for v in (x[i][0], y[i][0]))
    assert len(set(raw)) < len(raw)
    polygon = condensed_cycle(raw)
    inner = set(nx.node_connected_component(
        graph.subgraph(set(graph)-set(row)), third(row[0])))
    side = inner | set(row)
    unique = len(set(polygon)) == len(polygon)
    cyclic_edges = len(polygon) >= 3 and all(
        graph.has_edge(polygon[i], polygon[(i+1) % len(polygon)])
        for i in range(len(polygon)))
    induced = unique and cyclic_edges and (
        graph.subgraph(polygon).number_of_edges() == len(polygon))
    fresh = not set(polygon) & side
    input_ports, output_ports, turn_word = [], [], []
    if induced and fresh:
        for j, v in enumerate(polygon):
            old, following = polygon[j-1], polygon[(j+1) % len(polygon)]
            port = next(w for w in graph[v] if w not in polygon)
            target = input_ports if port in side else output_ports
            target.append([v, port])
            turn_word.append(1 if rho[v, port] == (v, following) else -1)
        inward = {tuple(d) for d in input_ports}
        expected = {alpha[d] for d in outputs}
        complete = inward == expected
    else:
        complete = False
    counts = (len(polygon) == 2*k-len(pentagons) and
              len(input_ports) == k and len(output_ports) == k-len(pentagons))
    return dict(width=k, pentagonal_ports=pentagons, pentagonal_port_count=len(pentagons),
                candidate_vertices=list(raw), naive_candidate_injective=False,
                condensed_vertices=list(polygon), condensed_length=len(polygon),
                condensed_unique=unique, condensed_cycle=cyclic_edges,
                condensed_induced=induced, condensed_fresh=fresh,
                input_ports=input_ports, output_ports=output_ports,
                ordered_turn_word=turn_word, complete_input_interface=complete,
                expected_interface_counts=counts,
                revised_polygon_contract=induced and fresh and complete and counts,
                equal_width_ring_contract=False)


def inspect(raw):
    graph, alpha, rho, faces = data(raw['rotation'])
    face_of = {d: f for f in faces for d in f}
    results = []
    for orbit in alternating_orbits(alpha, rho):
        vertices = [d[0] for d, _ in orbit]
        if len(set(vertices)) != len(vertices):
            continue
        if graph.subgraph(vertices).number_of_edges() != len(vertices):
            continue
        row = oriented_row(graph, rho, orbit)
        history = grow(graph, alpha, rho, face_of, row)
        last = tuple(history['rows'][-1])
        result = stopped_collar(graph, alpha, rho, face_of, last)
        result['starting_row'] = list(row)
        result['stopped_row'] = list(last)
        result['successful_hexagonal_extensions'] = history['successful_extensions']
        results.append(result)
    return dict(id=raw['id'], vertices=len(graph), stopped_rows=len(results),
                polygon_contract_successes=sum(r['revised_polygon_contract'] for r in results),
                pentagonal_count_histogram=dict(sorted(Counter(
                    r['pentagonal_port_count'] for r in results).items())),
                width_histogram=dict(sorted(Counter(r['width'] for r in results).items())),
                first_failure=next((r for r in results if not r['revised_polygon_contract']), None),
                first_stop=results[0] if results else None,
                originally_uncovered=not raw['covered_by_current_families'])


def run(source):
    saved = json.loads(source.read_text())
    for relative, digest in saved['source_sha256'].items():
        assert hashlib.sha256((HERE.parents[2]/relative).read_bytes()).hexdigest() == digest
    maps = [inspect(raw) for raw in saved['maps']]
    selected = next(r for r in maps if r['originally_uncovered'] and r['stopped_rows'])
    assert selected['id'] == 'dual-truncate-IPR-C76-fullgen-0001'
    assert selected['stopped_rows'] == selected['polygon_contract_successes'] == 6
    first = selected['first_stop']
    assert first['width'] == 18 and first['pentagonal_ports'] == [0, 9]
    assert first['condensed_length'] == 34
    assert len(first['input_ports']) == 18 and len(first['output_ports']) == 16
    assert first['successful_hexagonal_extensions'] == 0
    summaries = [{k: v for k, v in r.items() if k != 'first_stop'} for r in maps]
    return dict(evidence='Independent finite geometry replay; no Lean occurrence certificates.',
                assertion_tested='Removing consecutive candidate repetitions at a pentagonal stop gives a fresh induced collar polygon with k incoming and k-p outgoing ports, where p counts pentagonal output faces.',
                maps_checked=len(maps), stopped_rows_checked=sum(r['stopped_rows'] for r in maps),
                revised_polygon_successes=sum(r['polygon_contract_successes'] for r in maps),
                failures=[r['id'] for r in maps if r['first_failure']],
                selected_residual=selected, maps=summaries,
                unconditional_revised_polygon_theorem_proved=False,
                colouring_reconstruction_proved=False, reducing_stop_proved=False,
                full_geometric_coverage_proved=False,
                source_sha256={p.name: hashlib.sha256(p.read_bytes()).hexdigest()
                    for p in (Path(__file__), source, HERE/'alternating_cycle_probe.py',
                              HERE/'alternating_lobe_probe.py')})


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--source', type=Path, default=HERE/'family-supply-probe.json')
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    if args.output.resolve() in {args.source.resolve(), Path(__file__).resolve()}:
        parser.error('Output must not overwrite the source or program.')
    result = run(args.source)
    args.output.write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps({k: result[k] for k in ('maps_checked', 'stopped_rows_checked',
                    'revised_polygon_successes', 'failures')}))


if __name__ == '__main__':
    main()
