#!/usr/bin/env python3
"""Replay complete stopped-collar boundaries, retaining all original chords.

These are finite geometry checks, not Lean certificates or colouring repairs.
The original rotations are retained, including a counterexample to the
unconditional induced-polygon proposal.
"""
from __future__ import annotations

import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path

import networkx as nx

from alternating_cycle_probe import alternating_orbits, oriented_row, grow
from alternating_lobe_probe import data
from pentagonal_stop_probe import stopped_collar

HERE = Path(__file__).resolve().parent

if not __debug__:
    raise SystemExit("Run without Python optimization: assertions are replay checks.")


def inspect(raw):
    graph, alpha, rho, faces = data(raw['rotation'])
    face_of = {d: face for face in faces for d in face}
    for orbit in alternating_orbits(alpha, rho):
        vertices = [d[0] for d, _ in orbit]
        if len(set(vertices)) != len(vertices):
            continue
        if graph.subgraph(vertices).number_of_edges() != len(vertices):
            continue
        row = oriented_row(graph, rho, orbit)
        row = grow(graph, alpha, rho, face_of, row)['rows'][-1]
        stop = stopped_collar(graph, alpha, rho, face_of, row)
        k = stop['width']
        pentagons = set(stop['pentagonal_ports'])
        polygon = stop['condensed_vertices']
        patch = set(polygon)
        third = lambda v: next(w for w in graph[v] if w not in row)
        inner = set(nx.node_connected_component(
            graph.subgraph(set(graph) - set(row)), third(row[0])))
        shore = inner | set(row)
        old_outputs = [(row[2*i+1], third(row[2*i+1])) for i in range(k)]
        incoming = [alpha[d] for d in old_outputs]
        middle = [alpha[rho[d]] for d in incoming]
        outputs = {rho[rho[middle[i]]] for i in range(k) if i not in pentagons}
        chords = {frozenset((d, alpha[d])) for d in outputs if alpha[d] in outputs}
        free = {d for d in outputs if alpha[d] not in outputs}
        actual_inputs = {d for d in alpha if d[0] in patch and d[1] in shore}
        actual_outputs = {d for d in alpha if d[0] in patch and d[1] not in patch | shore}
        full_boundary = {d for d in alpha if d[0] in patch | shore and d[1] not in patch | shore}
        cycle = {frozenset((polygon[i], polygon[(i+1) % len(polygon)]))
                 for i in range(len(polygon))}
        extra = {frozenset(edge) for edge in graph.subgraph(patch).edges
                 if frozenset(edge) not in cycle}
        chord_edges = {frozenset(d[0] for d in pair) for pair in chords}
        checks = dict(
            fresh_simple_cycle=stop['condensed_unique'] and stop['condensed_cycle']
                and stop['condensed_fresh'],
            complete_inputs=actual_inputs == set(incoming),
            complete_outputs=actual_outputs == free == full_boundary,
            all_chords_retained=extra == chord_edges,
            exact_vertex_count=len(patch) == 2*k-len(pentagons),
            exact_port_count=len(free) == k-len(pentagons)-2*len(chords))
        assert all(checks.values()), (raw['id'], row, checks)
        yield dict(map=raw['id'], vertices=len(graph), row=list(row),
                   polygon=polygon, pentagonal_ports=sorted(pentagons),
                   ordered_input_ports=incoming,
                   chord_pairs=sorted(sorted(pair) for pair in chords),
                   outgoing_ports=sorted(free), terminal=not free,
                   induced=stop['condensed_induced'], checks=checks)


def run():
    sources = [HERE/'family-supply-probe.json', HERE/'alternating-lobe-fixtures.json']
    maps = [m for source in sources for m in json.loads(source.read_text())['maps']]
    counts = Counter()
    first_chord = None
    for raw in maps:
        for observation in inspect(raw):
            counts['observations'] += 1
            counts['successful'] += 1
            counts['chorded'] += bool(observation['chord_pairs'])
            counts['terminal'] += observation['terminal']
            if observation['chord_pairs'] and first_chord is None:
                first_chord = dict(observation, rotation=raw['rotation'])
    assert first_chord is not None
    assert not first_chord['induced']
    programs = [Path(__file__), HERE/'alternating_cycle_probe.py',
                HERE/'alternating_lobe_probe.py', HERE/'pentagonal_stop_probe.py']
    return dict(
        evidence='Independent finite geometry replay; no repair or global coverage proved.',
        assertion_tested='The condensed collar retains original chords, all ordered incoming '
            'ports and exactly the unpaired hexagonal outgoing candidates.',
        failed_assertion='Every stopped row gives an induced polygon after adjacent '
            'pentagonal identifications. The retained original chord refutes this assertion.',
        maps_checked=len(maps), counts=dict(counts), first_chord=first_chord,
        generator_completeness_kernel_certified=False,
        colouring_reconstruction_proved=False, reducing_stop_proved=False,
        source_sha256={p.name: hashlib.sha256(p.read_bytes()).hexdigest()
                       for p in sources + programs})


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    protected = {p.resolve() for p in [Path(__file__), HERE/'family-supply-probe.json',
                                      HERE/'alternating-lobe-fixtures.json']}
    if args.output.resolve() in protected:
        parser.error('Output must not overwrite the program or an input fixture.')
    report = run()
    args.output.write_text(json.dumps(report, indent=2) + '\n')
    print(json.dumps({k: report[k] for k in ['maps_checked', 'counts']}))


if __name__ == '__main__':
    main()
