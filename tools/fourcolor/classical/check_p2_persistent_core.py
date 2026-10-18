#!/usr/bin/env python3
"""Replay one admitted P2 exterior with an entire minimum-five dual core.

The source and ordered opening are checked geometrically. Complete Tait
fields and all actual Kempe-component moves are enumerated by the existing
C backend. Independent vertex-four backtracking checks the field count and
the path/rim counts through literal XOR edge observations.

These are finite program checks, not a universal P2 or coverage theorem.
"""
from __future__ import annotations

import argparse
from collections import Counter
import hashlib
import json
import os
from pathlib import Path
import shlex
import subprocess
import tempfile

import networkx as nx

from check_branched_constructor_repair import class_check
from check_fullerene_l0_contract import words
from check_p2_internal_six import (
    admission_checks, adjacent_sites, backend_run, dual_rotation, write_instance,
)

HERE = Path(__file__).resolve().parent
INPUT = HERE / 'p2-persistent-core-input.json'
RECEIPT = HERE / 'p2-persistent-core-measurements.json'


def vertex_counts(graph, rotation, primal, site):
    """Enumerate vertex-four fields with exactly the C backend's star fixed."""
    _, _, labels = class_check(rotation)
    outside = set(rotation) - site['inside']
    redges = sorted({tuple(sorted((v, w))) for v in outside
                     for w in rotation[v] if w in outside})
    redges += list(site['ports'])

    def dualedge(e):
        a, b = e
        return primal[labels[a, b]], primal[labels[b, a]]

    anchor = site['ports'][0][1]
    star = [dualedge(e) for e in redges if anchor in e]
    assert len(star) == 3
    fixed = {min(v for e in star for v in e): 0}
    for _ in range(3):
        for color, (a, b) in enumerate(star, 1):
            if a in fixed:
                fixed[b] = fixed[a] ^ color
            if b in fixed:
                fixed[a] = fixed[b] ^ color
    assert len(fixed) == 3
    assert all(fixed[a] ^ fixed[b] == i for i, (a, b) in enumerate(star, 1))
    vertices = set(graph) - set(site['primal_pair'])
    adj = {v: set(graph[v]) & vertices for v in vertices}
    colors = [-1] * len(graph)
    mask = [0] * len(graph)
    for v, c in fixed.items():
        colors[v] = c
    todo = vertices - set(fixed)
    for v in vertices:
        mask[v] = sum(1 << c for c in {colors[w] for w in adj[v] if colors[w] >= 0})
    ports = [dualedge(e) for e in site['ports']]
    boundary_counts = Counter()

    def visit():
        if not todo:
            boundary_counts[tuple(colors[a] ^ colors[b] for a, b in ports)] += 1
            return
        v = max(todo, key=lambda v: (mask[v].bit_count(), len(adj[v]), v))
        available = 15 ^ mask[v]
        if not available:
            return
        todo.remove(v)
        while available:
            bit = available & -available
            available ^= bit
            colors[v] = bit.bit_length() - 1
            changed = []
            for w in adj[v] & todo:
                changed.append((w, mask[w]))
                mask[w] |= bit
            visit()
            for w, old in changed:
                mask[w] = old
        colors[v] = -1
        todo.add(v)

    visit()
    path, rim = words()
    return {
        'fields': sum(boundary_counts.values()),
        'path_fields': sum(n for w, n in boundary_counts.items() if w in path),
        'rim_fields': sum(n for w, n in boundary_counts.items() if w in rim),
    }


def replay():
    raw = json.loads(INPUT.read_text())
    graph = nx.Graph()
    graph.add_nodes_from(range(raw['triangulation_vertices']))
    graph.add_edges_from(raw['triangulation_edges'])
    admission = admission_checks(graph)
    assert admission['admitted']
    pair = raw['selected_adjacent_fives']
    assert graph.has_edge(*pair) and all(graph.degree(v) == 5 for v in pair)
    opened = graph.copy()
    opened.remove_nodes_from(pair)
    assert min(dict(opened.degree()).values()) >= 5
    assert len(nx.k_core(opened, 5)) == len(opened)
    rotation, primal = dual_rotation(graph)
    sites = list(adjacent_sites(rotation, primal))
    site, = [s for s in sites if s['primal_pair'] == pair]
    independent = vertex_counts(graph, rotation, primal, site)
    backend = HERE / 'p2_kempe_classes.c'
    with tempfile.TemporaryDirectory(prefix='p2-persistent-core-') as directory:
        directory = Path(directory)
        executable = directory / 'classes'
        compiler = shlex.split(os.environ.get('CC', 'cc'))
        assert compiler
        subprocess.run([*compiler, '-std=c99', '-O2', '-Wall', '-Wextra', '-Werror',
                        '-pedantic', str(backend), '-o', str(executable)], check=True)
        instance = directory / 'exterior.txt'
        write_instance(rotation, site, instance)
        exact = backend_run(executable, instance, 500000)
        assert all(exact[k] == n for k, n in independent.items())
        exterior_hash = hashlib.sha256(instance.read_bytes()).hexdigest()
    dependencies = [Path(__file__).name, INPUT.name, backend.name,
                    'check_p2_internal_six.py', 'check_branched_constructor_repair.py',
                    'check_branched_corner_supply.py', 'check_fullerene_l0_contract.py',
                    'fullerene_patch_replacements.py', 'check_stopped_residual_corridor.py',
                    'check_stopped_six_port_geometry.py', 'check_stopped_row_c32_selector.py']
    return {
        'schema': 1,
        'evidence': 'Independent finite program replay; no Lean P2 or coverage theorem.',
        'scope': 'One deliberately selected internally-six source whose entire opened dual has minimum degree five.',
        'admission': admission,
        'geometry': {
            'source_cubic_vertices': len(rotation),
            'selected_primal_pair': pair,
            'recognized_p2_sites': len(sites),
            'selected_inside_vertices': len(site['inside']),
            'selected_ordered_ports': site['ports'],
            'selected_smaller_cubic_vertices': len(site['smaller_rotation']),
            'strict_vertex_decrease': 4,
            'opened_dual_vertices': len(opened),
            'opened_dual_minimum_degree': min(dict(opened.degree()).values()),
            'opened_dual_five_core_vertices': len(nx.k_core(opened, 5)),
            'opened_dual_degree_counts': dict(sorted(Counter(dict(opened.degree()).values()).items())),
            'literal_inverse_rotation_checked': True,
        },
        'independent_vertex_four_counts': independent,
        'selected_exterior': exact,
        'exterior_sha256': exterior_hash,
        'source_sha256': {name: hashlib.sha256((HERE / name).read_bytes()).hexdigest()
                          for name in dependencies},
        'limitations': [
            'Only one selected exterior has its actual Kempe classes exhausted.',
            'Vertex-four backtracking independently checks field and boundary-support counts, not the class partition.',
            'Single-class success is not a proof of classwise repair or weaker P2 exclusion.',
            'No unconditional catalogue removal or kernel-cost saving is claimed.',
        ],
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args()
    result = json.loads(json.dumps(replay()))
    if args.check:
        assert result == json.loads(RECEIPT.read_text()), 'receipt differs'
        print('P2 persistent-core admission, literal geometry, independent counts and exact class replay passed.')
    else:
        RECEIPT.write_text(json.dumps(result, indent=2) + '\n')
        print(json.dumps(result, indent=2))


if __name__ == '__main__':
    main()
