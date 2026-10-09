#!/usr/bin/env python3
"""Replay physical cap switches and the native shifted-seam closure.

Discovery is not repeated. The seven checked command masks are read from
the Lean consumer and applied to its existing original source witness.
Finite component checks are separate from the universal Lean reduction.
"""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import re

from check_joint_stopping_seam import literal_stop, source_caps
from check_stopped_row_c32_selector import byte_word

HERE = Path(__file__).resolve().parent
LEAN = HERE.parents[2] / 'lean/mettapedia/Mettapedia/GraphTheory/FourColor'


def numbers(text, name):
    match = re.search(r'def ' + re.escape(name) + r' : List Nat := \[(.*?)\]', text, re.S)
    assert match is not None, name
    return [int(v) for v in re.findall(r'\d+', match.group(1))]


def replay():
    inputs = HERE / 'stopped-row-command-inputs.json'
    case = next(c for c in json.loads(inputs.read_text())['cases'] if c['id'] == 'Residual228')
    raw, deleted, ports = source_caps(case)
    retained = set(raw) - deleted
    edges = sorted({tuple(sorted((v, w))) for v in raw for w in raw[v]})
    index = {e: i for i, e in enumerate(edges)}
    stars = {v: [index[tuple(sorted((v, w)))] for w in raw[v]] for v in retained}
    port_edges = [index[tuple(sorted(p))] for p in ports]
    right_cap = set()
    pending_vertices = [ports[1][0]]
    while pending_vertices:
        v = pending_vertices.pop()
        if v not in right_cap:
            right_cap.add(v)
            pending_vertices.extend(w for w in raw[v] if w in retained)
    assert len(right_cap) == 96
    assert all(p[0] in right_cap for p in ports[1::2])
    assert all(p[0] not in right_cap for p in ports[0::2])
    witness_path = LEAN / 'StoppedRowResidualRepair.lean'
    source_colours = byte_word(witness_path.read_text(), 'reconstructedWord')
    assert len(source_colours) == len(edges) == 342
    colours = list(source_colours)
    repair_path = LEAN / 'StoppedResidualJointRepair.lean'
    text = repair_path.read_text()
    stages = []
    command_ids = 0
    selected_ids = 0
    for j in range(1, 8):
        mask_list = numbers(text, f'edges{j}')
        selected_list = numbers(text, f'vertices{j}')
        assert len(set(mask_list)) == len(mask_list)
        assert len(set(selected_list)) == len(selected_list)
        mask, selected = set(mask_list), set(selected_list)
        command_ids += len(mask)
        selected_ids += len(selected)
        assert selected <= retained and mask <= set(range(len(edges)))
        update = re.search(r'def f' + str(j) + r' : Fin 342 → Color := command f(\d+) (\.\w+)', text)
        assert update is not None and int(update.group(1)) == j - 1
        pair_name = update.group(2)
        pair = (1, 2) if pair_name == '.redBlue' else (1, 3)
        assert pair_name in ('.redBlue', '.redPurple')
        before = list(colours)
        for e in mask:
            if colours[e] in pair:
                colours[e] = sum(pair) - colours[e]
        # The same edge update must implement the declared choice at both ends.
        for v, star in stars.items():
            for e in star:
                expected = sum(pair) - before[e] if v in selected and before[e] in pair else before[e]
                assert colours[e] == expected
            assert {colours[e] for e in star} == {1, 2, 3}
        active = {e for e in mask if before[e] in pair}
        if j < 7:
            # Extract the entire actual component, with original cut edges as ports.
            root = min(active)
            component = set()
            pending = [root]
            incident = {e: [] for e in range(len(edges))}
            for star in stars.values():
                live = [e for e in star if before[e] in pair]
                assert len(live) == 2
                incident[live[0]].append(live[1])
                incident[live[1]].append(live[0])
            while pending:
                e = pending.pop()
                if e not in component:
                    component.add(e)
                    pending.extend(incident[e])
            assert component == active == mask
            boundary = [j for j, e in enumerate(port_edges) if e in component]
            assert len(boundary) == 2 and boundary[0] % 2 == boundary[1] % 2
            stages.append({'pair': list(pair), 'component_edges': len(component),
                           'original_boundary_indices': boundary,
                           'actual_component_recomputed': True})
        else:
            assert selected == right_cap
            assert all(colours[e] == before[e] for v in retained - selected for e in stars[v])
            stages.append({'pair': list(pair), 'operation': 'one palette swap on the entire right cap',
                           'retained_vertices': len(selected)})
    width = len(ports) // 2
    assert width == 18
    assert all(colours[port_edges[2*i+1]] == colours[port_edges[2*((i+1) % width)]]
               for i in range(width))
    _, terminal, _ = literal_stop(case)
    labels = {v: i for i, v in enumerate(sorted(retained))}
    terminal_colours = {}
    for e, c in zip(edges, colours):
        if all(v in retained for v in e):
            terminal_colours[tuple(sorted(labels[v] for v in e))] = c
    for i in range(width):
        a = labels[ports[2*i][0]]
        b = labels[ports[2*((i-1) % width)+1][0]]
        terminal_colours[tuple(sorted((a, b)))] = colours[port_edges[2*i]]
    assert all({terminal_colours[tuple(sorted((v, w)))] for w in terminal[v]} == {1, 2, 3}
               for v in terminal)
    return {'scope': 'Exact finite component and terminal replay; geometric family supply and universal reconstruction are separate Lean theorems.',
            'source': case['id'], 'terminal_vertices': len(terminal),
            'physical_component_switches': 6, 'whole_cap_palette_swaps': 1,
            'ordered_joint_seam_equalities': width,
            'same_original_edge_field_at_all_stages': True,
            'complete_retained_stars_proper': True,
            'literal_terminal_tait': True,
            'stages': stages,
            'new_stored_colouring_values': 0, 'new_colouring_searches_in_replay': 0,
            'retained_finite_command_edge_ids': command_ids,
            'retained_finite_selected_vertex_ids': selected_ids,
            'source_sha256': {p.name: hashlib.sha256(p.read_bytes()).hexdigest()
                              for p in (inputs, witness_path, repair_path, Path(__file__))}}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check', action='store_true')
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    if not __debug__:
        raise SystemExit('Replay assertions require Python without optimization.')
    result = replay()
    if args.check:
        assert result == json.loads((HERE / 'residual-joint-repair-replay.json').read_text())
        print('Residual joint repair: six actual components, one palette swap and literal terminal passed.')
    elif args.output:
        if args.output.suffix != '.json' or args.output.resolve() == (HERE / 'stopped-row-command-inputs.json').resolve():
            parser.error('Output must be a separate JSON receipt.')
        args.output.write_text(json.dumps(result, indent=2) + '\n')
    else:
        print(json.dumps(result, indent=2))


if __name__ == '__main__':
    main()
