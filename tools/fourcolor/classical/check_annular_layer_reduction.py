#!/usr/bin/env python3
"""Replay exact annular incidences, retained chords and native reconstruction.

The Lean law quantifies over every proper smaller input. These independent
checks validate its cap geometry on decoded residual and chorded controls,
distinguish cap stars from whole-map stars, and exercise native reconstruction
after genuine interior edge flips. They
do not establish a face-dual bridge in Lean or arbitrary exterior repair.
No colouring word or recolouring search table is emitted.
"""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path

import networkx as nx

from check_stopped_residual_corridor import sewing, class_check
from generate_annular_fold_geometry import general_faces

HERE = Path(__file__).resolve().parent


def exposed_cap(case, rings):
    rotation, count, width = sewing(case, rings + 1, 0)
    primal, _, labels = class_check(rotation)
    deleted = set(range(count, count + 2 * width))
    cap_vertices = max(nx.connected_components(primal.subgraph(set(primal)-deleted)),
                       key=len)
    graph = nx.Graph((labels[v,w], labels[w,v])
                     for v in cap_vertices for w in rotation[v])
    ports = {f for v in cap_vertices for w in rotation[v] if w in deleted
             for f in (labels[v,w], labels[w,v])}
    cycle = graph.subgraph(ports)
    assert len(ports) == width
    assert nx.is_connected(cycle) and all(d == 2 for _,d in cycle.degree())
    rim = [min(ports)]
    current = min(cycle[rim[0]])
    while current != rim[0]:
        previous = rim[-1]
        rim.append(current)
        current = next(v for v in cycle[current] if v != previous)
    assert len(rim) == width
    return graph, rim, len(rotation)


def decompose(graph, rim):
    core = graph.subgraph(set(graph)-set(rim)).copy()
    k = len(rim)
    inner = []
    for i in range(k):
        shared = set(graph[rim[i]]) & set(graph[rim[i-1]]) & set(core)
        assert len(shared) == 1, ('inner incidence', i, sorted(shared))
        inner.append(shared.pop())
    assert len(set(inner)) == k, 'inner boundary is not injective'
    assert all(core.has_edge(inner[i], inner[(i+1) % k]) for i in range(k))
    assert all(set(graph[rim[i]]) ==
               {rim[i-1],rim[(i+1) % k],inner[i],inner[(i+1) % k]}
               for i in range(k)), 'an outer star has an additional neighbour'
    return core, inner


def ambient_guard(case, rings, cap, rim):
    rotation, _, _ = sewing(case, rings+1, 0)
    _, _, labels = class_check(rotation)
    ambient = nx.Graph((labels[v,w], labels[w,v])
                       for v in rotation for w in rotation[v])
    extra = {v:sorted(set(ambient[v])-set(cap[v])) for v in rim}
    assert all(set(cap[v]) <= set(ambient[v]) for v in rim)
    return {
        'complete_layer_stars_in_whole_map':not any(extra.values()),
        'layer_vertices_with_exterior_neighbours':sum(bool(ws) for ws in extra.values()),
        'extra_exterior_edges':sum(map(len,extra.values())),
        'cap_layer_degrees':[cap.degree(v) for v in rim],
        'whole_map_layer_degrees':[ambient.degree(v) for v in rim],
        'first_extra_incidence':next(([v,ws] for v,ws in extra.items() if ws),None),
        'scope':'Failure of the complete-star guard prevents direct application of the cap law to the whole map. Joint repair remains open.'}


def elimination_order(graph):
    work, order = graph.copy(), []
    while work:
        low = [v for v in work if work.degree(v) <= 3]
        if not low:
            return order, work
        vertex = min(low, key=lambda v: (work.degree(v),v))
        order.append(vertex)
        work.remove_node(vertex)
    return order, work


def native_colour(graph):
    order, remaining = elimination_order(graph)
    assert not remaining, 'terminal order unavailable'
    colours = {}
    for vertex in reversed(order):
        used = {colours[w] for w in graph[vertex] if w in colours}
        colours[vertex] = next(c for c in range(4) if c not in used)
    assert all(colours[a] != colours[b] for a,b in graph.edges())
    return colours


def reconstruct(graph, rim, inner, core_colours):
    k = len(rim)
    assert core_colours[inner[0]] != core_colours[inner[2]]
    colours = dict(core_colours)
    colours[rim[0]] = core_colours[inner[2]]
    for i in range(k-1,0,-1):
        used = {core_colours[inner[i]],core_colours[inner[(i+1) % k]],
                colours[rim[(i+1) % k]]}
        colours[rim[i]] = next(c for c in range(4) if c not in used)
    assert all(colours[a] != colours[b] for a,b in graph.edges())
    assert colours[rim[0]] != colours[rim[2]]
    assert all(colours[v] == c for v,c in core_colours.items())
    return colours


def native_layers(graph, rim, levels):
    marked = graph.copy()
    marked.add_edge(rim[0],rim[2])
    if levels == 0:
        return native_colour(marked)
    core, inner = decompose(graph,rim)
    smaller = native_layers(core,inner,levels-1)
    colours = reconstruct(graph,rim,inner,smaller)
    assert all(colours[a] != colours[b] for a,b in marked.edges())
    return colours


def shape_variations(core, boundary):
    _, embedding = nx.check_planarity(core)
    stars = {v:list(embedding.neighbors_cw_order(v)) for v in core}
    triangles = [set(a for a,b in f) for f in general_faces(stars) if len(f) == 3]
    successes, failures = [], []
    for a,b in sorted(core.edges()):
        if a in boundary or b in boundary:
            continue
        adjacent = [f for f in triangles if a in f and b in f]
        if len(adjacent) != 2:
            continue
        x = next(iter(adjacent[0]-{a,b}))
        y = next(iter(adjacent[1]-{a,b}))
        if x == y or core.has_edge(x,y):
            continue
        variant = core.copy()
        variant.remove_edge(a,b)
        variant.add_edge(x,y)
        assert nx.check_planarity(variant)[0]
        failed = []
        for phase in range(len(boundary)):
            marked = variant.copy()
            marked.add_edge(boundary[phase],boundary[(phase+2) % len(boundary)])
            _, remaining = elimination_order(marked)
            if remaining:
                failed.append({'phase':phase,'four_core_vertices':len(remaining),
                               'minimum_four_core_degree':min(dict(remaining.degree()).values())})
        record = {'removed':[a,b],'introduced':[x,y]}
        if failed:
            failures.append(dict(record,failed_terminal_orders=failed))
        else:
            successes.append(record)
    return successes, failures


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output',type=Path)
    parser.add_argument('--check', action='store_true',
                        help='Compare the recomputed receipt with the committed replay.')
    args = parser.parse_args()
    inputs = HERE/'stopped-row-command-inputs.json'
    cases = json.loads(inputs.read_text())['cases']
    results = []
    for case in cases:
        for rings in range(1,5):
            graph,rim,source_vertices = exposed_cap(case,rings)
            core,inner = decompose(graph,rim)
            replacement = core.copy()
            replacement.add_edge(inner[0],inner[2])
            assert nx.check_planarity(replacement)[0]
            for phase in range(len(rim)):
                rotated = rim[phase:]+rim[:phase]
                native_layers(graph,rotated,rings)
            result = {'source':case['id'],'absorbed_rings':rings,
                      'primal_source_vertices':source_vertices,'cap_vertices':len(graph),
                      'replacement_vertices':len(core),'width':len(rim),
                      'complete_annular_stars':True,'retained_core_edges':True,
                      'replacement_chord':[inner[0],inner[2]],'replacement_planar':True,
                      'native_phases_checked':len(rim),
                      'ambient_guard':ambient_guard(case,rings,graph,rim)}
            if case['id'] == 'Residual228' and rings == 1:
                successes,failures = shape_variations(core,inner)
                result['interior_edge_flip_test'] = {
                    'variants':len(successes)+len(failures),
                    'all_phase_terminal_orders':len(successes),
                    'failed_sufficient_conditions':failures,
                    'failure_scope':'Only the three-neighbour terminal-order condition fails; colouring or annular reconstruction is not refuted.'}
                for change in successes:
                    variant = graph.copy()
                    variant.remove_edge(*change['removed'])
                    variant.add_edge(*change['introduced'])
                    for phase in range(len(rim)):
                        native_layers(variant,rim[phase:]+rim[:phase],1)
                result['native_shape_phase_consumers'] = len(successes)*len(rim)
            results.append(result)
    receipt = {
        'classification':'EXACT_PROGRAM_GEOMETRY_AND_NATIVE_RECONSTRUCTION; LEAN_SOURCE_TRANSPORT_AND_PLANAR_CLASS_THEOREMS_OPEN',
        'input_sha256':hashlib.sha256(inputs.read_bytes()).hexdigest(),
        'cases':results,'new_stored_colour_words':0,
        'scope':'Finite decoded cap controls and interior edge flips. The universal reconstruction theorem is checked separately in Lean. The full dual exposes additional exterior incidences at every layer vertex, so direct whole-map application fails its complete-star guard. These tests do not prove a general geometric supply theorem or refute joint repair.'}
    if args.check:
        target = args.output or HERE/'annular-layer-geometry-replay.json'
        assert json.loads(target.read_text()) == receipt, 'annular replay differs'
        print('Annular layer geometry and native reconstruction replay passed.')
        return
    if args.output:
        args.output.write_text(json.dumps(receipt,indent=2)+'\n')
    print(json.dumps(receipt))


if __name__ == '__main__':
    main()
