"""Replay one native obstruction to smaller-path-preserving L0 repair.

One field and six active paths supply the finite invariant. Every current
component and every component union is recomputed; no colouring census or
bounded history search is used. Lean proves the all-length incidence
obstruction and the actual one-switch rim reconstruction separately.
"""
from itertools import permutations
from pathlib import Path
import argparse
import hashlib
import json
import re

import networkx as nx

from check_branched_constructor_repair import (
    C20_ROTATION, edge, expanded_layout, insert, old_path_field, ordered_ports,
)
from check_l0_facial_history_obstruction import components, facewalk, rim

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
INPUT = HERE / 'l0-path-preservation-input.json'
RECEIPT = HERE / 'l0-path-preservation-replay.json'
LEAN = ROOT / 'lean/mettapedia/Mettapedia/GraphTheory/FourColor'
PROOF = LEAN / 'L0PathPreservationObstruction.lean'


def native(rotation):
    assert all(len(ws) == len(set(ws)) == 3 for ws in rotation.values())
    assert all(v in rotation[w] for v, ws in rotation.items() for w in ws)
    graph = nx.Graph((v, w) for v, ws in rotation.items() for w in ws)
    assert nx.node_connectivity(graph) == 3
    faces = facewalk(rotation)
    assert len(rotation) - graph.number_of_edges() + len(faces) == 2
    assert all(len({v for v, _ in face}) == len(face) for face in faces)
    lengths = [len(face) for face in faces]
    assert set(lengths) <= {5, 6} and lengths.count(5) == 12
    return {'vertices': len(rotation), 'pentagons': 12,
            'hexagons': lengths.count(6), 'three_vertex_connected': True,
            'spherical_rotation': True}


def replay():
    raw = json.loads(INPUT.read_text())
    source = {int(v): list(ws) for v, ws in raw['smaller_rotation'].items()}
    assert source == {v: list(ws) for v, ws in enumerate(C20_ROTATION)}
    path = tuple(raw['path'])
    assert len(path) == len(set(path)) == 4
    assert {edge(v, w) for v in path for w in source[v] if w in path} == {
        edge(v, w) for v, w in zip(path, path[1:])}
    ports = ordered_ports(source, path)
    assert ports == list(map(tuple, raw['ports']))
    assert [path.index(v) for v, _ in ports] == [0, 2, 3, 3, 1, 0]
    layout = expanded_layout(path, ports)
    assert layout[0] == 8 and layout[1] == [0, 2, 3, 4, 6, 7]
    assert layout[2] == {1: 5, 5: 1}
    target, vertices = insert(source, path, ports, layout)
    assert target == {int(v): ws for v, ws in raw['larger_rotation'].items()}
    geometry = [native(source), native(target)]
    faces = facewalk(source)
    labels = {d: i for i, face in enumerate(faces) for d in face}
    sectors = [labels[p] for p in ports]
    assert len(set(sectors)) == 6
    assert all(len(faces[sectors[p]]) == 5 for p in (0, 3))

    kept = set(source) - set(path)
    edges = sorted({edge(v, w) for v in kept for w in source[v] if w in kept})
    physical = edges + [edge(*p) for p in ports]
    inc = [set(e) for e in edges] + [{v} for _, v in ports]
    assert physical == list(map(tuple, raw['exterior_edges']))
    assert inc == list(map(set, raw['incidence']))
    assert len(edges) == 21 and len(inc) == 27 and len(kept) == 16
    stars = {v: {e for e, vs in enumerate(inc) if v in vs} for v in kept}
    assert all(len(star) == 3 for star in stars.values())

    text = PROOF.read_text()
    encoded = re.search(r'^def inc[^\n]+', text, re.MULTILINE).group()
    assert [set(map(int, s.split(','))) for s in re.findall(r'\{([0-9, ]+)\}', encoded)] == inc
    encoded = re.search(r'^def initialAssignment[^\n]+!\[([0-9, ]+)\]', text, re.MULTILINE)
    initial = tuple(raw['initial_field'])
    assert tuple(1 + int(c) for c in encoded[1].split(',')) == initial
    encoded = re.search(r'^def channels[^\n]+', text, re.MULTILINE).group()
    assert [list(map(int, s.split(','))) for s in re.findall(r'(?<!!)\[([0-9, ]+)\]', encoded)] == [
        c['chain'] for c in raw['chains']]

    def proper(field):
        return all({field[e] for e in star} == {1, 2, 3} for star in stars.values())

    def swap(field, pair, selected):
        return tuple(sum(pair)-c if e in selected else c for e, c in enumerate(field))

    old = old_path_field(path, ports, initial[-6:])
    assert proper(initial) and old is not None and rim(initial[-6:]) is None
    assert [old[edge(path[i], path[i+1])] for i in range(3)] == raw['initial_old_edges']
    full = dict(zip(physical, initial)) | old
    assert all({full[edge(v, w)] for w in ws} == {1, 2, 3} for v, ws in source.items())
    source_edges = sorted(full)
    source_inc = list(map(set, source_edges))
    source_colours = tuple(full[e] for e in source_edges)
    source_components = [components(source_colours, source_inc, pair)
                         for pair in ((1, 2), (1, 3), (2, 3))]
    assert all(len(cs) == 1 and len(cs[0]) == 20 for cs in source_components)

    palettes = {tuple(p[c-1] for c in initial) for p in permutations((1, 2, 3))}
    assert len(palettes) == 6
    preserved, rejected = 0, 0
    for c in sorted(palettes):
        assert proper(c) and old_path_field(path, ports, c[-6:]) is not None
        assert rim(c[-6:]) is None
        for pair in ((1, 2), (1, 3), (2, 3)):
            cs = components(c, inc, pair)
            assert len(cs) == 2
            if c == initial:
                encoded = [x['chain'] for x in raw['chains'] if x['pair'] == list(pair)]
                assert {frozenset(a) for a in cs} == {frozenset(a) for a in encoded}
            for bits in range(1 << len(cs)):
                selected = set().union(*(set(a) for i, a in enumerate(cs) if bits >> i & 1))
                after = swap(c, pair, selected)
                assert proper(after)
                if old_path_field(path, ports, after[-6:]) is not None:
                    preserved += 1
                    assert after in palettes
                else:
                    rejected += 1
    assert preserved == rejected == 36

    c = initial
    for command in raw['repair']:
        pair = tuple(command['pair'])
        selected = set(command['component'])
        assert any(selected == set(a) for a in components(c, inc, pair))
        c = swap(c, pair, selected)
        assert proper(c) and c == tuple(command['field'])
    assert len(raw['repair']) == 1 and old_path_field(path, ports, c[-6:]) is None
    x = raw['literal_rim']
    assert rim(c[-6:]) is not None and len(x) == 9
    completed = dict(zip(edges, c[:21]))
    for i, (_, v) in enumerate(ports):
        completed[edge(vertices[layout[1][i]], v)] = c[21+i]
    for i in range(8):
        completed[edge(vertices[i], vertices[(i+1) % 8])] = x[i]
    completed[edge(vertices[1], vertices[5])] = x[8]
    assert set(completed) == {edge(v, w) for v, ws in target.items() for w in ws}
    assert all({completed[edge(v, w)] for w in ws} == {1, 2, 3} for v, ws in target.items())

    sources = [INPUT, Path(__file__), PROOF, LEAN/'L0PathKempeLift.lean']
    return {
        'kind': 'independent finite program replay',
        'native_endpoints': geometry,
        'ordered_source_path_and_six_distinct_sectors': True,
        'literal_exterior_vertices': 16, 'literal_exterior_edges': 27,
        'same_incidence_and_initial_field_as_Lean': True,
        'one_base_field': True, 'active_chain_certificates': 6,
        'palette_invariant_size': 6,
        'path_preserving_component_unions_checked': preserved,
        'path_leaving_component_unions_checked': rejected,
        'initial_complete_source_component_sizes': [20, 20, 20],
        'unrestricted_literal_repair_switches': 1,
        'repair_exits_smaller_path_domain': True,
        'literal_target_colouring_checked_at_all_vertices': True,
        'native_rotation_geometry_kernel_certified': False,
        'history_search_or_colour_census_used': False,
        'permanently_trapped_class_or_L0_refutation': False,
        'source_hashes': {str(p.relative_to(ROOT)): hashlib.sha256(p.read_bytes()).hexdigest()
                          for p in sources},
    }


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args()
    result = replay()
    if args.check:
        assert json.loads(RECEIPT.read_text()) == result, 'Replay differs from recorded evidence.'
    else:
        RECEIPT.write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps(result, indent=2))
