"""Replay the native twelve-vertex blue core on the retained source.

The original path tip remains outside. The test checks all source darts,
the literal core's internal edges and ports, the actual cyclic return,
closed blue matching, connected outside and both joined RP readings.
It reuses the saved graph and colouring. No colouring or history search
and no universal classwise selection claim are made.
"""
from pathlib import Path
import argparse
import ast
import hashlib
import json
import re

import networkx as nx
from check_branched_constructor_repair import ordered_ports
from check_l0_blue_junction import replay as junction_replay
from check_l0_hexagon_supplier_obstruction import edge
from check_l0_pentagon_trap_extraction import components, proper, stars_of, switched

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
LEAN = ROOT/'lean/mettapedia/Mettapedia/GraphTheory/FourColor'
RECEIPT = HERE/'l0-blue-core-replay.json'


def replay():
    previous = junction_replay()
    given = json.loads((HERE/'l0-red-closing-input.json').read_text())
    raw = json.loads((HERE/given['source_fixture']).read_text())
    rotation = {int(v): list(ws) for v, ws in raw['smaller_rotation'].items()}
    path = given['path']; kept = set(rotation)-set(path)
    original_ports = ordered_ports(rotation, path)
    exterior = sorted({edge(v, w) for v in kept for w in rotation[v] if w in kept})
    exterior += [edge(*p) for p in original_ports]
    values = dict(zip(exterior, given['fields'][1]['initial_field']))
    values.update((edge(path[i], path[i+1]), c) for i, c in enumerate((3, 2, 1)))
    edges = sorted(values); field = tuple(values[e] for e in edges)
    inc = list(map(set, edges)); stars = stars_of(inc)
    assert proper(field, stars)
    R = lambda d: (d[0], rotation[d[0]][(rotation[d[0]].index(d[1])+1) % 3])
    N = lambda d: R(d)[::-1]
    root = tuple(given['root'])
    a = R(root)[::-1]; b = N(a); c = N(b)
    f = R(root[::-1])[::-1]; g = N(f); h = N(g)
    x = R(R(R(R(a))[::-1])); y = R(R(x))[::-1]; z = R(R(y))[::-1]
    bases = [R(R(root)), a, b, c, R(R(root[::-1])), f, g, h, x, y, z, R(R(b))[::-1], R(y)[::-1]]
    frame = previous['trace_vertices']
    assert [d[0] for d in bases] == frame
    core_index = ast.literal_eval(re.search(r'^def coreVertex .* := !(.*)$',
        (LEAN/'L0BlueClosingCore.lean').read_text(), re.M).group(1))
    core = {frame[i] for i in core_index}
    assert len(core) == 12 and frame[10] not in core
    def dart(s):
        d = bases[core_index[s[0]]]
        for _ in range(s[1]): d = R(d)
        return d
    patch = (LEAN/'L0BlueClosingPatch.lean').read_text()
    first = ast.literal_eval(re.search(r'\.inl \(e,false\) => !(\[.*\]) e', patch).group(1))
    second = ast.literal_eval(re.search(r'\.inl \(e,true\) => !(\[.*\]) e', patch).group(1))
    ports = ast.literal_eval(re.search(r'^def port .* := !(.*)$',
        (LEAN/'L0BlueClosingCore.lean').read_text(), re.M).group(1))
    all_slots = first+second+ports
    assert len(all_slots) == len(set(all_slots)) == 36
    assert set(all_slots) == {(v, s) for v in range(12) for s in range(3)}
    internal = {edge(*dart(s)) for s in first}
    assert len(internal) == 14
    assert all(dart(u)[::-1] == dart(v) for u, v in zip(first, second))
    boundary = [dart(s) for s in ports]
    assert set(boundary) == {(v, w) for v in core for w in rotation[v] if w not in core}
    assert [values[edge(*d)] for d in boundary] == [3, 3, 3, 3, 1, 1, 1, 1]
    actual_returns = []
    for d in boundary:
        following = R(d)
        while following[1] in core: following = R(following[::-1])
        actual_returns.append(boundary.index(following))
    assert actual_returns == list(range(1, 8))+[0]
    outside = set(rotation)-core
    graph = nx.Graph((v, w) for v in outside for w in rotation[v] if w in outside)
    graph.add_nodes_from(outside)
    assert nx.is_connected(graph)
    assert all((v in core) == (w in core) for (v, w), colour in values.items() if colour == 2)
    assert all(any(w in outside and values[edge(v, w)] == 2 for w in rotation[v]) for v in outside)
    q_edges = sorted(e for e in edges if set(e) <= outside)+[edge(*d) for d in boundary]
    q_inc = [set(e)&outside for e in q_edges]
    q_field = tuple(values[e] for e in q_edges); q_stars = stars_of(q_inc)
    assert proper(q_field, q_stars)
    mate = list(range(8))
    for part in components(q_field, (1, 3), q_inc, q_stars):
        ends = sorted(i-(len(q_edges)-8) for i in part if i >= len(q_edges)-8)
        assert len(ends) in (0, 2)
        if ends: u, v = ends; mate[u] = v; mate[v] = u
    assert mate == list(range(7, -1, -1))
    X = next(p for p in components(field, (1, 2), inc, stars) if edges.index((18, 19)) in p)
    assert len(X) == 8 and all(set(edges[i]) <= core for i in X)
    partner = switched(field, (1, 2), X)
    H = nx.Graph(); H.add_nodes_from(outside)
    H.add_edges_from(e for e in q_edges[:-8] if values[e] in (1, 3))
    contacts = [d[1] for d in boundary]
    extended = set(rotation)-{frame[i] for i in (1, 8, 9)}
    for state, arcs in zip((field, partner), (((0, 1), (3, 4)), ((0, 3), (1, 2)))):
        joined = H.copy(); joined.add_edges_from((contacts[u], contacts[v]) for u, v in arcs)
        actual = nx.Graph(); actual.add_nodes_from(extended)
        actual.add_edges_from(e for e, colour in zip(edges, state)
                              if set(e) <= extended and colour in (1, 3))
        assert all(nx.has_path(joined, u, v) == nx.has_path(actual, u, v)
                   for u in contacts for v in contacts)
    return {'source_vertices': len(rotation), 'core_vertices': sorted(core),
            'internal_edges': len(internal), 'ordered_ports': boundary, 'boundary_return': actual_returns,
            'outside_vertices': len(outside), 'outside_connected': True, 'old_tip_retained_outside': frame[10],
            'blue_matching_closed_on_both_sides': True, 'source_word': q_field[-8:], 'rp_mate': mate,
            'both_joint_readings_match_actual_source_paths': True,
            'fixture_geometry_and_reading_checks': 'independent program checks',
            'uniform_source_theorem': 'L0BlueClosingNative.marked_pair_outside',
            'original_six_port_lock_transport_kernel_proved': False,
            'new_graph_inputs': 0, 'new_colouring_models': 0, 'universal_L0_proved_or_refuted': False,
            'input_sha256': hashlib.sha256((HERE/'l0-red-closing-input.json').read_bytes()).hexdigest(),
            'script_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check', action='store_true')
    encoded = json.dumps(replay(), indent=2, sort_keys=True)+'\n'
    if parser.parse_args().check:
        assert RECEIPT.read_text() == encoded, 'stale blue core receipt'
    else:
        RECEIPT.write_text(encoded)
    print('Blue core replay passed: actual12vertex core, ordered8ports, retained tip, '
          'closed blue matching, connected outside and both joint readings. Classwise selection remains open.')


if __name__ == '__main__':
    main()
