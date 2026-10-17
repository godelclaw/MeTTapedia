"""Replay a shared blue-window lens and its single-contact exchange.

One already retained source and field are used. Native geometry and the
final rim reconstruction are program checks. The matched Lean fixture
certifies the whole components, strict growth and fixed original path;
the universal native selection theorem remains open.
"""
from itertools import product
from pathlib import Path
import argparse
import ast
import hashlib
import json
import re

import networkx as nx
from check_branched_constructor_repair import expanded_layout, insert, ordered_ports
from check_l0_hexagon_supplier_obstruction import edge, native
from check_l0_pentagon_trap_extraction import components, proper, stars_of, switched
from check_l0_two_phase_selection import ready, rim_colours

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
INPUT = HERE/'l0-red-closing-input.json'
PROOF = ROOT/'lean/mettapedia/Mettapedia/GraphTheory/FourColor/L0SingleContactGrowthExample.lean'
RECEIPT = HERE/'l0-blue-junction-replay.json'
PAIRS = ((1, 2), (1, 3), (2, 3))


def all_phases_miss(field, incidence, stars):
    for pair in PAIRS:
        parts = components(field, pair, incidence, stars)
        for bits in product((False, True), repeat=len(parts)):
            selected = frozenset().union(*(p for p, b in zip(parts, bits) if b))
            if ready(switched(field, pair, selected)[-6:]):
                return False
    return True


def replay():
    given = json.loads(INPUT.read_text())
    source = HERE/given['source_fixture']
    assert hashlib.sha256(source.read_bytes()).hexdigest() == given['source_sha256']
    raw = json.loads(source.read_text())
    old = {int(v): list(ws) for v, ws in raw['smaller_rotation'].items()}
    path = given['path']
    ports = ordered_ports(old, path)
    target, _ = insert(old, path, ports, expanded_layout(path, ports))
    geometry = [native(old), native(target)]
    kept = set(old)-set(path)
    exterior = sorted({edge(v, w) for v in kept for w in old[v] if w in kept})
    exterior += [edge(*p) for p in ports]
    incidence = [set(e)&kept for e in exterior]
    stars = stars_of(incidence)
    record = next(r for r in given['fields'] if r['closing_colour'] == 'blue')
    field = tuple(record['initial_field'])
    assert proper(field, stars) and field[-6:] == (2, 3, 3, 2, 1, 1)
    X = next(p for p in components(field, (1, 2), incidence, stars) if len(exterior)-6 in p)
    partner = switched(field, (1, 2), X)
    assert all_phases_miss(field, incidence, stars)
    assert all_phases_miss(partner, incidence, stars)

    values = dict(zip(exterior, field))
    values.update((edge(path[i], path[i+1]), c) for i, c in enumerate((3, 2, 1)))
    edges = sorted(values)
    full_inc = [set(e) for e in edges]
    full_stars = stars_of(full_inc)
    full_field = tuple(values[e] for e in edges)
    assert proper(full_field, full_stars)
    rotation = lambda d: (d[0], old[d[0]][(old[d[0]].index(d[1])+1) % 3])
    following = lambda d: rotation(d)[::-1]
    root = tuple(given['root'])
    a = rotation(root)[::-1]; b = following(a); c = following(b)
    f = rotation(root[::-1])[::-1]; g = following(f); h = following(g)
    x = rotation(rotation(rotation(rotation(a))[::-1]))
    y = rotation(rotation(x))[::-1]; z = rotation(rotation(y))[::-1]
    bases = [rotation(rotation(root)), a, b, c, rotation(rotation(root[::-1])), f, g, h,
             x, y, z, rotation(rotation(b))[::-1], rotation(y)[::-1]]
    vertices = [d[0] for d in bases]
    assert vertices == [21, 22, 18, 19, 20, 27, 26, 25, 23, 12, 13, 44, 51]
    assert values[edge(*rotation(rotation(bases[11])))] == 2

    slots = [(7, 2), (6, 2), (5, 2), (3, 2), (11, 1), (12, 2), (10, 1), (10, 2), (8, 0)]
    boundary = []
    for v, steps in slots:
        dart = bases[v]
        for _ in range(steps):
            dart = rotation(dart)
        boundary.append(dart)
    shore = set(vertices)
    assert all(set(exterior[i]) <= shore for i in X)
    assert set(boundary) == {(u, v) for u in shore for v in old[u] if v not in shore}
    returns = []
    dart = boundary[0]
    while dart not in returns:
        returns.append(dart)
        dart = rotation(dart)
        while dart[1] in shore:
            dart = rotation(dart[::-1])
    assert dart == boundary[0] and len(returns) == len(boundary)
    assert returns == boundary or returns == boundary[:1]+boundary[:0:-1]
    outside = set(old)-shore
    q_edges = sorted(e for e in edges if set(e) <= outside)+[edge(*d) for d in boundary]
    q_inc = [set(e)&outside for e in q_edges]
    q_field = tuple(values[e] for e in q_edges)
    q_stars = stars_of(q_inc)
    assert proper(q_field, q_stars) and q_field[-9:] == (3, 3, 3, 3, 1, 1, 3, 2, 1)
    mate = list(range(9))
    for part in components(q_field, (1, 3), q_inc, q_stars):
        ends = sorted(e-(len(q_edges)-9) for e in part if e >= len(q_edges)-9)
        assert len(ends) in (0, 2)
        if ends:
            u, v = ends; mate[u] = v; mate[v] = u
    assert mate == [8, 6, 5, 4, 3, 2, 1, 7, 0]
    contact = [0, 1, 2, 3, 4, 5, 6, 8]
    assert [contact.index(mate[p]) for p in contact] == list(range(7, -1, -1))
    H = nx.Graph()
    H.add_nodes_from(outside)
    H.add_edges_from(e for e in q_edges[:-9] if values[e] in (1, 3))
    contacts = [boundary[p][1] for p in contact]
    joined = []
    for arcs in (((0, 1), (3, 4)), ((0, 3), (1, 2))):
        J = H.copy(); J.add_edges_from((contacts[u], contacts[v]) for u, v in arcs)
        joined.append(J)
    for i, state in enumerate((field, partner)):
        actual = nx.Graph()
        actual.add_nodes_from(kept)
        actual.add_edges_from(e for e, colour in zip(exterior[:-6], state[:-6]) if colour in (1, 3))
        assert all(nx.has_path(actual, u, v) == nx.has_path(joined[i], u, v)
                   for u in contacts for v in contacts)
        native_pairs = []
        for part in components(state, (1, 3), incidence, stars):
            ends = tuple(sorted(e-(len(exterior)-6) for e in part if e >= len(exterior)-6))
            if ends:
                assert len(ends) == 2
                native_pairs.append(ends)
        assert set(native_pairs) == ({(1, 5), (2, 4)} if i == 0 else {(0, 4), (1, 2)})
    assert all(nx.has_path(joined[i], contacts[u], contacts[v])
               for i, pairs in enumerate((((2, 5), (6, 7)), ((4, 7), (5, 6)))) for u, v in pairs)
    assert [i for i, v in enumerate(contacts) if nx.has_path(joined[0], contacts[3], v)] == [3, 4]

    contact_edge = edges.index((18, 19))
    old_component = next(p for p in components(full_field, (1, 2), full_inc, full_stars)
                         if contact_edge in p)
    cross_component = next(p for p in components(full_field, (1, 3), full_inc, full_stars)
                           if contact_edge in p)
    assert {edges[i] for i in old_component} == {exterior[i] for i in X}
    assert old_component & cross_component == {contact_edge}
    assert len(old_component) == len(cross_component) == 8
    assert all(set(edges[i]).isdisjoint(path) for i in cross_component)
    after = switched(full_field, (1, 3), cross_component)
    left = edges.index((18, 22))
    grown = next(p for p in components(after, (1, 2), full_inc, full_stars) if left in p)
    assert len(grown) == 40 and old_component-{contact_edge} <= grown
    assert {edges.index((18, 44)), edges.index((19, 33))} <= grown
    current = tuple(after[edges.index(e)] for e in exterior)
    assert current[-6:] == field[-6:] and proper(current, stars)
    final_component = next(p for p in components(current, (1, 2), incidence, stars)
                           if len(exterior)-6 in p)
    final = switched(current, (1, 2), final_component)
    assert len(final_component) == 13 and final[-6:] == (1, 3, 3, 1, 1, 1)
    rim = rim_colours(final[-6:])
    assert proper(final, stars) and ready(final[-6:]) and rim is not None
    owners = [target[v][old[v].index(u)] for u, v in ports]
    cycle = [owners[0], None, owners[1], owners[2], owners[3], None, owners[4], owners[5]]
    extra = set(target)-kept-set(owners)
    cycle[1] = next(v for v in extra if cycle[0] in target[v] and cycle[2] in target[v])
    cycle[5] = next(v for v in extra if v != cycle[1])
    full = dict(zip(exterior[:-6], final[:-6]))
    full.update((edge(owners[i], ports[i][1]), final[-6+i]) for i in range(6))
    full.update((edge(cycle[i], cycle[(i+1) % 8]), rim[i]) for i in range(8))
    full[edge(cycle[1], cycle[5])] = rim[8]
    assert set(full) == {edge(v, w) for v, ws in target.items() for w in ws}
    assert all({full[edge(v, w)] for w in ws} == {1, 2, 3} for v, ws in target.items())

    text = PROOF.read_text()
    def literal(name):
        value = re.search(r'^def '+name+r'\b.*? := (.*)$', text, re.M).group(1)
        return ast.literal_eval(value.removeprefix('!'))
    vp = {v: i for i, v in enumerate(sorted(old))}
    assert literal('originalVertices') == sorted(old)
    assert literal('inc') == [{vp[v] for v in e} for e in edges]
    assert literal('colours') == [c-1 for c in full_field]
    near = [set().union(*(full_stars[v] for v in e))-{i} for i, e in enumerate(edges)]
    assert literal('neighbours') == [tuple(sorted(j for j in near[i] if full_field[j] in (1, 2)))
                                     if full_field[i] in (1, 2) else (0, 0)
                                     for i in range(len(edges))]
    for name, part in [('oldChain', old_component), ('crossChain', cross_component), ('grownChain', grown)]:
        chain = literal(name)
        assert len(chain) == len(set(chain)) and set(chain) == part
        assert all(set(edges[u]) & set(edges[v]) for u, v in zip(chain, chain[1:]+chain[:1]))
    assert literal('oldPath') == {vp[v] for v in path}
    for name, e in [('contact', (18, 19)), ('left', (18, 22)), ('right', (19, 20)),
                    ('firstNew', (18, 44)), ('secondNew', (19, 33))]:
        assert literal(name) == edges.index(e)
    return {'native_endpoints': geometry, 'trace_vertices': vertices, 'nine_ordered_darts': boundary,
            'shared_outside_rp_mate': mate, 'both_attached_networks_match_actual_reachability': True,
            'initial_and_marked_partner_miss_every_current_pair_phase': True,
            'whole_cycles': [len(old_component), len(cross_component)], 'sole_contact': edges[contact_edge],
            'source_marked_component_sizes': [len(old_component), len(grown)],
            'original_path_and_ports_fixed': True, 'finishing_current_component_edges': len(final_component),
            'final_word': final[-6:], 'literal_rim': rim, 'literal_larger_colouring_checked': True,
            'lean_fixture_literals_matched': True, 'native_geometry_kernel_fixture': False,
            'new_graph_inputs': 0, 'new_colouring_models': 0, 'universal_L0_proved_or_refuted': False,
            'input_sha256': hashlib.sha256(INPUT.read_bytes()).hexdigest(),
            'proof_sha256': hashlib.sha256(PROOF.read_bytes()).hexdigest(),
            'script_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check', action='store_true')
    result = replay()
    encoded = json.dumps(result, indent=2, sort_keys=True)+'\n'
    if parser.parse_args().check:
        assert RECEIPT.read_text() == encoded, 'stale blue junction receipt'
    else:
        RECEIPT.write_text(encoded)
    print('Blue junction replay passed: shared outside lens, actual 8-to-40 component growth, '
          'fixed old path, and literal native rim repair. Universal selection remains open.')


if __name__ == '__main__':
    main()
