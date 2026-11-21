#!/usr/bin/env python3
"""Replay one obstruction to automatic pairing after joint ear deletion.

This checks actual source faces, rotations, degrees and strict dart loss.
It makes no claim about original five/six source reachability or colouring.
"""
from itertools import combinations
import json
import re
from pathlib import Path
import networkx as nx

from check_supplied_fan_geometry import native


def model(faces):
    return native(sorted({v for f in faces for v in f}), faces)


def check_lean_control_geometry(fixture):
    """Match the Lean literal stars to this fixture, with no colour search."""
    path = Path(__file__).resolve().parents[3] / (
        'lean/fourcolor-classical/MettapediaFourColor/MixedDiamondControlData.lean')
    code = path.read_text()

    def rows(name, count):
        section = code.split(f'def {name}Bytes ', 1)[1].split(f'def {name}Star ', 1)[0]
        answer = [[] for _ in range(count)]
        for v, ns in re.findall(r'\| (\d+) => ByteArray.mk #\[([^]]*)\]', section):
            answer[int(v)] = [int(x) for x in ns.split(',') if x.strip()]
        return answer

    faces = [tuple(f) for f in fixture['faces']]
    m = model(faces)
    source_ids = sorted(m['graph'])
    source_index = {v: i for i, v in enumerate(source_ids)}
    assert rows('source', 27) == [[source_index[w] for w in m['rings'][v]]
                                 for v in source_ids]
    for ear in fixture['ears']:
        faces = [f for f in faces if ear not in f]+[tuple(reversed(m['rings'][ear]))]
    m = model(faces)
    inner = set(fixture['diamond']['centres']) | set(fixture['diamond']['tips'])
    outside = sorted(set(m['graph'])-inner)
    index = {v: i for i, v in enumerate(outside)}
    assert rows('exterior', 21) == [[index[w] for w in m['rings'][v] if w not in inner]
                                  for v in outside]
    a, b = fixture['diamond']['centres']
    border = fixture['diamond']['ordered_boundary']
    q = {v: v for v in m['graph']}
    q.update({border[0]: a, border[2]: a, border[4]: b, border[6]: b})
    faces = [tuple(q[v] for v in f) for f in faces]
    faces = [f for f in faces if len(set(f)) == 3]
    m = model(faces)

    def ear(v):
        nonlocal faces, m
        assert m['graph'].degree(v) == 3
        faces = [f for f in faces if v not in f]+[tuple(reversed(m['rings'][v]))]
        m = model(faces)

    def canonical(v):
        return border[0] if v == a else border[4] if v == b else v

    def actual_rows():
        inverse = {canonical(v): v for v in m['graph']}
        return [[index[canonical(w)] for w in m['rings'][inverse[v]]]
                if v in inverse else [] for v in outside]

    for tip in fixture['diamond']['tips']:
        ear(tip)
    stages = [actual_rows()]
    for kind, v, pair in [('ear', 103, None), ('ear', 107, None),
                          ('fold', 102, (2, 115)), ('fold', 108, (6, 109)),
                          ('ear', 101, None), ('fold', 100, (1, 111))]:
        if kind == 'ear':
            ear(v)
        else:
            left, right = pair
            ring = m['rings'][v]
            assert len(ring) == 4 and (ring.index(left)-ring.index(right)) % 4 == 2
            assert not m['graph'].has_edge(left, right)
            q = {u: left if u in (v, right) else u for u in m['graph']}
            faces = [tuple(q[u] for u in f) for f in faces]
            faces = [f for f in faces if len(set(f)) == 3]
            m = model(faces)
        stages.append(actual_rows())
    section = code.split('def stageBytes ', 1)[1].split('def stageStar ', 1)[0]
    expected = [[[] for _ in range(21)] for _ in range(7)]
    for s, v, ns in re.findall(r'\| (\d+), (\d+) => ByteArray.mk #\[([^]]*)\]', section):
        expected[int(s)][int(v)] = [int(x) for x in ns.split(',') if x.strip()]
    assert expected == stages
    terminal = sorted(m['graph'], key=lambda v: index[canonical(v)])
    ti = {v: i for i, v in enumerate(terminal)}
    assert rows('terminal', 10) == [[ti[w] for w in m['rings'][v]] for v in terminal]
    return dict(source_stars=27, exterior_stars=21, terminal_stars=10,
                continuation_stages=7, all_cyclic_geometry_rows_match=True,
                colouring_tables_used=False)


def diamond_disk_geometry(faces, diamond):
    """Recognize the actual exterior and the canonical contracted graph."""
    m = model(faces)
    interior = set(diamond['centres']) | set(diamond['tips'])
    h = m['graph'].subgraph(set(m['graph'])-interior).copy()
    assert nx.is_connected(h)
    rows = {v: [w for w in m['rings'][v] if w in h] for v in h}
    assert all(rows.values())
    rho = {(v, w): (v, ns[(i+1) % len(ns)])
           for v, ns in rows.items() for i, w in enumerate(ns)}
    phi = {d: rho[(d[1], d[0])] for d in rho}
    unseen = set(phi)
    cycles = []
    while unseen:
        start = min(unseen)
        d = start
        cycle = []
        while d not in cycle:
            cycle.append(d)
            d = phi[d]
        assert d == start
        unseen -= set(cycle)
        cycles.append(cycle)
    outer, = [c for c in cycles if len(c) != 3]
    border = diamond['ordered_boundary']
    order = [d[0] for d in outer]
    assert len(order) == 8
    assert any(order == border[i:]+border[:i] for i in range(8))
    assert len(h)-h.number_of_edges()+len(cycles) == 2
    q = {v: border[0] if v == border[2] else
         border[4] if v == border[6] else v for v in h}
    assert all(q[a] != q[b] for a, b in h.edges())
    contracted = nx.Graph()
    contracted.add_nodes_from(set(q.values()))
    contracted.add_edges_from((q[a], q[b]) for a, b in h.edges())
    contracted.add_edge(border[0], border[4])
    a, b = diamond['centres']
    projection = {v: v for v in m['graph']}
    projection.update({border[0]: a, border[2]: a,
                       border[4]: b, border[6]: b})
    mapped = [tuple(projection[v] for v in f) for f in faces]
    reduced_faces = [f for f in mapped if len(set(f)) == 3]
    reduced = model(reduced_faces)
    for tip in diamond['tips']:
        assert reduced['graph'].degree(tip) == 3
        reduced_faces = [f for f in reduced_faces if tip not in f]
        reduced_faces.append(tuple(reversed(reduced['rings'][tip])))
        reduced = model(reduced_faces)
    correspondence = {v: border[0] if v == a else
                      border[4] if v == b else v for v in reduced['graph']}
    identified = nx.relabel_nodes(reduced['graph'], correspondence)
    assert set(identified) == set(contracted)
    assert {frozenset(e) for e in identified.edges()} == {
        frozenset(e) for e in contracted.edges()}
    return dict(exterior_vertices=len(h), exterior_darts=len(rho),
                actual_boundary_order=order, ordered_boundary_up_to_rotation=True,
                interior_triangles=len(cycles)-1, exact_disk_euler=True,
                no_collapsed_exterior_edge=True,
                contracted_range_vertices=len(contracted),
                contracted_actual_darts=len(reduced['source']),
                canonical_contracted_graph_matches_native=True,
                literal_Lean_root='FourColor.MixedDiamondControlReconstruction.colourable',
                this_check_is_independent_program_replay=True)


def compound_admission(faces, ears):
    """Replay the specified diamond and all subsequent low-star operations.

    Ear and four-fold edge checks certify transport of every complete
    output field through those steps. The corresponding complete Lean
    reconstruction is checked separately; this replay does not run Lean.
    """
    m = model(faces)
    initial_darts = len(m['source'])
    trace = []

    def record(kind, before, **operation):
        g = m['graph']
        trace.append(dict(operation=kind, **operation, vertices=len(g),
                          actual_dart_drop=before-len(m['source']),
                          exceptional_vertices={str(v): d for v, d in sorted(g.degree())
                                                if d > 6},
                          odd_outside=sum(d % 2 for v, d in g.degree() if v != 0)))

    def ear(v):
        nonlocal m, faces
        before = len(m['source'])
        old = m['graph']
        assert old.degree(v) == 3
        faces = [f for f in faces if v not in f]
        faces.append(tuple(reversed(m['rings'][v])))
        m = model(faces)
        assert before-len(m['source']) == 6
        assert set(m['graph']) == set(old)-{v}
        assert all(m['graph'].has_edge(a, b) for a, b in old.edges()
                   if v not in (a, b))
        record('three_star_deletion', before, vertex=v)

    def fold(v, a, c):
        nonlocal m, faces
        before = len(m['source'])
        old = m['graph']
        ring = m['rings'][v]
        assert len(ring) == 4
        assert (ring.index(a)-ring.index(c)) % 4 == 2
        assert not old.has_edge(a, c)
        q = {u: a if u in (v, c) else u for u in old}
        mapped = [tuple(q[u] for u in f) for f in faces]
        faces = [f for f in mapped if len(set(f)) == 3]
        m = model(faces)
        assert before-len(m['source']) == 12
        assert set(m['graph']) == set(old)-{v, c}
        assert q[a] == q[c]
        assert all(q[x] != q[y] and m['graph'].has_edge(q[x], q[y])
                   for x, y in old.edges() if v not in (x, y))
        record('four_star_fold', before, vertex=v, opposite_pair=[a, c])

    for v in ears:
        ear(v)
    before = len(m['source'])
    groups = [{3, 104, 114}, {5, 106, 112}]
    assert all(nx.is_connected(m['graph'].subgraph(group))
               for group in groups)
    q = {v: v for v in m['graph']}
    q.update({3: 104, 114: 104, 5: 106, 112: 106})
    mapped = [tuple(q[v] for v in f) for f in faces]
    faces = [f for f in mapped if len(set(f)) == 3]
    m = model(faces)
    assert before-len(m['source']) == 24
    assert q[104] != q[106] and m['graph'].has_edge(q[104], q[106])
    record('joint_diamond_contract', before)
    for v in (4, 103, 105, 107):
        ear(v)
    assert trace[-1]['exceptional_vertices'] == {'0': 7, '104': 7}
    fold(102, 2, 115)
    fold(108, 6, 109)
    ear(101)
    fold(100, 1, 111)
    g = m['graph']
    assert len(g) == 10 and len(m['source']) == 48
    assert all(d <= 6 for v, d in g.degree() if v != 0)
    assert all(d >= 5 for v, d in g.degree() if v != 0 and v not in g[0])
    assert sum(d % 2 for v, d in g.degree() if v != 0) == 5
    return dict(status='program_checked_one_compound_admission_control',
                trace=trace, final_vertices=len(g), final_darts=len(m['source']),
                final_core_degree=g.degree(0), final_odd_outside=5,
                actual_dart_drop=initial_darts-len(m['source']),
                closed_seven_odd_domain_hypotheses=True,
                ear_and_fold_shared_field_edge_checks=True,
                literal_Lean_root='FourColor.MixedDiamondControlReconstruction.colourable',
                original_source_reachability_proved=False,
                universal_supply_proved=False, this_check_is_independent_program_replay=True)


def main():
    path = Path(__file__).with_name('mixed-wheel-supply-obstruction.json')
    fixture = json.loads(path.read_text())
    faces = [tuple(f) for f in fixture['faces']]
    source = model(faces)
    G = source['graph']; core = fixture['core']; ears = set(fixture['ears'])
    assert len(G) == 27 and len(source['source']) == 150
    assert G.degree(core) == 10
    assert ears == {v for v in G if v != core and G.degree(v) == 3}
    assert len(ears) == 2
    assert all(G.degree(v) in (3, 5, 6) for v in G if v != core)
    assert sum(G.degree(v) % 2 for v in G if v != core) == 12
    assert all(G.degree(v) >= 5 for v in G if v != core and v not in G[core])
    assert all(core in G[e] and all(G.degree(v) == 6 for v in G[e] if v != core)
               for e in ears)
    assert all(not ((set(G[a]) & set(G[b]))-{core}) for a, b in combinations(ears, 2))
    rim = source['rings'][core]
    assert all(not (rim[i] in ears and rim[(i+2) % len(rim)] in ears)
               for i in range(len(rim)))
    # All scalar conditions of the sparse saturated residual hold.
    assert 1 <= len(ears) <= 5
    assert len(ears)+7 <= 12 and G.degree(core) == 2*len(ears)+6 <= 16
    assert 12 != len(ears)+6
    kept_faces = [f for f in faces if not ears.intersection(f)]
    for e in sorted(ears):
        kept_faces.append(tuple(reversed(source['rings'][e])))
    target = model(kept_faces)
    H = target['graph']
    assert set(H) == set(G)-ears
    assert len(source['source'])-len(target['source']) == 6*len(ears)
    assert H.degree(core) == 8
    assert all(H.degree(v) in (5, 6) for v in H if v != core)
    # The simultaneous source quotient maps every removed ear into the core.
    project = {v: core if v in ears else v for v in G}
    projected_edges = {frozenset((project[u], project[v])) for u, v in G.edges
                       if project[u] != project[v]}
    assert projected_edges == {frozenset(edge) for edge in H.edges}
    assert all(project[v] == v for v in H)
    assert nx.is_connected(G.subgraph({core, *ears}))
    old_darts = {(u, v) for u in G for v in G[u]}
    kept_darts = {(u, v) for u in H for v in H[u]}
    assert kept_darts <= old_darts
    assert all((v, u) in kept_darts for u, v in kept_darts)
    assert len(H)-H.number_of_edges()+len(target['triangles']) == 2
    joint_source_quotient = dict(exact_graph_image=True, connected_core_fibre=True,
                                retained_labels_exact=True, actual_dart_injection=True,
                                dart_reversal_preserved=True, spherical_euler=True,
                                target_vertices=len(H), target_darts=len(target['source']),
                                actual_dart_drop=len(old_darts)-len(kept_darts),
                                original_five_six_source_reachability_proved=False)
    five_positions = [i for i, v in enumerate(target['rings'][core]) if H.degree(v) == 5]
    assert len(five_positions) == 5
    # Exhaust the eight cyclic positions, not a class of outside graphs.
    valid_pairings = 0
    for bits in range(1 << 8):
        pairs = {i for i in range(8) if bits & (1 << i)}
        if any((i+1) % 8 in pairs for i in pairs):
            continue
        covered = pairs | {(i+1) % 8 for i in pairs}
        assert len(covered) == 2*len(pairs)
        if covered == set(five_positions):
            valid_pairings += 1
    assert valid_pairings == 0
    # The unmatched part supplies the complete existing diamond geometry.
    diamond = fixture['diamond']
    a, b = diamond['centres']; lower, upper = diamond['tips']
    border = diamond['ordered_boundary']
    assert len(set(border)) == 8
    assert all(v not in border for v in (a, b, lower, upper))
    assert H.has_edge(a, b) and not H.has_edge(lower, upper)
    assert H.degree(a) == H.degree(b) == 6
    assert H.degree(lower) == H.degree(upper) == 5
    expected = {a: {border[i] for i in (0, 1, 2)} | {b, lower, upper},
                lower: {border[i] for i in (2, 3, 4)} | {a, b},
                b: {border[i] for i in (4, 5, 6)} | {a, lower, upper},
                upper: {border[i] for i in (6, 7, 0)} | {a, b}}
    assert all(set(H[v]) == neighbours for v, neighbours in expected.items())
    assert all(H.has_edge(border[i], border[(i+1) % 8]) for i in range(8))
    disk = diamond_disk_geometry(kept_faces, diamond)
    geometry = check_lean_control_geometry(fixture)
    compound = compound_admission([tuple(f) for f in fixture['faces']], sorted(ears))
    print(json.dumps(dict(status='passed', source_vertices=len(G), source_darts=150,
                          native_core_degree=10, isolated_ears=2, odd_outside=12,
                          actual_ear_dart_drop=12, post_ear_core_degree=8,
                          joint_source_ear_quotient=joint_source_quotient,
                          degree_five_rim_positions=5, compatible_pairings=0,
                          exact_eight_port_diamond=True,
                          diamond_exterior_disk=disk,
                          literal_geometry_matches_Lean=geometry,
                          compound_admission=compound,
                          original_source_reachability_proved=False,
                          colourability_refuted=False), sort_keys=True))


if __name__ == '__main__':
    main()
