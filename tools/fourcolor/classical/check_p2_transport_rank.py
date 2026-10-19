"""Separate immediate marked-area cost from successful P2 relocation.

A paired annulus is glued around one unchanged six-port face. An explicit
colouring and its reflected copy retain the three actual switches and all
three boundary matchings at all four stages. The new site is still inside
the old marked region, with the same seven-edge ear, but area increases
from eight to twelve. One further actual closed component reduces the
target to seven or four faces. These are independent checks on actual
rotations. Three saved source variants resist this closed output phase,
but all four have an actual Ready exit and reconstruct the whole original
colouring. These are not new Lean theorems or trapped counterexamples.
"""
from pathlib import Path
from types import SimpleNamespace
import argparse
import hashlib
import json

import networkx as nx

import check_p2_defect_relocation as fixed
from check_branched_constructor_repair import edge, class_check, old_path_field, insert, expanded_layout
from check_branched_corner_supply import identify
from check_l0_facial_history_obstruction import components
from check_l0_two_phase_selection import ready, rim_colours
from check_p2_internal_six import admission_checks
from check_p2_structural_inputs import occurrence, patterns
from fullerene_patch_replacements import same_rotation

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
RECEIPT = HERE / 'p2-transport-rank-measurements.json'
PAIRS = ((1, 2), (2, 3), (1, 3))
ROOTS = (0, 2, 1)


def packet():
    reference = fixed.replay()
    raw = json.loads(fixed.INPUT.read_text())
    G = {int(v): ns for v, ns in raw['larger_rotation'].items()}
    Hs = {int(v): ns for v, ns in raw['smaller_rotation'].items()}
    rebuilt, sv = insert(Hs, raw['path'], raw['ports'], expanded_layout(raw['path'], raw['ports']))
    assert rebuilt == G
    _, faces, _ = class_check(G)
    S = set(sv)
    T = {v for f in reference['geometric_site_faces'] for v, _ in faces[f]}
    for mirror in (False, True):
        reading = identify(G, T, fixed.canonical_piece(mirror))
        if reading:
            break
    assert reading and not S & T
    Ht, path, ports = fixed.reduce_at(G, reading, mirror)
    first = set(raw['return_history'][0]['chain'])
    field = tuple(3-c if i in first else c for i, c in enumerate(raw['initial_field']))
    assert field[-6:] == fixed.D
    layout = expanded_layout(raw['path'], raw['ports'])
    source_ports = [(sv[layout[1][p]], w) for p, (_, w) in enumerate(raw['ports'])]
    target_ports = list(map(tuple, reading['ordered_ports']))
    values = dict(zip(map(tuple, raw['exterior_edges']), field))
    values.update({edge(*e): field[-6+p] for p, e in enumerate(source_ports)})
    whole = dict(zip(map(tuple, raw['exterior_edges']), field))
    whole.update(old_path_field(raw['path'], raw['ports'], fixed.D))
    return SimpleNamespace(G=G, Hs=Hs, Ht=Ht, S=S, T=T, sv=sv, reading=reading,
        source_path=tuple(raw['path']), source_small_ports=list(map(tuple, raw['ports'])),
        target_path=path, target_small_ports=ports, source_ports=source_ports,
        target_ports=target_ports, old_ports=list(map(lambda e: edge(*e), source_ports)),
        new_ports=list(map(lambda e: edge(*e), target_ports)), values=values, whole=whole)


def common_data(p, G):
    outside = set(G)-p.S-p.T
    edges = sorted({edge(v, w) for v, ns in G.items() for w in ns
                    if not ({v, w} <= p.S or {v, w} <= p.T)})
    return edges, [set(e) & outside for e in edges], outside


def history(p, G, initial):
    edges, incidence, outside = common_data(p, G)
    assert set(initial) == set(edges)
    field = tuple(initial[e] for e in edges)
    old = [edges.index(e) for e in p.old_ports]
    new = [edges.index(e) for e in p.new_ports]
    stages, trace = [dict(zip(edges, field))], []
    for pair, root in zip(PAIRS, ROOTS):
        chosen, = [part for part in components(field, incidence, pair) if old[root] in part]
        old_contacts = [i for i, e in enumerate(old) if e in chosen]
        new_contacts = [i for i, e in enumerate(new) if e in chosen]
        field = tuple(sum(pair)-c if i in chosen else c for i, c in enumerate(field))
        values = dict(zip(edges, field))
        assert all({values[e] for e in edges if v in e} == {1, 2, 3} for v in outside)
        stages.append(values)
        trace.append(dict(pair=pair, old_contact=old_contacts, new_contact=new_contacts))
    assert [r['old_contact'] for r in trace] == [[0], [2], [1]]
    assert [r['new_contact'] for r in trace] == [[1], [3], [0]]
    return stages, trace


def paired_annulus(rotation, walk, blocks):
    x, y, u, v, z = blocks
    cap, n = set(walk), len(walk)
    outer = []
    for i, a in enumerate(walk):
        other, = [b for b in rotation[a] if b not in cap]
        star = [walk[(i-1) % n], walk[(i+1) % n], other]
        assert any(rotation[a] == star[j:]+star[:j] for j in range(3))
        outer.append(other)
    result = {a: list(ns) for a, ns in rotation.items() if a not in cap}
    for i, a in enumerate(outer):
        result[a][result[a].index(walk[i])] = x[i]
    for i in range(n):
        result[x[i]] = [y[(i-1) % n], y[i], outer[i]]
        result[y[i]] = [x[i], u[i], x[(i+1) % n]]
        result[u[i]] = [v[(i-1) % n], v[i], y[i]]
        result[v[i]] = [u[i], z[i], u[(i+1) % n]]
        result[z[i]] = [z[(i-1) % n], z[(i+1) % n], v[i]]
    class_check(result)
    return result, outer


def annulus_field(walk, outer, blocks, old_field):
    """Compose one explicit annulus with its reflected colour witness."""
    x, y, u, v, z = blocks
    n = len(walk)
    word = [old_field[edge(a, b)] for a, b in zip(walk, outer)]
    assert word == [1, 1, 3, 2, 2, 3]
    left, right = [], []
    for i, c in enumerate(word):
        a, b = sorted({1, 2, 3}-{c})
        if 3 >> i & 1:
            a, b = b, a
        left.append(a)
        right.append(b)
    radial = [right[i] ^ left[(i+1) % n] for i in range(n)]
    assert 0 not in radial
    values = {}
    for i in range(n):
        values[edge(x[i], outer[i])] = word[i]
        values[edge(x[i], y[(i-1) % n])] = left[i]
        values[edge(x[i], y[i])] = right[i]
        values[edge(y[i], u[i])] = radial[i]
        values[edge(u[i], v[i])] = left[(i+1) % n]
        values[edge(u[i], v[(i-1) % n])] = right[i]
        values[edge(v[i], z[i])] = word[(i+1) % n]
        values[edge(z[i], z[(i+1) % n])] = old_field[
            edge(walk[(i+1) % n], walk[(i+2) % n])]
    return values


def profile(rotation, inside, contacts, field):
    edges = sorted({edge(a, b) for a in inside for b in rotation[a]})
    incidence = [set(e) & inside for e in edges]
    positions = [edges.index(edge(*e)) for e in contacts]
    colours = tuple(field[e] for e in edges)
    matchings, closed = [], []
    for pair in ((1, 2), (1, 3), (2, 3)):
        mate, circles = list(range(len(contacts))), 0
        for part in components(colours, incidence, pair):
            ps = [i for i, e in enumerate(positions) if e in part]
            assert len(ps) in (0, 2)
            if ps:
                a, b = ps
                mate[a], mate[b] = b, a
            else:
                circles += 1
        matchings.append(mate)
        closed.append(circles)
    return dict(word=[colours[e] for e in positions], matchings=matchings), closed


def complete_fields(p, stages, source_full):
    values = dict(stages[-1])
    assert tuple(values[e] for e in p.old_ports) == (2, 1, 2, 2, 1, 2)
    word = tuple(values[e] for e in p.new_ports)
    assert word == (1, 2, 1, 2, 3, 3) and not ready(word)
    rim = (3, 2, 3, 1, 3, 2, 3, 1, 1)
    for i in range(8):
        values[edge(p.sv[i], p.sv[(i+1) % 8])] = rim[i]
    values[edge(p.sv[1], p.sv[5])] = rim[8]
    seams = {edge(*a): edge(*b) for a, b in zip(p.target_ports, p.target_small_ports)}
    target = {seams.get(e, e): c for e, c in values.items()}
    target.update(old_path_field(p.target_path, p.target_small_ports, word))
    for rotation, field in ((p.Hs, source_full), (p.Ht, target)):
        assert set(field) == {edge(a, b) for a, ns in rotation.items() for b in ns}
        assert all({field[edge(a, b)] for b in ns} == {1, 2, 3}
                   for a, ns in rotation.items())
    return target


def marked_data(p, source, target):
    old = fixed.marked_area(p.Hs, source, p.source_path, p.source_small_ports, True)
    palette = {1: 2, 2: 1, 3: 3}
    final = {e: palette[c] for e, c in target.items()}
    ports = p.target_small_ports[3:]+p.target_small_ports[:3]
    assert tuple(final[edge(*e)] for e in ports) == fixed.D
    new = fixed.marked_area(p.Ht, final, p.target_path[::-1], ports, True)
    sp = fixed.face_projection(p.Hs, p.G, p.source_path, p.source_small_ports, p.source_ports)
    tp = fixed.face_projection(p.Ht, p.G, p.target_path, p.target_small_ports, p.target_ports)
    A, B = {sp[f] for f in old['faces']}, {tp[f] for f in new['faces']}
    _, faces, _ = class_check(p.G)
    pair = {f for f, walk in enumerate(faces) if {a for a, b in walk} <= p.T}
    source_pair = {f for f, walk in enumerate(faces) if {a for a, b in walk} <= p.S}
    assert set(sp.values()) == set(range(len(faces)))-source_pair
    assert set(tp.values()) == set(range(len(faces)))-pair
    ear = {edge(*e) for e in old['boundary_edges'] if set(e) <= p.T}
    assert len(pair) == 2 and pair <= A and len(ear) == 7
    assert nx.is_tree(nx.Graph(list(ear))) and set().union(*map(set, ear)) == p.T
    removed_other = len((A-B)-pair)
    term = len(B-A)-removed_other
    assert len(B) == len(A)-2+term
    # Independently check both counted disks by their literal patch Euler
    # identity and boundary; no coordinate drawing or numerical area is used.
    for rotation, region in ((p.Hs, old), (p.Ht, new)):
        _, walks, lab = class_check(rotation)
        selected = set(region['faces'])
        patch_edges = {edge(a, b) for f in selected for a, b in walks[f]}
        patch_vertices = set().union(*map(set, patch_edges))
        assert len(patch_vertices)-len(patch_edges)+len(selected) == 1
        boundary = {edge(a, b) for a, b in patch_edges
                    if (lab[a, b] in selected) != (lab[b, a] in selected)}
        assert boundary == set(map(tuple, region['boundary_edges']))
    return dict(source_rank=len(A), target_rank=len(B), added_faces=len(B-A),
        removed_faces=len(A-B), removed_other_than_target_pair=removed_other,
        nonlocal_rank_term=term, target_pair_inside_old_region=True,
        same_seven_edge_ear=True), old


def escape_data(p, source, marked):
    _, faces, labels = class_check(p.Hs)
    edges = sorted(source)
    field = tuple(source[e] for e in edges)
    chord = edge(p.reading['vertices'][1], p.reading['vertices'][5])
    chosen, = [part for part in components(field, list(map(set, edges)), (2, 3))
               if edges.index(chord) in part]
    Y = {edges[i] for i in chosen}
    assert not any(set(e) & set(p.source_path) for e in Y)
    K = set(map(tuple, marked['boundary_edges']))
    assert K & Y
    dual = nx.Graph()
    dual.add_nodes_from(range(len(faces)))
    dual.add_edges_from((labels[a, b], labels[b, a]) for a, b in edges if (a, b) not in Y)
    shores = list(nx.connected_components(dual))
    assert len(shores) == 2
    a, b = p.source_small_ports[2:4]
    base, = {labels[a], labels[a[::-1]]} & {labels[b], labels[b[::-1]]}
    F, = [shore for shore in shores if base not in shore]
    assert F and not F <= set(marked['faces'])
    junction = set().union(*map(set, K)) & set().union(*map(set, Y))
    assert not junction & set(p.source_path)
    cut = {edge(a, b) for a, ns in p.G.items() for b in ns
           if (a in junction) != (b in junction)}
    assert len(cut) % 2 == 0 and len(cut) != 5
    after = {e: 5-c if e in Y else c for e, c in source.items()}
    return dict(closed_current_exterior_component=True, intersects_marked_cycle=True,
        nonempty_side_avoids_base_and_escapes=True, escaping_side_faces=len(F),
        original_junction_cut_edges=len(cut),
        marked_rank_after_that_escape=fixed.marked_area(
            p.Hs, after, p.source_path, p.source_small_ports))


def native_readbacks(p):
    for core, reading, smaller, path in (
            (p.S, dict(vertices=p.sv, ordered_ports=p.source_ports), p.Hs, p.source_path),
            (p.T, p.reading, p.Ht, p.target_path)):
        found = False
        for mirror in (False, True):
            try:
                candidate, new_path, _ = fixed.reduce_at(p.G, reading, mirror)
            except AssertionError:
                continue
            relabel = dict(zip(new_path, path))
            relabel.update({v: v for v in p.G if v not in core})
            found |= same_rotation(smaller, {relabel[v]: [relabel[w] for w in ns]
                                            for v, ns in candidate.items()})
        assert found


def output_normalizations(p, source, target, patch_vertices):
    """Use actual output components, preserving both reconstructed caps."""
    edges = sorted(target)
    incidence = list(map(set, edges))
    initial = tuple(target[e] for e in edges)
    shared, shared_incidence, _ = common_data(p, p.G)
    seams = {edge(*a): edge(*b) for a, b in zip(p.target_ports, p.target_small_ports)}
    shared_field = tuple(target[seams.get(e, e)] for e in shared)
    shared_components = [{shared[j] for j in part}
                         for part in components(shared_field, shared_incidence, (1, 3))]
    loops = [set(part) for part in components(initial, incidence, (1, 3))
             if all(set(edges[i]) <= patch_vertices for i in part)]
    assert sorted(map(len, loops)) == [6, 8]
    assert all({edges[i] for i in part} in shared_components for part in loops)
    view = p.target_small_ports[3:]+p.target_small_ports[:3]
    palette = {1: 2, 2: 1, 3: 3}
    def region(values):
        return fixed.marked_area(p.Ht, {e: palette[c] for e, c in values.items()},
                                 p.target_path[::-1], view, True)
    old_faces = set(region(target)['faces'])
    _, faces, labels = class_check(p.Ht)
    a, b = view[2:4]
    base, = {labels[a], labels[a[::-1]]} & {labels[b], labels[b[::-1]]}
    rows = []
    for flags in range(4):
        field = initial
        for i, part in enumerate(loops):
            if flags >> i & 1:
                assert part in [set(c) for c in components(field, incidence, (1, 3))]
                field = tuple(4-c if e in part else c for e, c in enumerate(field))
        values = dict(zip(edges, field))
        assert all(values[e] == target[e] for e in target if not set(e) <= patch_vertices)
        assert all({values[edge(v, w)] for w in ns} == {1, 2, 3}
                   for v, ns in p.Ht.items())
        rank, _ = marked_data(p, source, values)
        next_faces = set(region(values)['faces'])
        row = dict(closed_component_union=flags, output_marked_region_contained=next_faces <= old_faces,
                   same_actual_component_in_common_exterior=True,
                   **rank)
        if flags in (1, 2):
            i = flags.bit_length()-1
            Y = {edges[j] for j in loops[i]}
            dual = nx.Graph()
            dual.add_nodes_from(range(len(faces)))
            dual.add_edges_from((labels[v, w], labels[w, v]) for v, w in edges if (v, w) not in Y)
            shores = list(nx.connected_components(dual))
            assert len(shores) == 2
            F, = [side for side in shores if base not in side]
            row.update(component_edges=len(Y), current_component=sorted(Y),
                       side_faces=len(F), side_inside_old_marked_region=F <= old_faces)
        rows.append(row)
    assert sorted(r['target_rank'] for r in rows) == [4, 4, 7, 12]
    facial, = [r for r in rows if r.get('component_edges') == 6]
    assert facial['target_rank'] == 7 and facial['side_faces'] == 1
    assert facial['side_inside_old_marked_region'] and facial['output_marked_region_contained']
    return rows


def closed_output_phase(p, source, target):
    """All closed RP unions in the actual shared exterior, fixing both caps."""
    edges, incidence, _ = common_data(p, p.G)
    seams = {edge(*a): edge(*b) for a, b in zip(p.target_ports, p.target_small_ports)}
    initial = tuple(target[seams.get(e, e)] for e in edges)
    contacts = [edges.index(e) for e in p.old_ports+p.new_ports]
    parts = [set(c) for c in components(initial, incidence, (1, 3))]
    loops, terminal_pairs = [], []
    for part in parts:
        active = [i for i, e in enumerate(contacts) if e in part]
        assert len(active) in (0, 2)
        if active:
            terminal_pairs.append(active)
        else:
            loops.append(part)
    assert len(loops) <= 2
    rows = []
    for flags in range(1 << len(loops)):
        chosen = set().union(*(part for i, part in enumerate(loops) if flags >> i & 1))
        # No selected edge is a port. Its identity and both endpoints are
        # unchanged by either cap reconstruction.
        assert not chosen & set(contacts)
        values = dict(target)
        for i in chosen:
            e = edges[i]
            assert e not in seams and not set(e) & (p.S | p.T)
            values[e] = 4-values[e]
        assert all(values[e] == c for e, c in target.items()
                   if set(e) & (p.S | set(p.target_path)))
        assert all({values[edge(v, w)] for w in ns} == {1, 2, 3}
                   for v, ns in p.Ht.items())
        rank, _ = marked_data(p, source, values)
        rows.append(dict(closed_union=flags, target_rank=rank['target_rank']))
    return dict(actual_closed_component_lengths=list(map(len, loops)),
                all_other_component_terminal_pairs=terminal_pairs, unions=rows,
                least_target_rank=min(r['target_rank'] for r in rows))


def finishing_output(p, target):
    """Replay the existing Ready plan on the same complete current field."""
    local = set(p.target_path)
    outside = set(p.Ht)-local
    edges = sorted(e for e in target if not set(e) <= local)
    incidence = [set(e)-local for e in edges]
    ports = [edges.index(edge(*e)) for e in p.target_small_ports]
    field = tuple(target[e] for e in edges)
    chosen, = [set(c) for c in components(field, incidence, (1, 3)) if ports[0] in c]
    assert [i for i, e in enumerate(ports) if e in chosen] == [0, 2]
    field = tuple(4-c if i in chosen else c for i, c in enumerate(field))
    assert tuple(field[e] for e in ports) == (3, 2, 3, 2, 3, 3)
    assert ready(tuple(field[e] for e in ports))
    # These five mates and their selected-port plans are precisely the
    # kind=false branch of L0RimCoclosure.physical_pattern_repair.
    plans = [([1, 0, 3, 2, 5, 4], {0, 1}), ([1, 0, 5, 4, 3, 2], {0, 1}),
             ([3, 2, 1, 0, 5, 4], {1, 2}), ([5, 2, 1, 4, 3, 0], {1, 2}),
             ([5, 4, 3, 2, 1, 0], {2, 3})]
    mate = list(range(6))
    parts = [set(c) for c in components(field, incidence, (2, 3))]
    for part in parts:
        active = [i for i, e in enumerate(ports) if e in part]
        assert len(active) in (0, 2)
        if active:
            a, b = active
            mate[a], mate[b] = b, a
    plan, = [selected for m, selected in plans if m == mate]
    selected_edges = set().union(*(part for part in parts if any(ports[i] in part for i in plan)))
    assert {i for i, e in enumerate(ports) if e in selected_edges} == plan
    field = tuple(5-c if i in selected_edges else c for i, c in enumerate(field))
    assert all({field[i] for i, e in enumerate(incidence) if v in e} == {1, 2, 3}
               for v in outside)
    word = tuple(field[e] for e in ports)
    rim = rim_colours(word)
    assert rim is not None
    inverse = {edge(*b): edge(*a) for a, b in zip(p.target_ports, p.target_small_ports)}
    complete = {inverse.get(e, e): c for e, c in zip(edges, field)}
    vs = p.reading['vertices']
    complete.update({edge(vs[i], vs[(i+1) % 8]): rim[i] for i in range(8)})
    complete[edge(vs[1], vs[5])] = rim[8]
    assert set(complete) == {edge(v, w) for v, ns in p.G.items() for w in ns}
    assert all({complete[edge(v, w)] for w in ns} == {1, 2, 3} for v, ns in p.G.items())
    return dict(first_actual_RP_component_contacts=[0, 2], Ready_word=[3, 2, 3, 2, 3, 3],
                current_full_BP_mate=mate, matching_plan_selected_ports=sorted(plan),
                final_direct_extension_word=word, whole_original_colouring_reconstructed=True,
                finishing_domain_kernel_consumer='L0RimCoclosure.physical_pattern_repair',
                new_Lean_proof_claimed=False)


def replay():
    p = packet()
    edges, _, _ = common_data(p, p.G)
    initial = {e: p.values[e] for e in edges}
    old_stages, old_trace = history(p, p.G, initial)
    old_target = complete_fields(p, old_stages, p.whole)
    baseline, _ = marked_data(p, p.whole, old_target)
    assert (baseline['source_rank'], baseline['target_rank']) == (8, 6)
    _, faces, _ = class_check(p.G)
    walk = [v for v, w in faces[22]]
    cap = set(walk)
    assert len(cap) == 6 and not cap & (p.S | p.T)
    start = max(set(p.G) | set(p.Hs) | set(p.Ht))+1
    blocks = [list(range(start+6*i, start+6*(i+1))) for i in range(5)]
    V = set().union(*map(set, blocks))
    G, outer = paired_annulus(p.G, walk, blocks)
    Hs, other = paired_annulus(p.Hs, walk, blocks)
    assert outer == other
    Ht, other = paired_annulus(p.Ht, walk, blocks)
    assert outer == other
    q = SimpleNamespace(**(vars(p) | dict(G=G, Hs=Hs, Ht=Ht)))
    _, new_faces, labels = class_check(G)
    ambient = {f: [labels[b, a] for a, b in w] for f, w in enumerate(new_faces)}
    geometry = admission_checks(nx.Graph((v, w) for v, ns in ambient.items() for w in ns))
    assert geometry['admitted'] and min(map(len, new_faces)) == 5
    assert occurrence(patterns()[3], ambient) is not None
    assert len(G) == 86 and len(Hs) == len(Ht) == 82
    native_readbacks(q)
    patch = annulus_field(walk, outer, blocks, old_stages[0])
    current = {e: c for e, c in initial.items() if not set(e) & cap}
    current.update(patch)
    stages, trace = history(q, G, current)
    assert trace == old_trace
    old_contacts = list(zip(walk, outer))
    new_contacts = list(zip(blocks[0], outer))
    observations, closed_counts = [], []
    for before, after in zip(old_stages, stages):
        assert all(after[e] == c for e, c in before.items() if not set(e) & cap)
        old_profile, old_closed = profile(p.G, cap, old_contacts, before)
        new_profile, new_closed = profile(G, V, new_contacts, after)
        assert old_profile == new_profile
        observations.append(old_profile)
        closed_counts.append(dict(original=old_closed, enlarged=new_closed))
    source = {e: c for e, c in p.whole.items() if not set(e) & cap}
    source.update(patch)
    target = complete_fields(q, stages, source)
    rank, marked = marked_data(q, source, target)
    assert (rank['source_rank'], rank['target_rank'], rank['nonlocal_rank_term']) == (8, 12, 6)
    escape = escape_data(q, source, marked)
    # Audit the two available closed red/blue components without a class search.
    shared_edges, incidence, _ = common_data(q, G)
    first = tuple(current[e] for e in shared_edges)
    loops = [set(part) for part in components(first, incidence, (1, 2))
             if all(set(shared_edges[i]) <= V for i in part)]
    assert sorted(map(len, loops)) == [6, 8]
    alternatives = []
    for flags in range(4):
        field = first
        for i, part in enumerate(loops):
            if flags >> i & 1:
                assert part in [set(c) for c in components(field, incidence, (1, 2))]
                field = tuple(3-c if e in part else c for e, c in enumerate(field))
        altered = dict(zip(shared_edges, field))
        next_stages, _ = history(q, G, altered)
        whole = dict(source)
        whole.update({e: altered[e] for e in patch})
        next_target = complete_fields(q, next_stages, whole)
        next_rank, _ = marked_data(q, whole, next_target)
        source_profile, _ = profile(Hs, set(Hs)-set(p.source_path), p.source_small_ports, whole)
        assert source_profile['matchings'] == [
            [5, 1, 2, 4, 3, 0], [4, 2, 1, 3, 0, 5], [0, 5, 3, 2, 4, 1]]
        alternatives.append(dict(closed_component_union=flags, **next_rank,
            source_all_three_forced_D_mates=True,
            closed_output_RP_phase=closed_output_phase(q, whole, next_target),
            existing_ready_finishing_exit=finishing_output(q, next_target)))
    assert [r['source_rank'] for r in alternatives] == [8]*4
    assert sorted(r['target_rank'] for r in alternatives) == [12, 13, 16, 18]
    assert [r['closed_output_RP_phase']['least_target_rank'] for r in alternatives] == [4, 11, 16, 11]
    no_closed, = [r for r in alternatives if r['target_rank'] == 16]
    assert no_closed['closed_output_RP_phase']['actual_closed_component_lengths'] == []
    normalized = output_normalizations(q, source, target, V)
    files = [Path(__file__), fixed.INPUT, fixed.PROOF, Path(fixed.__file__),
        HERE/'check_branched_constructor_repair.py', HERE/'check_branched_corner_supply.py',
        HERE/'check_l0_facial_history_obstruction.py', HERE/'check_l0_two_phase_selection.py',
        ROOT/'lean/mettapedia/Mettapedia/GraphTheory/FourColor/L0RimCoclosure.lean',
        HERE/'check_p2_internal_six.py', HERE/'check_p2_structural_inputs.py',
        HERE/'check_stopped_residual_corridor.py', HERE/'fullerene_patch_replacements.py']
    return dict(classification='Independent physical immediate-rank obstruction with successful actual output normalization',
        construction='One annulus, a reflected copy, and the rotated original cap witness; fixed split choice 3',
        original_vertices=86, smaller_vertices=82, minimum_original_face_length=5,
        original_internal_six=geometry, original_retained62_absence=False,
        retained_index_3_present=True, global_minimum_hypothesis_verified=False,
        global_minimum_refuted_by_smaller_output_witness=True,
        trapped_class_hypothesis_verified=False, reference_minimal_counterexample_asserted=False,
        old_core_and_new_core_disjoint=True, native_reductions_and_rotations_read_back=True,
        complete_source_and_target_fields_proper=True, baseline=baseline, enlarged=rank,
        escaping_exchange=escape, actual_current_component_history=trace,
        all_four_stages_retain_original_edge_colours_outside_cap=True,
        all_three_cap_boundary_matchings_preserved_at_every_stage=True,
        joint_observations_sha256=hashlib.sha256(json.dumps(observations, sort_keys=True).encode()).hexdigest(),
        cap_closed_component_counts=closed_counts,
        whole_future_behaviour_equivalence_claimed=False,
        zero_cost_source_closed_component_alternatives=alternatives,
        actual_output_closed_component_normalizations=normalized,
        one_extra_component_gives_strict_descent=True,
        facial_hexagon_extra_step_rank=7, best_single_extra_component_rank=4,
        arbitrary_source_then_closed_output_phase_suffices=False,
        failed_source_union_leaves_no_closed_output_RP_component=True,
        failed_source_can_return_to_successful_source_by_zero_cost_RB_phase=True,
        all_four_sources_have_actual_existing_Ready_exit=True,
        all_four_original_colourings_reconstructed=True,
        target_permanent_avoidance_hypothesis_false_in_all_four_cases=True,
        universal_output_normalization_supply_proved=False,
        failure='An inside seven-edge P2 ear and compatible actual three-switch transport do not alone imply immediate strict marked-area descent',
        existential_relocation_refuted=False,
        full_MCE_and_retained62_progress_implication_refuted=False,
        supplier_status='STOPPED: assuming immediate descent or arbitrary-source closed-RP normalization; all four inputs instead have an actual Ready exit',
        P2_proved=False, P2_refuted=False, new_generated_graphs=1,
        colour_or_class_census=False, discovery_search_repeated_by_replay=False,
        all_possible_continuations_or_recappings_tested=False,
        evidence='Independent exact program checks; no new Lean theorem claimed',
        source_sha256={str(f.relative_to(ROOT)): hashlib.sha256(f.read_bytes()).hexdigest()
                       for f in files})


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args()
    result = json.loads(json.dumps(replay()))
    if args.check:
        assert result == json.loads(RECEIPT.read_text())
    else:
        RECEIPT.write_text(json.dumps(result, indent=2)+'\n')
    print('P2 transport rank: immediate8->12; closed normalization can fail, but all four sources have an actual Ready exit and full original colouring; universal supply open.')


if __name__ == '__main__':
    main()
