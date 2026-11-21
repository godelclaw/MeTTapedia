#!/usr/bin/env python3
"""Replay a fixed cone compaction obstruction and a compatible joint repair.

The cone readback obstruction has a separate Lean proof. This independent
program constructs one actual five/six sphere, tests the complete smaller
field, and checks an actual Kempe history. The source quotient fails ear
isolation, so it does not settle the admitted saturated frontier.
"""
from collections import Counter, deque
from itertools import combinations
import argparse
import json
from pathlib import Path

import networkx as nx
from check_supplied_fan_geometry import native
from check_native_adaptive_triangle import alpha, restrict, cycles


def cone(offset):
    hub = offset
    inner = lambda i: offset+1+i % 5
    corner = lambda i: offset+6+i % 5
    middle = lambda i: offset+11+i % 5
    faces = []
    for i in range(5):
        faces += [(hub, inner(i), inner(i+1)), (inner(i), corner(i), middle(i)),
                  (inner(i), middle(i), inner(i+1)), (inner(i+1), middle(i), corner(i+1))]
    boundary = sum(([corner(i), middle(i)] for i in range(5)), [])
    return faces, boundary


def sphere():
    inside, border = cone(0)
    outside, other = cone(100)
    middle = list(range(200, 210))
    target = [other[(i+1) % 10] for i in range(10)]
    faces = list(inside)
    for first, last in [(border, middle), (middle, target)]:
        for i in range(10):
            j = (i+1) % 10
            faces += [(first[j], first[i], last[i]), (first[j], last[i], last[j])]
    faces += [tuple(reversed(f)) for f in outside]
    return faces, border, middle, {v for f in inside for v in f}, inside


def flip(faces, u, v):
    hit = [f for f in faces if {u, v} <= set(f)]
    assert len(hit) == 2
    f, g = hit
    if not any(f[i] == u and f[(i+1) % 3] == v for i in range(3)):
        u, v = v, u
    x, = set(f)-{u, v}
    y, = set(g)-{u, v}
    assert any(g[i] == v and g[(i+1) % 3] == u for i in range(3))
    assert not any({x, y} <= set(t) for t in faces)
    return [t for t in faces if t not in hit]+[(x, u, y), (y, v, x)], (x, y)


def model(faces):
    return native(sorted({v for f in faces for v in f}), faces)


def colour(graph, fixed):
    assert all(v in graph and c in range(4) for v, c in fixed.items())
    if any(fixed[v] == fixed[w] for v in fixed for w in graph[v] if w in fixed):
        return None
    assignment = dict(fixed)

    def search():
        if len(assignment) == len(graph):
            return dict(assignment)
        v = max(set(graph)-set(assignment), key=lambda u:
                (len({assignment[w] for w in graph[u] if w in assignment}), len(graph[u]), -u))
        forbidden = {assignment[w] for w in graph[v] if w in assignment}
        for c in range(4):
            if c not in forbidden:
                assignment[v] = c
                result = search()
                if result is not None:
                    return result
                del assignment[v]
        return None
    return search()


def components(graph, field, a, b):
    unseen = {v for v in graph if field[v] in (a, b)}
    result = []
    while unseen:
        found, todo = set(), [min(unseen)]
        while todo:
            v = todo.pop()
            if v not in found:
                found.add(v)
                todo.extend((graph[v] & unseen)-found)
        unseen -= found
        result.append(found)
    return result


def canonical(values):
    rename = {}
    result = []
    for c in values:
        if c not in rename:
            rename[c] = len(rename)
        result.append(rename[c])
    return bytes(result)


def actual_quotient(source, cluster):
    labels = {d: -1 if v in cluster else v for d, v in source['source'].items()}
    kept = {d for d in labels if labels[d] != labels[alpha(d)]}
    face = restrict(source['phi'], kept)
    turn = {d: face[alpha(d)] for d in kept}
    while any(len(f) == 2 for f in cycles(face)):
        f = next(f for f in cycles(face) if len(f) == 2)
        d = f[0]
        kept -= {d, alpha(d)}
        turn = restrict(turn, kept)
        face = {d: turn[alpha(d)] for d in kept}
    stars = cycles(turn)
    assert all(len({labels[d] for d in star}) == 1 for star in stars)
    assert len(stars) == len({labels[d] for d in kept})
    degree = Counter(labels[d] for d in kept)
    assert len(degree)-len(kept)//2+len(cycles(face)) == 2
    assert all(len(f) == 3 for f in cycles(face))
    graph = {v: set() for v in degree}
    for d in kept:
        graph[labels[d]].add(labels[alpha(d)])
    assert all(degree[v] == len(graph[v]) for v in degree)
    return graph, degree, len(kept)


def verify():
    faces, border, _, region, inside = sphere()
    faces, _ = flip(faces, 209, 200)
    source = model(faces)
    G = source['graph']
    assert len(G) == 42
    assert Counter(dict(G.degree()).values()) == Counter({6: 30, 5: 12})
    assert sum(G.degree(v) == 5 for v in region) == 5
    assert set(inside) == {f for f in faces if set(f) <= region}
    ears = set(border[1::2])
    old = region-ears
    assert nx.is_connected(G.subgraph(region)) and nx.is_connected(G.subgraph(old))
    assert nx.is_connected(G.subgraph(set(G)-region))
    assert all(G.degree(v) == 6 for v in ears)
    assert not any(G.has_edge(a, b) for a in ears for b in ears)
    quotient, degrees, quotient_darts = actual_quotient(source, old)
    project = lambda v: -1 if v in old else v
    observed = {project(v): set() for v in G}
    for u, v in G.edges():
        if project(u) != project(v):
            observed[project(u)].add(project(v))
            observed[project(v)].add(project(u))
    assert observed == quotient
    assert degrees[-1] == 16
    assert all(n in (3, 5, 6) for v, n in degrees.items() if v != -1)
    assert all(n >= 5 for v, n in degrees.items() if v != -1 and v not in quotient[-1])
    assert all(G.degree(v) == 5 or degrees[v] <= 3
               for v in quotient if v != -1 and degrees[v] % 2)
    assert {v for v in quotient if v != -1 and degrees[v] == 3} == ears
    assert sum(n % 2 for v, n in degrees.items() if v != -1) == 12
    isolation_failures = {v: sorted(w for w in quotient[v]
                                   if w != -1 and degrees[w] != 6) for v in ears}
    isolation_failures = {v: ns for v, ns in isolation_failures.items() if ns}
    assert isolation_failures == {11: [200], 15: [209]}
    outside = [f for f in faces if f not in inside]
    apex = -2
    target = model(outside+[(apex, border[i], border[(i+1) % 10]) for i in range(10)])
    T = {v: set(target['graph'][v]) for v in target['graph']}
    assert len(T) == 37 and len(source['source'])-len(target['source']) == 30
    assert sum(len(ns) % 2 for v, ns in T.items() if v != apex) == 16
    assert all(len(ns) in (5, 6) for v, ns in T.items() if v != apex)
    fixed = {apex: 0, **{v: 1 for v in border[::2]},
             **dict(zip(border[1::2], [2, 3, 2, 2, 2]))}
    field = colour(T, fixed)
    assert field is not None and all(field[u] != field[v] for u in T for v in T[u])
    forced = [v for v in sorted(region-set(border))
              if {field[w] for w in G[v] if w in border} == {1, 2, 3}]
    assert (2, 3) in [(u, v) for u in forced for v in forced if u < v and G.has_edge(u, v)]
    local = {v: set(G[v]) & region for v in region}
    assert all(set(G[v]) <= region for v in region-set(border))
    vertices = sorted(T)
    index = {v: i for i, v in enumerate(vertices)}
    initial = canonical([field[v] for v in vertices])
    # Exhaust all histories of at most three actual component exchanges.
    # Global palette normalization preserves both properness and extension.
    queue = deque([(initial, 0)])
    seen = {initial}
    words = {}
    levels = Counter()
    while queue:
        state, depth = queue.popleft()
        levels[depth] += 1
        word = tuple(state[index[v]] for v in border)
        if word not in words:
            words[word] = colour(local, dict(zip(border, word)))
        assert words[word] is None
        if depth == 3:
            continue
        old_field = dict(zip(vertices, state))
        for a, b in combinations(range(4), 2):
            for component in components(T, old_field, a, b):
                changed = canonical([a+b-c if v in component else c
                                     for v, c in zip(vertices, state)])
                if changed not in seen:
                    seen.add(changed)
                    queue.append((changed, depth+1))
    # A complete four-exchange witness, retaining exact physical components.
    actions = [
        (0, 3, [107, 200, 201], [0, 1, 2, 3]),
        (1, 3, [6], [0, 2, 3, 1]),
        (1, 3, [6, 11, 12, 15, 105, 106, 110, 201, 202, 208], [0, 3, 2, 1]),
        (2, 3, [9, 106, 110, 111, 114, 115, 206], [0, 1, 2, 3]),
    ]
    final = dict(zip(vertices, initial))
    for a, b, raw_component, palette in actions:
        component = set(raw_component)
        assert component in components(T, final, a, b)
        assert sorted(palette) == list(range(4))
        final = {v: palette[a+b-c if v in component else c] for v, c in final.items()}
        assert all(final[u] != final[v] for u in T for v in T[u])
    patch = colour(local, {v: final[v] for v in border})
    assert patch is not None
    full = {v: final[v] for v in G if v not in region or v in border}
    full.update(patch)
    assert set(full) == set(G) and all(full[u] != full[v] for u, v in G.edges())
    return {
        'status': 'program_checked_fixed_source_obstruction_and_joint_repair',
        'source_vertices': 42, 'source_degrees': {'5': 12, '6': 30},
        'ordered_boundary': border, 'absorbed_pentagons': 5,
        'literal_quotient_darts': quotient_darts, 'quotient_core_degree': 16,
        'quotient_odd_outside': 12, 'isolated_ear_guard': False,
        'ear_isolation_failures': isolation_failures,
        'target_vertices': 37, 'target_odd_outside': 16, 'actual_dart_drop': 30,
        'pointwise_readback': False, 'adjacent_forced_pair': [2, 3],
        'canonical_states_through_three_swaps': len(seen),
        'states_by_minimum_swap_depth': dict(sorted(levels.items())),
        'boundary_words_tested': len(words),
        'no_repair_with_at_most_three_component_exchanges': True,
        'four_actual_component_exchanges_reconstruct_complete_source': True,
        'global_palette_changes_recorded': True,
        'new_colouring_table': False, 'classical_colouring_theorem_used': False,
        'Lean_proved': False,
        'scope': 'One literal original five/six sphere and one candidate apex replacement. '
                 'The target has a bad complete field, but coordinated whole-field Kempe '
                 'changes reconstruct the source. The source quotient fails ear isolation, '
                 'and the target exceeds the twelve-odd budget. This does not settle the '
                 'admitted four/five-ear frontier or establish universal repair supply.'}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    result = json.dumps(verify(), indent=2)+'\n'
    if args.output:
        args.output.write_text(result)
    else:
        print(result, end='')


if __name__ == '__main__':
    main()
