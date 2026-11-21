#!/usr/bin/env python3
"""Replay a flat source region whose development first meets a cylinder seam.

All operations use literal original darts. There is no colouring search.
The obstruction concerns one global lattice development, not colourability
or an alternative that handles contacts by actual caps.
"""
import argparse
from collections import Counter, defaultdict, deque
import hashlib
import json
from pathlib import Path

from check_supplied_fan_geometry import capped_cylinder, native
from check_native_adaptive_triangle import alpha, restrict, cycles, stats


MOVES = [(38, 32), (33, 28), (27, 21), (22, 17), (16, 10),
         (15, 14), (20, 31), (26, None), (25, 24)]
STEPS = {(1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1)}


def connected(rho, label):
    neighbours = defaultdict(set)
    for d in rho:
        neighbours[label[d]].add(label[alpha(d)])
    seen, todo = set(), [-1]
    while todo:
        vertex = todo.pop()
        if vertex not in seen:
            seen.add(vertex)
            todo.extend(neighbours[vertex] - seen)
    assert seen == set(neighbours)


def initial(model):
    rim = model['rings'][0]
    assert len(rim) == 6
    hats = set()
    for i, a in enumerate(rim):
        b = rim[(i + 1) % 6]
        thirds = [next(v for v in t if v not in (a, b))
                  for t in model['triangles'] if a in t and b in t]
        assert len(thirds) == 2 and 0 in thirds
        hats.add(next(v for v in thirds if v != 0))
    cluster = {0, *rim, *hats}
    assert len(cluster) == 13
    label = {d: -1 if v in cluster else v for d, v in model['source'].items()}
    keep = {d for d in label if label[d] != label[alpha(d)]}
    face = restrict(model['phi'], keep)
    rho = {d: face[alpha(d)] for d in keep}
    while True:
        digons = [f for f in cycles(face) if len(f) == 2]
        if not digons:
            break
        d = min((d for f in digons for d in f), key=repr)
        keep = set(rho) - {d, alpha(d)}
        rho = restrict(rho, keep)
        face = {d: rho[alpha(d)] for d in keep}
    return rho, face, {d: label[d] for d in rho}, cluster


def four_fold(rho, face, label, point, adjacent):
    spokes = [point]
    for _ in range(3):
        spokes.append(rho[spokes[-1]])
    assert rho[spokes[-1]] == point
    reverse = [alpha(d) for d in spokes]
    rim = [rho[d] for d in reverse]
    rows = [spokes, reverse, rim, [alpha(d) for d in rim]]
    chart = {(a, i): rows[a][i] for a in range(4) for i in range(4)}
    assert len(set(chart.values())) == 16
    neighbours = [label[d] for d in reverse]
    core, opposite = neighbours[0], neighbours[2]
    assert core == -1 and core != opposite
    assert frozenset((core, opposite)) not in adjacent
    swap = {}
    for x, y in [((3, 0), (1, 3)), ((3, 1), (0, 1)),
                 ((3, 2), (1, 1)), ((3, 3), (0, 3))]:
        swap[chart[x]], swap[chart[y]] = chart[y], chart[x]
    exchange = lambda d: swap.get(d, d)
    removed = {chart[a, i] for a in range(4) for i in range(4)
               if a in (2, 3) or i % 2 == 0}
    assert len(removed) == 12
    keep = set(rho) - removed
    next_face = {d: exchange(face[exchange(d)]) for d in keep}
    assert set(next_face.values()) == keep
    merged = {label[point], core, opposite}
    return ({d: next_face[alpha(d)] for d in keep}, next_face,
            {d: core if label[d] in merged else label[d] for d in keep}, opposite)


def delete_two(rho, label, point):
    assert rho[rho[point]] == point
    removed = {point, alpha(point), rho[point], alpha(rho[point]),
               rho[alpha(point)], alpha(rho[alpha(point)])}
    assert len(removed) == 6
    keep = set(rho) - removed
    next_rho = restrict(rho, keep)
    return next_rho, {d: next_rho[alpha(d)] for d in keep}, {d: label[d] for d in keep}


def development(model, cluster, anchor):
    faces = model['triangles']
    selected = {i for i, face in enumerate(faces) if set(face) & cluster}
    first = faces[anchor]
    coordinates = {first[0]: (0, 0), first[1]: (1, 0), first[2]: (0, 1)}
    by_edge = defaultdict(list)
    for i in selected:
        for j in range(3):
            by_edge[frozenset((faces[i][j], faces[i][(j + 1) % 3]))].append(i)
    todo, done = deque([anchor]), set()
    while todo:
        i = todo.popleft()
        if i in done:
            continue
        face = faces[i]
        available = [j for j in range(3)
                     if face[j] in coordinates and face[(j + 1) % 3] in coordinates]
        if not available:
            continue
        j = available[0]
        u, v, w = (face[(j + k) % 3] for k in range(3))
        a, b = coordinates[u], coordinates[v]
        dx, dy = b[0] - a[0], b[1] - a[1]
        assert (dx, dy) in STEPS
        expected = (a[0] - dy, a[1] + dx + dy)
        if w in coordinates and coordinates[w] != expected:
            return dict(vertex=w, first=coordinates[w], second=expected,
                        face=list(face), face_index=i)
        coordinates[w] = expected
        done.add(i)
        for j in range(3):
            for neighbour in sorted(by_edge[frozenset((face[j], face[(j + 1) % 3]))]):
                if neighbour not in done:
                    todo.append(neighbour)
    assert done == selected
    return None


def contact_caps(rho, face, label, point, tip=23):
    """Take both literal shores, including degree-six seam tips."""
    _, _, source_degree, _ = stats(rho, face, label.__getitem__)
    star, dart = [], point
    while dart not in star:
        star.append(dart)
        dart = rho[dart]
    others = [d for d in star if d != point and label[alpha(d)] == -1]
    assert len(others) == 1
    other = others[0]
    cut = {point[0], other[0]}
    assert len(cut) == 2
    faces = cycles(face)
    face_of = {d: i for i, orbit in enumerate(faces) for d in orbit}
    adjacent = defaultdict(set)
    for d in rho:
        if d[0] not in cut:
            adjacent[face_of[d]].add(face_of[alpha(d)])
    selected, todo = set(), [face_of[point]]
    while todo:
        i = todo.pop()
        if i not in selected:
            selected.add(i)
            todo.extend(adjacent[i] - selected)
    assert selected and len(selected) < len(faces)
    assert all((d[0] in cut) == ((face_of[d] in selected)
                               != (face_of[alpha(d)] in selected)) for d in rho)
    result = []
    for side in [selected, set(range(len(faces))) - selected]:
        keep = {d for d in rho if face_of[d] in side or face_of[alpha(d)] in side}
        shore = {label[d] for d in keep}
        source_odd_interior = sum(n % 2 for v, n in source_degree.items()
                                  if v not in (-1, tip) and v in shore)
        tip_triangles = sum(label[d] == tip and face_of[d] in side for d in rho)
        source_budget = source_odd_interior + tip_triangles % 2
        assert source_budget <= 6
        turn = restrict(rho, keep)
        phi = {d: turn[alpha(d)] for d in keep}
        while True:
            digons = [f for f in cycles(phi) if len(f) == 2]
            if not digons:
                break
            d = min((d for f in digons for d in f), key=repr)
            keep -= {d, alpha(d)}
            turn = restrict(turn, keep)
            phi = {d: turn[alpha(d)] for d in keep}
        values = {d: label[d] for d in keep}
        _, _, degree, _ = stats(turn, phi, values.__getitem__)
        tip_degree = degree[tip]
        assert tip_degree == tip_triangles
        assert 2 <= tip_degree <= 4
        cleanup_steps = 0
        while len(degree) > 4:
            twos = sorted(v for v, n in degree.items() if v != -1 and n == 2)
            if not twos:
                break
            at_two = min((d for d in turn if values[d] == twos[0]
                          and values[alpha(d)] == -1), key=repr)
            turn, phi, values = delete_two(turn, values, at_two)
            _, _, degree, _ = stats(turn, phi, values.__getitem__)
            cleanup_steps += 1
        fs, graph, degree, shape = stats(turn, phi, values.__getitem__)
        connected(turn, values)
        assert all(len(f) == 3 for f in fs)
        terminal = len(degree) <= 4
        assert terminal or min(degree.values()) >= 3
        assert all(n <= 6 for v, n in degree.items() if v != -1)
        assert all(n >= 5 for v, n in degree.items()
                   if v != -1 and frozenset((v, -1)) not in graph)
        odd = sum(n % 2 for v, n in degree.items() if v != -1)
        assert odd <= 12 and len(turn) < len(rho)
        result.append(dict(vertices=shape['vertices'], darts=len(turn),
                           source_odd_interior=source_odd_interior,
                           source_tip_triangle_count=tip_triangles,
                           source_effective_odd_budget=source_budget,
                           seam_tip_degree_before_cleanup=tip_degree,
                           degree_two_cleanup_steps=cleanup_steps,
                           independent_small_terminal=terminal,
                           core_degree=degree[-1], odd_outside=odd,
                           minimum=min(degree.values()), noncore_upper_six=True,
                           remote_minimum_five=True, strict_actual_darts=True))
    return result


def verify():
    vertices, faces = capped_cylinder(6, 18)
    old_hub = 2 + 8 * 6
    rename = lambda v: old_hub if v == 0 else 0 if v == old_hub else v
    model = native(vertices, [tuple(rename(v) for v in t) for t in faces])
    graph = model['graph']
    assert Counter(dict(graph.degree()).values()) == Counter({6: 98, 5: 12})
    rho, face, label, cluster = initial(model)
    anchor = next(i for i, t in enumerate(model['triangles']) if t[0] == 0 and set(t) <= cluster)
    trace = []
    for step in range(len(MOVES) + 1):
        fs, adjacent, degree, shape = stats(rho, face, label.__getitem__)
        connected(rho, label)
        assert all(len(f) == 3 for f in fs)
        assert all(graph.degree(v) == 6 for v in cluster)
        assert all(label[d] == (-1 if model['source'][d] in cluster
                                else model['source'][d]) for d in rho)
        assert sum(n % 2 for v, n in degree.items() if v != -1) == 12
        counts = Counter(tuple(sorted((label[d], label[alpha(d)])))
                         for d in rho if repr(d) < repr(alpha(d)))
        conflict = development(model, cluster, anchor)
        trace.append(dict(step=step, core_degree=degree[-1], absorbed_vertices=len(cluster),
                          native_vertices=shape['vertices'], native_darts=shape['darts'],
                          parallel_edges={str(e): n for e, n in counts.items() if n > 1},
                          development_consistent=conflict is None))
        if step == len(MOVES):
            assert conflict is not None
            break
        assert conflict is None
        vertex, opposite = MOVES[step]
        point = min((d for d in rho if label[d] == vertex and label[alpha(d)] == -1), key=repr)
        before = len(rho)
        if opposite is None:
            assert degree[vertex] == 2
            rho, face, label = delete_two(rho, label, point)
            cluster.add(vertex)
            assert before - len(rho) == 6
        else:
            assert degree[vertex] == 4 and degree[opposite] == 6
            rho, face, label, actual = four_fold(rho, face, label, point, adjacent)
            assert actual == opposite
            cluster.update((vertex, opposite))
            assert before - len(rho) == 12
    point = min((d for d in rho if label[d] == 23 and label[alpha(d)] == -1), key=repr)
    ring, dart = [], point
    for _ in range(4):
        ring.append(label[alpha(dart)])
        dart = rho[dart]
    assert dart == point and ring == [-1, 18, -1, 29]
    assert degree[23] == 4
    higher_contacts = []
    for vertex in [18, 29]:
        at_tip = min((d for d in rho if label[d] == vertex
                      and label[alpha(d)] == -1), key=repr)
        assert degree[vertex] == 6
        higher_contacts.append(dict(vertex=vertex, source_tip_degree=6,
                                    caps=contact_caps(rho, face, label, at_tip, vertex)))
    return dict(status='program_checked_source_flat_contact', source_vertices=110,
                source_face_sha256=hashlib.sha256(json.dumps(model['triangles']).encode()).hexdigest(),
                trace=trace, first_conflict=conflict,
                repeated_core_four_star=dict(vertex=23, ring=ring),
                independently_admitted_caps=contact_caps(rho, face, label, point),
                higher_degree_contacts=higher_contacts,
                Lean_proved=False,
                scope='Flatness and twelve-odd saturation do not alone supply a single-valued '
                      'lattice development. This contact has an actual repeated-core four-star; '
                      'both literal source shores satisfy the balanced six-odd cap criterion. '
                      'The geometry of this fixture is program-checked; the uniform balanced '
                      'cap consumer is independently Lean-proved without a recursive assumption. '
                      'No refutation of colourability or the general cell/contact alternative.')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    result = verify()
    if args.output:
        args.output.write_text(json.dumps(result, indent=2) + '\n')
    print(json.dumps(result, indent=2))


if __name__ == '__main__':
    main()
