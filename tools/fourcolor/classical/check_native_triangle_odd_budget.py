#!/usr/bin/env python3
"""Replay a native triangle split that increases one child's odd budget.

The source satisfies minimum three, upper six outside a marked core,
remote minimum five and twelve total odd noncore vertices. Its blocked
four-star separates two explicit face caps. Deleting the resulting
three-star in one cap gives thirteen odd noncore vertices.

This refutes preservation by every such split in this native domain.
It does not assert original-wheel reachability or refute other choices.
"""

import argparse
from collections import Counter
import json
from pathlib import Path


CORE, OPPOSITE, HUB = 0, 8, 9
INSERTIONS = [(0, 5, 6), (0, 3, 4), (6, 0, 10), (0, 10, 12),
              (12, 0, 13), (0, 13, 14), (14, 0, 15), (0, 15, 16)]


def insert(faces, face, tip):
    assert faces.count(face) == 1
    a, b, c = face
    return [f for f in faces if f != face] + [(a, b, tip), (b, c, tip), (c, a, tip)]


def cap():
    faces = []
    for i in range(6):
        a, b = i + 1, (i + 1) % 6 + 1
        faces.extend([(CORE, a, b), (7, b, a)])
    faces = insert(faces, (CORE, 1, 2), OPPOSITE)
    return insert(faces, (CORE, 1, OPPOSITE), HUB)


def cycles(perm):
    unseen = set(perm)
    result = []
    while unseen:
        start = min(unseen)
        cycle, x = [], start
        while not cycle or x != start:
            assert x in unseen
            unseen.remove(x)
            cycle.append(x)
            x = perm[x]
        result.append(cycle)
    return result


def rotation(faces):
    phi = {}
    for a, b, c in faces:
        assert len({a, b, c}) == 3
        darts = [(a, b), (b, c), (c, a)]
        for d, e in zip(darts, darts[1:] + darts[:1]):
            assert d not in phi
            phi[d] = e
    assert set(phi) == set(phi.values())
    assert all((b, a) in phi for a, b in phi)
    return {d: phi[d[::-1]] for d in phi}


def summary(rho):
    darts = set(rho)
    assert darts == set(rho.values())
    assert all(a != b and (b, a) in darts for a, b in darts)
    assert all(rho[d][0] == d[0] for d in darts)
    phi = {d: rho[d[::-1]] for d in darts}
    nodes, faces = cycles(rho), cycles(phi)
    degree = Counter(a for a, _ in darts)
    assert len(nodes) == len(degree)
    assert all(len({d[0] for d in c}) == 1 for c in nodes)
    assert all(len(c) == 3 for c in faces)
    assert len(degree) - len(darts) // 2 + len(faces) == 2
    graph = {v: set() for v in degree}
    for a, b in darts:
        graph[a].add(b)
    seen, todo = {CORE}, [CORE]
    while todo:
        for w in graph[todo.pop()] - seen:
            seen.add(w)
            todo.append(w)
    assert seen == set(degree)
    assert all(degree[v] <= 6 for v in degree if v != CORE)
    assert all(degree[v] >= 5 for v in degree if v != CORE and CORE not in graph[v])
    return dict(vertices=len(degree), darts=len(darts), faces=len(faces),
                core_degree=degree[CORE], minimum=min(degree.values()),
                total_odd_noncore=sum(n % 2 for v, n in degree.items() if v != CORE),
                all_faces_triangular=True, connected=True,
                noncore_upper_six=True, remote_minimum_five=True)


def delete_hub(rho):
    assert sum(a == HUB for a, _ in rho) == 3
    kept = {d for d in rho if HUB not in d}
    result = {}
    for d in kept:
        e = rho[d]
        while e not in kept:
            e = rho[e]
        result[d] = e
    assert len(result) + 6 == len(rho)
    return result


def replay():
    left, right = cap(), cap()
    for i, face in enumerate(INSERTIONS):
        left = insert(left, face, 10 + i)
    seam = {CORE, OPPOSITE, HUB}
    left_seam = [f for f in left if set(f) == seam]
    right_seam = [f for f in right if set(f) == seam]
    assert len(left_seam) == len(right_seam) == 1
    rename = {v: v if v in seam else v + 100 for f in right for v in f}
    faces = [f for f in left if f != left_seam[0]]
    faces += [tuple(rename[v] for v in reversed(f)) for f in right if f != right_seam[0]]
    rho = rotation(faces)
    left_vertices = {v for f in left for v in f}
    right_vertices = {rename[v] for f in right for v in f}
    assert left_vertices & right_vertices == seam
    assert left_vertices - seam and right_vertices - seam
    assert left_vertices | right_vertices == {v for d in rho for v in d}
    assert all({a, b} <= left_vertices or {a, b} <= right_vertices for a, b in rho)
    whole = summary(rho)
    assert whole['vertices'] == 25 and whole['minimum'] == 3
    assert whole['core_degree'] == 22 and whole['total_odd_noncore'] == 12
    point = (HUB, CORE)
    assert point in rho and sum(a == HUB for a, _ in rho) == 4
    assert rho[rho[rho[rho[point]]]] == point
    assert rho[rho[point]][1] == OPPOSITE and (CORE, OPPOSITE) in rho
    degree = Counter(a for a, _ in rho)
    other_legal = 0
    for v, n in degree.items():
        if n == 4 and (v, CORE) in rho:
            opposite = rho[rho[(v, CORE)]][1]
            if opposite != CORE and (CORE, opposite) not in rho:
                other_legal += 1
    assert other_legal == 4
    children = []
    for f in (left, right):
        child = rotation(f)
        before = summary(child)
        after = summary(delete_hub(child))
        assert after['minimum'] >= 2 and after['darts'] < whole['darts']
        children.append(dict(before=before, after_hub_deletion=after))
    assert children[0]['after_hub_deletion']['total_odd_noncore'] == 13
    assert children[1]['after_hub_deletion']['total_odd_noncore'] == 3
    return dict(status='program_checked_counterexample', source=whole,
                core=CORE, hub=HUB, opposite=OPPOSITE, seam=sorted(seam),
                insertions=INSERTIONS, children=children,
                failed_claim='Every blocked-four triangle split followed by the '
                'two three-star deletions retains total odd at most twelve in each child.',
                other_legal_core_pair_count=other_legal,
                original_wheel_reachability_proved=False,
                reembedding_used=False, colouring_search_used=False,
                scope='One exact native sphere and its literal smaller children. '
                'Four other legal core pairs exist here. Other operation choices '
                'and stronger source invariants remain open.')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    result = json.dumps(replay(), indent=2) + '\n'
    if args.output:
        args.output.write_text(result)
    else:
        print(result, end='')


if __name__ == '__main__':
    main()
