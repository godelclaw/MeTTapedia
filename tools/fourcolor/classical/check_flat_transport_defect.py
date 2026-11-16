#!/usr/bin/env python3
"""Replay native flat-transport words on two spherical triangulations.

The six local words are checked against the complete actual vertex stars.
The transcripts end at their first pentagonal source. No colouring solver,
field table or assumption about injectivity is used.
"""
from collections import deque
import json
from pathlib import Path

from check_boundary_release_core import sphere
from check_supplied_fan_geometry import capped_cylinder, native


def translations(model):
    rings = model['rings']
    darts = [(v, w) for v in rings for w in rings[v]]
    along = {}
    across = {}
    for v, w in darts:
        star = rings[w]
        along[v, w] = w, star[(star.index(v)+3) % len(star)]
        u = rings[v][(rings[v].index(w)+1) % len(rings[v])]
        across[v, w] = u, rings[u][(rings[u].index(v)+2) % len(rings[u])]
    assert set(along.values()) == set(across.values()) == set(darts)
    return along, across


def replay(model, root):
    rings = model['rings']
    along, across = translations(model)
    back = {v: k for k, v in along.items()}
    down = {v: k for k, v in across.items()}
    stars = 0
    for d in along:
        v, w = d
        if len(rings[v]) != 6:
            continue
        words = [along[d], across[d], back[across[d]], back[d], down[d], down[along[d]]]
        neighbours = [rings[v][(rings[v].index(w)+j) % 6] for j in range(6)]
        assert [q[0] for q in words] == neighbours
        stars += 1
    parents = {root: None}
    queue = deque([root])
    while queue:
        d = queue.popleft()
        if len(rings[d[0]]) == 5:
            break
        assert len(rings[d[0]]) == 6
        for bit, target in [(0, along[d]), (1, across[d])]:
            if target not in parents:
                parents[target] = d, bit
                queue.append(target)
    else:
        raise AssertionError('No defect in the native translation orbit')
    last = d
    code = []
    frames = [d]
    while parents[d] is not None:
        d, bit = parents[d]
        code.append(bit)
        frames.append(d)
    code.reverse()
    frames.reverse()
    assert frames[0] == root
    assert all(len(rings[d[0]]) == 6 for d in frames[:-1])
    assert len(rings[last[0]]) == 5
    assert all((across if bit else along)[d] == e
               for d, e, bit in zip(frames, frames[1:], code))
    orbit = []
    d = root
    while d not in orbit and len(rings[d[0]]) == 6:
        orbit.append(d)
        d = along[d]
    return dict(vertices=len(rings), checked_six_valent_stars=stars,
                checked_neighbour_words=6*stars, first_defect_steps=len(code),
                code=code, source=root[0], pentagon=last[0],
                every_prior_source_regular=True,
                along_alone_closed_regular=d == root)


def main():
    cylinder = native(*capped_cylinder(5, 18))
    directory = Path(__file__).resolve().parent
    witness = json.loads((directory/'boundary-release-core-witness.json').read_text())
    large = sphere(witness)
    distance = {v: 0 for v, star in large['rings'].items() if len(star) == 5}
    queue = deque(distance)
    while queue:
        v = queue.popleft()
        for w in large['rings'][v]:
            if w not in distance:
                distance[w] = distance[v]+1
                queue.append(w)
    source = max(distance, key=distance.get)
    rows = [replay(cylinder, (42, 43)),
            replay(large, (source, large['rings'][source][0]))]
    print(json.dumps(dict(status='native transport star and first-defect replay passed',
                         cases=rows,
                         scope='Defect encounter, not injectivity or a collision-to-reduction law.'),
                     indent=2))


if __name__ == '__main__':
    main()
