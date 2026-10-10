"""Literal path/rim templates and inverse surgery for fullerene controls.

The geometry follows the L and B constructions of Brinkmann, Goedgebeur
and McKay, The Generation of Fullerenes, arXiv:1207.7010v2, Figures 1 and 2,
following Hasheminezhad, Fleischner and McKay (2008). Recognizing a template
is a program check of every dart and cyclic star; it is not a supply theorem.
"""
from __future__ import annotations

from check_branched_constructor_repair import ordered_ports, expanded_layout


def template(kind, i, j=0, mirror=False):
    assert kind in ('L', 'B') and i >= 0 and j >= 0
    size = 2*i+4 if kind == 'L' else 2*(i+j)+6
    old = {0: [1, size, size+1],
           size-1: [size-2, 2*size-2, 2*size-1]}
    for v in range(1, size-1):
        k = v-1
        turn = 1 if k % 2 == 0 else 2
        if kind == 'B' and k >= 2*i+2:
            turn = 3-turn
        old[v] = ([v-1, v+1, size+v+1] if turn == 1
                  else [v-1, size+v+1, v+1])
    ports = ordered_ports(old, tuple(range(size)))
    assert ports is not None
    layout = expanded_layout(tuple(range(size)), ports)
    n, positions, chords = layout
    rotation = {}
    for v in range(n):
        extra = chords[v] if v in chords else n+positions.index(v)
        rotation[v] = ([(v-1) % n, extra, (v+1) % n] if v in chords
                       else [(v-1) % n, (v+1) % n, extra])
    if mirror:
        rotation = {v: list(reversed(ns)) for v, ns in rotation.items()}
    edges = sorted({tuple(sorted((v, w))) for v in rotation
                    for w in rotation[v] if w < n})
    labels = {(v, w): 2*e+b for e, (a, z) in enumerate(edges)
              for b, (v, w) in enumerate(((a, z), (z, a)))}
    labels.update({(v, n+p): 2*len(edges)+p
                   for p, v in enumerate(positions)})
    rho = [None]*(2*len(edges)+len(ports))
    owner = [None]*len(rho)
    for v, ns in rotation.items():
        for k, w in enumerate(ns):
            code = labels[v, w]
            rho[code] = labels[v, ns[(k+1) % 3]]
            owner[code] = v
    piece = dict(interior=2*len(edges), boundary=len(ports), vertex=owner,
                 rho=rho, alpha=[d ^ 1 for d in range(2*len(edges))]
                 + list(range(2*len(edges), len(rho))))
    old_stars = [[('v', w) if w < size else
                  ('p', next(p for p, d in enumerate(ports) if d == (v, w)))
                  for w in old[v]] for v in range(size)]
    return dict(kind=kind, i=i, j=j, mirror=mirror, old_size=size, n=n,
                ports=ports, layout=layout, piece=piece, old_stars=old_stars)


def replace(rotation, inside, reading, patch):
    path = tuple(range(max(rotation)+1,
                       max(rotation)+1+patch['old_size']))
    result = {v: list(ns) for v, ns in rotation.items() if v not in inside}
    ports = reading['ordered_ports']
    for (v, w), (owner, _) in zip(ports, patch['ports']):
        result[w][result[w].index(v)] = path[owner]
    for v, star in enumerate(patch['old_stars']):
        ns = [path[w] if kind == 'v' else ports[w][1] for kind, w in star]
        result[path[v]] = ns if patch['mirror'] else list(reversed(ns))
    return result, path


def reexpand(smaller, path, ports, patch):
    size, positions, chords = patch['layout']
    rim = tuple(range(max(smaller)+1, max(smaller)+1+size))
    rebuilt = {v: list(ns) for v, ns in smaller.items() if v not in path}
    for p, (v, w) in enumerate(ports):
        rebuilt[w][rebuilt[w].index(v)] = rim[positions[p]]
    for v in range(size):
        extra = rim[chords[v]] if v in chords else ports[positions.index(v)][1]
        ns = ([rim[(v-1) % size], extra, rim[(v+1) % size]] if v in chords
              else [rim[(v-1) % size], rim[(v+1) % size], extra])
        rebuilt[rim[v]] = ns[::-1] if patch['mirror'] else ns
    return rebuilt, rim


def same_rotation(first, second):
    return set(first) == set(second) and all(
        any(first[v] == second[v][i:]+second[v][:i] for i in range(3))
        for v in first)
