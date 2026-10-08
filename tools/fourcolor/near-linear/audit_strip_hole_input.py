#!/usr/bin/env python3
"""Replay one hole-triangulation input and exhaust its two-query candidates.

Positive geometry, induction supply and the displayed three-switch history
have separate Lean proofs. The failed two-query policy is an independent
program result on this input, including compatible internal reselection.
Neither result establishes a uniform repair bound or occurrence supply.
"""

from functools import lru_cache
from hashlib import sha256
from itertools import groupby
import json
from pathlib import Path

from audit_actual_fibre_supply import physical_steps
from audit_boundary_observation import components, proper
from audit_diamond_sources import read_rows, require
from audit_five_triangle_collapse import graph
from audit_independent_repair import complete_patch
from audit_neighbour_release import vector
from audit_odd_mesh import cycle_census


ROOT = Path(__file__).resolve().parents[3]
HERE = Path(__file__).resolve().parent
EXAMPLE = 'lean/fourcolor-classical/MettapediaFourColor/StripHoleSurgeryExample.lean'
SOURCE_SHA = '932265e50ca2493734dc03f20b4259d6506e968b6cbd8bc16b48f9f53083ae82'


def rotation_faces(stars):
    faces = set()
    for u, row in enumerate(stars):
        require(len(row) == len(set(row)) and u not in row, 'Bad cyclic row')
        for v in row:
            require(u in stars[v], 'Missing opposite dart')
            w = stars[v][(stars[v].index(u) + 1) % len(stars[v])]
            require(v in stars[w], 'Missing facial edge')
            require(stars[w][(stars[w].index(v) + 1) % len(stars[w])] == u,
                    'The face does not close after three steps')
            face = (u, v, w)
            faces.add(min(face, face[1:] + face[:1], face[2:] + face[:2]))
    darts = sum(map(len, stars))
    require(len(stars) - darts // 2 + len(faces) == 2, 'Wrong Euler balance')
    visited, todo = set(), [0]
    while todo:
        v = todo.pop()
        if v not in visited:
            visited.add(v)
            todo.extend(set(stars[v]) - visited)
    require(len(visited) == len(stars), 'Disconnected map')
    return sorted(faces)


def union_queries(adj, colouring):
    """All nonempty unions of actual components for one current colour pair."""
    for (a, b), steps in groupby(physical_steps(adj, colouring), lambda row: row[1][:2]):
        supports = [0]
        for _, (_, _, component) in steps:
            supports += [support | component for support in supports]
        for support in supports[1:]:
            yield bytes(c ^ (a ^ b) if support >> v & 1 else c
                        for v, c in enumerate(colouring))


def audit():
    raw = (HERE / 'D0099.conf').read_bytes()
    require(sha256(raw).hexdigest() == SOURCE_SHA, 'Changed D0099 source pin')
    ring, source = graph(raw)
    require((ring, len(source)) == (11, 19), 'Wrong source dimensions')
    text = (ROOT / EXAMPLE).read_text()
    ambient, smaller = (vector(text, name) for name in ('ambientStar', 'smallerStar'))
    initial = bytes(vector(text, 'initialValues', True))
    chains = vector(text, 'chains')
    pairs = vector(text, 'pairs', True)
    final_core = vector(text, 'finalCore', True)
    require((len(ambient), len(smaller), len(initial)) == (39, 38, 38),
            'Wrong map carriers')
    old_faces, new_faces = rotation_faces(ambient), rotation_faces(smaller)
    require(sum(map(len, ambient)) == 222 and sum(map(len, smaller)) == 216,
            'Wrong strict dart decrease')
    require(set(f for f in old_faces if 38 not in f) <= set(new_faces),
            'A retained oriented face changed')
    read = lambda v: v if v < ring else v + 20
    for u, row in enumerate(source):
        require(all(read(v) in ambient[read(u)] for v in row), 'Missing source edge')
    for u in range(ring, len(source)):
        require(set(ambient[read(u)]) == {read(v) for v in source[u]},
                'Incomplete source core star')
    for u, _, *row in read_rows(raw.decode())[1:]:
        expected = [read(v - 1) for v in row]
        actual = ambient[read(u - 1)]
        require(any(actual == expected[k:] + expected[:k] for k in range(len(expected))),
                'Changed prescribed cyclic order')
    retained = tuple(frozenset(row) - {38} for row in ambient[:38])
    for u, row in enumerate(smaller):
        diagonals = {36, 37} if u == 0 else {0} if u in (36, 37) else set()
        require(set(row) == retained[u] | diagonals, 'Not the specified hole surgery')
    require(ambient[38] == [0, 1, 36, 37, 10], 'Changed degree-five hole')
    require(len(ambient[8]) == 7, 'Changed high boundary port')
    geometry = cycle_census(old_faces)
    require(geometry['minimum_degree'] == 5 and geometry['obstructing_cycles'] == 0,
            'Changed source-preserving geometric test domain')
    proper(dict(enumerate(map(set, smaller))), dict(enumerate(initial)))
    proper(dict(enumerate(retained)), dict(enumerate(initial)))
    prior = tuple(frozenset(v for v in source[u] if v < 18) for u in range(18))

    @lru_cache(None)
    def prefixes(exterior):
        colours = list(exterior[:ring]) + [-1] * 7
        result = []

        def visit():
            choices = [(v, set(range(4)) - {colours[w] for w in prior[v] if colours[w] >= 0})
                       for v in range(ring, 18) if colours[v] < 0]
            if not choices:
                witness = bytes(exterior) + bytes(colours[ring:])
                proper(dict(enumerate(retained)), dict(enumerate(witness)))
                result.append(witness)
                return
            v, allowed = min(choices, key=lambda row: (len(row[1]), -len(prior[row[0]]), row[0]))
            for c in sorted(allowed):
                colours[v] = c
                visit()
                colours[v] = -1

        visit()
        return tuple(result)

    @lru_cache(None)
    def extends(boundary):
        return complete_patch(source, boundary) is not None

    @lru_cache(None)
    def one_query(exterior):
        if extends(exterior[:ring]):
            return True
        return any(extends(target[:ring]) for chosen in prefixes(exterior)
                   for target in union_queries(retained, chosen))

    selections = prefixes(initial[:31])
    require(len(selections) == 1 and selections[0] == initial,
            'Changed initial joint seven-vertex witness')
    require(not one_query(initial[:31]), 'A one-query repair exists')
    first_queries, middle_witness_counts = 0, []
    for chosen in selections:
        for middle in union_queries(retained, chosen):
            first_queries += 1
            middle_witness_counts.append(len(prefixes(middle[:31])))
            require(not one_query(middle[:31]), 'A two-query repair exists')
    require(first_queries == 16 and set(middle_witness_counts) == {1},
            'Changed exhaustive intermediate selection domain')

    current = initial
    command_sizes = []
    for chain, pair in zip(chains, pairs, strict=True):
        require(chain and all(v in retained[u] for u, v in zip(chain, chain[1:])),
                'A displayed support is not connected')
        support = next(block for block in components(dict(enumerate(retained)),
                       dict(enumerate(current)), pair) if chain[0] in block)
        require(support == set(chain), 'Not a full current physical component')
        a, b = pair
        current = bytes(c ^ (a ^ b) if v in support else c for v, c in enumerate(current))
        proper(dict(enumerate(retained)), dict(enumerate(current)))
        command_sizes.append(len(support))
    require(len(command_sizes) == 3 and extends(current[:ring]),
            'Displayed three-switch repair does not close the source')
    whole = list(current[:31]) + final_core
    proper(dict(enumerate(map(set, ambient))), dict(enumerate(whole)))
    require(whole[:31] == list(current[:31]), 'Reconstruction changes the final exterior')
    return {'classification': 'INDEPENDENT_PROGRAM_REPLAY',
            'source_sha256': SOURCE_SHA, 'example': EXAMPLE,
            'example_sha256': sha256(text.encode()).hexdigest(),
            'ambient_vertices': 39, 'smaller_vertices': 38,
            'ambient_darts': 222, 'smaller_darts': 216,
            'geometry': geometry, 'initial_seven_vertex_witnesses': 1,
            'first_component_union_queries_exhausted': first_queries,
            'intermediate_seven_vertex_witness_counts': sorted(set(middle_witness_counts)),
            'repair_with_at_most_two_queries': False,
            'actual_single_component_switches': 3, 'component_sizes': command_sizes,
            'whole_colouring_checked': True,
            'scope': 'One literal source-preserving sphere and genuine smaller-map colouring. '
                     'The two-query policy fails even with compatible internal reselection. '
                     'The displayed three-switch repair is not a universal three-query theorem, '
                     'a varying internal family or geometric occurrence supply.'}


if __name__ == '__main__':
    print(json.dumps(audit(), indent=2))
