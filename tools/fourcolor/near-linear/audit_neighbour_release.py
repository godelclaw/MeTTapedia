#!/usr/bin/env python3
"""Independently replay the two actual neighbour-release consumers.

This checks literal rotations, complete source stars, quotient colourings,
fresh physical components and whole-map colourings. Kernel trust and the
uniform law are checked separately by StripNeighbourAudit.
"""

import ast
from hashlib import sha256
import json
from pathlib import Path
import re

from audit_boundary_observation import components, proper
from audit_five_triangle_collapse import graph
from audit_independent_repair import complete_patch
from audit_odd_mesh import cycle_census


ROOT = Path(__file__).resolve().parents[3]
HERE = Path(__file__).resolve().parent
MODULES = ROOT / 'lean/fourcolor-classical/MettapediaFourColor'
SOURCE_SHA = '932265e50ca2493734dc03f20b4259d6506e968b6cbd8bc16b48f9f53083ae82'
BASE_SHA = 'deeef60beff868e270b4db6dacc8d43f03d5925a56fc019ff50a87290464c1eb'


def require(assertion, message):
    if not assertion:
        raise ValueError(message)


def vector(text, declaration, palette=False):
    line = re.search(r'^def ' + declaration + r'[^\n]* := !(.+)$', text, re.M)
    require(line is not None, 'Missing vector ' + declaration)
    payload = line[1]
    if palette:
        payload = re.sub(r'c([0-3])', r'\1', payload)
    return ast.literal_eval(payload)


def rotation_geometry(stars):
    require(len(stars) == 39, 'Wrong ambient vertex count')
    faces = set()
    for u, row in enumerate(stars):
        require(len(row) == len(set(row)) and u not in row, 'Bad neighbour row')
        for v in row:
            require(u in stars[v], 'Asymmetric adjacency')
            w = stars[v][(stars[v].index(u) + 1) % len(stars[v])]
            require(v in stars[w], 'Missing facial edge')
            require(stars[w][(stars[w].index(v) + 1) % len(stars[w])] == u,
                    'Face is not triangular')
            face = (u, v, w)
            faces.add(min(face, face[1:] + face[:1], face[2:] + face[:2]))
    darts = sum(map(len, stars))
    require(darts == 222 and len(faces) == 74, 'Wrong spherical counts')
    require(39 - darts // 2 + len(faces) == 2, 'Euler balance fails')
    return sorted(faces)


def audit():
    source_raw = (HERE / 'D0099.conf').read_bytes()
    base_raw = (MODULES / 'StripHighPortExample.lean').read_bytes()
    require(sha256(source_raw).hexdigest() == SOURCE_SHA, 'Changed source pin')
    require(sha256(base_raw).hexdigest() == BASE_SHA, 'Changed base sphere pin')
    example = (MODULES / 'StripNeighbourExample.lean').read_text()
    repair = (MODULES / 'StripNeighbourRepair.lean').read_text()
    ring, source = graph(source_raw)
    require(ring == 11 and len(source) == 19, 'Wrong source dimensions')
    base = vector(base_raw.decode(), 'star')
    common_text = example.split('def commonStar', 1)[1].split('def star', 1)[0]
    extra_text = example.split('def star', 1)[1].split('theorem row_nodup', 1)[0]
    common_changes = {int(v): ast.literal_eval(row) for v, row in
                      re.findall(r'^  \| (\d+) => (\[[^\n]+\])$', common_text, re.M)}
    extra_changes = {int(v): ast.literal_eval(row) for v, row in
                     re.findall(r'^    \| (\d+) => (\[[^\n]+\])$', extra_text, re.M)}
    require(set(common_changes) == {17, 18, 20, 28}, 'Wrong first flip rows')
    require(set(extra_changes) == {3, 14, 24, 29}, 'Wrong second flip rows')
    initial_match = re.search(r'def initialValues[\s\S]+?then \(!(\[[^\]\n]+\])\)', example)
    require(initial_match is not None, 'Missing initial colouring')
    initial = ast.literal_eval(re.sub(r'c([0-3])', r'\1', initial_match[1]))
    quotient = vector(example, 'quotientVertex')
    quotient_colours = vector(example, 'quotientValue', True)
    chain_match = re.search(r'^def firstChain[^\n]+ := (\[[^\n]+\])$', example, re.M)
    require(chain_match is not None, 'Missing connected component chain')
    chain = ast.literal_eval(chain_match[1])
    core = vector(repair, 'coreColour', True)
    reading = list(range(11)) + list(range(31, 39))
    source_fold = list(range(11)) + [11, 11, 12, 13, 11, 14, 15, 16]
    folded_source = [set() for _ in range(17)]
    for u, row in enumerate(source):
        for v in row:
            if source_fold[u] != source_fold[v]:
                folded_source[source_fold[u]].add(source_fold[v])
    results = []
    for second in (False, True):
        stars = [common_changes.get(v, base[v]) for v in range(39)]
        if second:
            stars = [extra_changes.get(v, stars[v]) for v in range(39)]
        faces = rotation_geometry(stars)
        ambient = dict(enumerate(map(set, stars)))
        exterior = {v: ambient[v] & set(range(31)) for v in range(31)}
        require(all(ambient[reading[u]] == {reading[v] for v in source[u]}
                    for u in range(11, 19)), 'Incomplete source core star')
        require(all(reading[v] in ambient[reading[u]]
                    for u, row in enumerate(source) for v in row), 'Missing source edge')
        proper(exterior, dict(enumerate(initial)))
        qadj = [set() for _ in range(37)]
        for u, row in ambient.items():
            for v in row:
                if quotient[u] != quotient[v]:
                    qadj[quotient[u]].add(quotient[v])
        proper(dict(enumerate(qadj)), dict(enumerate(quotient_colours)))
        require(all(initial[v] == quotient_colours[quotient[v]] for v in range(31)),
                'Exterior is not the supplied quotient input')
        support = next(block for block in components(exterior, dict(enumerate(initial)), (0, 1))
                       if 1 in block)
        require(set(chain) == support, 'Chain is not the actual complete component')
        require(all(v in exterior[u] for u, v in zip(chain, chain[1:])), 'Disconnected chain')
        require({1, 3, 6, 12} <= support and 8 not in support, 'Wrong port connections')
        require(exterior[2] == {1, 3, 12, 15, 29}, 'Changed release star')
        require([initial[v] for v in (1, 3, 12, 15, 29)] == [1, 1, 1, 2, 2],
                'Wrong old neighbour colours')
        middle = [c ^ 1 if v in support else c for v, c in enumerate(initial)]
        proper(exterior, dict(enumerate(middle)))
        require(complete_patch(tuple(map(frozenset, folded_source)), tuple(middle[:11])) is None,
                'Intermediate boundary unexpectedly extends to the fold')
        second_support = next(block for block in components(exterior, dict(enumerate(middle)), (1, 3))
                              if 2 in block)
        require(second_support == {2}, 'Fresh component is not the released singleton')
        final = [c ^ 2 if v in second_support else c for v, c in enumerate(middle)]
        proper(exterior, dict(enumerate(final)))
        proper(ambient, dict(enumerate(final + core)))
        geometry = cycle_census(faces)
        require(geometry['minimum_degree'] >= 5 and geometry['obstructing_cycles'] == 0,
                'Changed finite geometric test domain')
        results.append({'second_flip': second, 'ambient_vertices': 39, 'ambient_darts': 222,
                        'quotient_vertices': 37, 'quotient_edges': sum(map(len, qadj)) // 2,
                        'first_component_vertices': len(support), 'second_component_vertices': 1,
                        'actual_switches': 2, 'middle_fold_compatible': False,
                        'whole_colouring_checked': True, 'geometry_program_check': geometry})
    return {'classification': 'INDEPENDENT_PROGRAM_REPLAY; UNIFORM_LAW_AND_TRUST_AUDITED_IN_LEAN',
            'source_sha256': SOURCE_SHA, 'base_fixture_sha256': BASE_SHA,
            'consumers': results, 'scope': 'Two actual surrounding maps; no universal selection or supply claim.'}


if __name__ == '__main__':
    print(json.dumps(audit(), indent=2))
