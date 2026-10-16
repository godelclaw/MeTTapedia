"""Replay the published opposite-diagonal lock at the preserved native opening.

The single a-graph is the icosahedron minus the middle path diagonal.
Its reached vertex-colouring class has six states modulo global palette
permutation, all identifying the designated opposite pair. The preserved
actual exterior component repair stays in that class and colours the L0
rim. No other graph or initial-field census is performed.
"""
from pathlib import Path
from itertools import combinations
import argparse
import hashlib
import json
import re

import networkx as nx

from check_branched_constructor_repair import edge, old_path_field
from check_l0_facial_history_obstruction import components, facewalk
from check_l0_path_preservation import replay as native_replay

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
INPUT = HERE/'l0-path-preservation-input.json'
PROOF = ROOT/'lean/mettapedia/Mettapedia/GraphTheory/FourColor/L0LockedDiagonalBridge.lean'
RECEIPT = HERE/'l0-locked-diagonal-bridge-replay.json'


def canonical(colouring):
    names = {}
    return tuple(names.setdefault(value, len(names)) for value in colouring)


def proper(colouring, edges):
    return all(colouring[a] != colouring[b] for a, b in edges)


def reached_class(start, edges, size):
    neighbours = {v: set() for v in range(size)}
    for a, b in edges:
        neighbours[a].add(b); neighbours[b].add(a)
    initial = canonical(start)
    reached, queue = {initial}, [initial]
    for current in queue:
        for a, b in combinations(range(4), 2):
            unseen = {i for i, value in enumerate(current) if value in (a, b)}
            while unseen:
                root = min(unseen); component, walk = {root}, [root]
                unseen.remove(root)
                for v in walk:
                    for w in neighbours[v] & unseen:
                        component.add(w); walk.append(w); unseen.remove(w)
                following = canonical(tuple(a+b-value if i in component else value
                                            for i, value in enumerate(current)))
                assert proper(following, edges)
                if following not in reached:
                    reached.add(following); queue.append(following)
    return reached


def replay():
    native = native_replay()
    raw = json.loads(INPUT.read_text())
    rotation = {int(v): ws for v, ws in raw['smaller_rotation'].items()}
    path, ports = raw['path'], raw['ports']
    physical = list(map(tuple, raw['exterior_edges']))
    initial = tuple(raw['initial_field'])
    full = dict(zip(physical, initial)) | old_path_field(path, ports, initial[-6:])
    faces = facewalk(rotation)
    face_of = {d: i for i, face in enumerate(faces) for d in face}
    dual_edges = {tuple(sorted((face_of[e], face_of[e[::-1]]))) for e in full}
    assert len(faces) == 12
    assert nx.is_isomorphic(nx.Graph(list(dual_edges)), nx.icosahedral_graph())
    removed = [tuple(sorted((face_of[(v, w)], face_of[(w, v)])))
               for v, w in zip(path, path[1:])]
    assert removed == [(0, 1), (0, 3), (3, 4)]
    u, v = removed[1]
    triangles = [{face_of[(z, w)] for w in rotation[z]} for z in path]
    x, = triangles[1]-{u, v}; y, = triangles[2]-{u, v}
    assert (x, y) == (1, 4)
    a_graph = dual_edges-{(u, v)}
    opened_dual = dual_edges-set(removed)
    dual_order = [tuple(sorted((face_of[e], face_of[e[::-1]]))) for e in physical]
    assert set(dual_order) == opened_dual

    def potential(field):
        gradients = dict(zip(dual_order, field))
        neighbours = {f: set() for f in range(len(faces))}
        for a, b in opened_dual:
            neighbours[a].add(b); neighbours[b].add(a)
        values = [None]*len(faces); values[0] = 0; queue = [0]
        for a in queue:
            for b in neighbours[a]:
                value = values[a] ^ gradients[tuple(sorted((a, b)))]
                if values[b] is None:
                    values[b] = value; queue.append(b)
                else:
                    assert values[b] == value
        assert None not in values and proper(values, opened_dual)
        return tuple(values)

    current = initial
    for step in raw['repair']:
        pair, selected = tuple(step['pair']), set(step['component'])
        assert selected in list(map(set, components(current, list(map(set, raw['incidence'])), pair)))
        current = tuple(sum(pair)-value if i in selected else value for i, value in enumerate(current))
        assert current == tuple(step['field'])
    before, after = potential(initial), potential(current)
    assert proper(before, a_graph) and proper(after, a_graph)
    reached = reached_class(before, a_graph, len(faces))
    assert len(reached) == 6 and all(c[x] == c[y] for c in reached)
    assert canonical(after) in reached
    assert before[u] != before[v] and after[u] == after[v]
    proof = PROOF.read_text()
    encoded = re.search(r'^def ends[\s\S]*?!\[([\s\S]*?)\]\n', proof, re.MULTILINE)
    assert [tuple(map(int, p)) for p in re.findall(r'\((\d+),(\d+)\)', encoded[1])] == dual_order
    palette = {'0': 0, 'red': 1, 'blue': 2, 'purple': 3}
    encoded = re.search(r'^def potential[\s\S]*?then !\[([^\]]+)\][\s\S]*?else !\[([^\]]+)\]', proof, re.MULTILINE)
    assert tuple(palette[v.strip()] for v in encoded[1].split(',')) == after
    assert tuple(palette[v.strip()] for v in encoded[2].split(',')) == before
    return {
        'paper': 'https://arxiv.org/abs/1511.06872v7', 'paper_location': 'Section6, Figure6.1',
        'input_sha256': hashlib.sha256(INPUT.read_bytes()).hexdigest(),
        'proof_sha256': hashlib.sha256(PROOF.read_bytes()).hexdigest(),
        'native_endpoints': native['native_endpoints'],
        'removed_dual_edges': list(map(list, removed)), 'dual_edge_order': list(map(list, dual_order)),
        'a_graph_deleted_diagonal': [u, v], 'designated_opposite_pair': [x, y],
        'a_graph_reached_states_modulo_palette': len(reached),
        'designated_pair_equal_in_every_reached_state': True,
        'actual_exterior_repair_switches': len(raw['repair']),
        'actual_repair_remains_in_same_a_graph_class': True,
        'deleted_diagonal_equal_after_repair': True,
        'literal_larger_rim_colouring': True,
        'kernel_scope': 'Both complete potentials read the actual before/after exterior fields. Both are proper on the literal a-graph edge set and retain equality on the designated opposite pair. The existing actual component switch supplies the literal L0 rim.',
        'program_scope': 'Native geometry, exact embedded dual identification, and exhaustive closure of this single six-state vertex-colouring class modulo palette.',
        'rejected_claim': 'This published opposite-pair Kempe lock obstructs the literal larger L0 rim.',
        'new_graph_inputs': 0, 'new_initial_fields': 0, 'new_orbit_tables': 0,
        'uniform_selection_proved': False, 'universal_L0_refuted': False,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args()
    result = replay()
    if args.check:
        assert result == json.loads(RECEIPT.read_text()), 'Replay receipt differs.'
    else:
        # Store the compact receipt, without the six class members.
        RECEIPT.write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps({k: result[k] for k in (
        'a_graph_reached_states_modulo_palette', 'actual_repair_remains_in_same_a_graph_class',
        'literal_larger_rim_colouring', 'uniform_selection_proved', 'universal_L0_refuted')}))


if __name__ == '__main__':
    main()
