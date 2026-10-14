"""Replay native L0 port returns on the preserved 40/44 occurrence.

The universal implication is in L0NativeShoreGeometry. This program
checks admission and exact source coordinates on the retained example.
It adds no graph census and does not test colouring selection.
"""
from collections import Counter
from pathlib import Path
import argparse
import hashlib
import json

import networkx as nx
from check_l0_facial_history_obstruction import facewalk

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[2]
LEAN = REPO / 'lean/mettapedia/Mettapedia/GraphTheory/FourColor'


def replay():
    source = HERE / 'l0-neutral-minimum-input.json'
    case = json.loads(source.read_text())
    old = {int(v): ws for v, ws in case['smaller_rotation'].items()}
    new = {int(v): ws for v, ws in case['larger_rotation'].items()}
    path = case['path']
    # Source ports point out of the path. Exterior darts reverse them.
    inside_ports = list(map(tuple, case['ports']))
    ports = [(v, u) for u, v in inside_ports]
    retained = set(old) - set(path)
    assert [path.index(v) for u, v in ports] == [0, 2, 3, 3, 1, 0]
    assert len(path) == 4 and len(set(ports)) == 6
    source_faces = []
    for rotation in (old, new):
        assert all(len(ws) == len(set(ws)) == 3 for ws in rotation.values())
        assert all(u in rotation[v] for u, ws in rotation.items() for v in ws)
        graph = nx.Graph((u, v) for u, ws in rotation.items() for v in ws)
        assert nx.node_connectivity(graph) == 3
        faces = facewalk(rotation)
        assert len(rotation) - graph.number_of_edges() + len(faces) == 2
        assert all(len({u for u, _ in face}) == len(face) for face in faces)
        counts = Counter(map(len, faces))
        assert counts[5] == 12 and set(counts) <= {5, 6}
        source_faces.append(faces)
    graph = nx.Graph((u, v) for u in retained for v in old[u] if v in retained)
    assert set(graph) == retained and nx.is_connected(graph)

    def open_phi(d):
        u, v = d
        if v in retained:
            u, v = v, u
        return u, old[u][(old[u].index(v) + 1) % 3]

    permutation, lengths = [], []
    for port in ports:
        d, length = open_phi(port), 1
        visited = {port}
        while d not in ports:
            assert d not in visited
            visited.add(d)
            d, length = open_phi(d), length + 1
        permutation.append(ports.index(d))
        lengths.append(length)
    assert permutation == [5, 0, 1, 2, 3, 4]

    # Sewing preserves exterior dart observations and their multiplicities.
    old_face = {d: i for i, face in enumerate(source_faces[0]) for d in face}
    new_face = {d: i for i, face in enumerate(source_faces[1]) for d in face}
    mapping = {}
    for u in retained:
        for slot, v in enumerate(old[u]):
            target = new[u][slot]
            for before, after in (((u, v), (u, target)), ((v, u), (target, u))):
                a, b = old_face[before], new_face[after]
                if a in mapping:
                    assert mapping[a] == b
                else:
                    mapping[a] = b
    assert len(mapping) == len(source_faces[0])
    assert len(set(mapping.values())) == len(mapping)
    sectors = [old_face[d] for d in inside_ports]
    assert len(set(sectors)) == 6
    increases = [len(source_faces[1][mapping[i]]) - len(source_faces[0][i])
                 for i in sectors]
    assert increases == [1, 0, 0, 1, 0, 0]
    # Sector p+1 receives the length change of the arc departing from p.
    assert [increases[(p + 1) % 6] for p in range(6)] == [0, 0, 1, 0, 0, 1]

    names = ['OpenTangleVertexSeparation', 'BoundaryAlternatingCycles',
             'OpenTangleBoundaryCycles', 'OpenTangleInteriorFaces',
             'L0ShoreBoundary', 'L0NativeShoreGeometry', 'L0NativeShoreGeometryAudit']
    files = [Path(__file__).resolve(), source,
             HERE / 'check_l0_facial_history_obstruction.py']
    files += [LEAN / (name + '.lean') for name in names]
    return {
        'native_endpoint_vertices': [len(old), len(new)],
        'native_vertex_connectivity': [3, 3],
        'spherical_rotations_and_face_lengths_checked': True,
        'path_port_owners': [0, 2, 3, 3, 1, 0],
        'exterior_components': 1,
        'exterior_first_return': permutation,
        'open_return_times': lengths,
        'unchanged_exterior_face_correspondence_checked': True,
        'arc_length_increases': [0, 0, 1, 0, 0, 1],
        'new_graphs': 0,
        'colouring_selection_tested': False,
        'sha256': {str(p.relative_to(REPO)): hashlib.sha256(p.read_bytes()).hexdigest()
                   for p in files}}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args()
    result = replay()
    receipt = HERE / 'l0-native-shore-geometry-measurements.json'
    if args.check:
        assert json.loads(receipt.read_text())['program_result'] == result
        print('Native L0 source geometry and ordered return replay passed.')
    else:
        print(json.dumps(result, indent=2))


if __name__ == '__main__':
    main()
