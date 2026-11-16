#!/usr/bin/env python3
"""Check the five-port Euler/interior argument on four fixed native sources."""
from collections import defaultdict
from itertools import combinations
import json
import networkx as nx

from check_arbitrary_cap_band import assemble, wheel
from check_thin_cap_palette_obstruction import models
from check_native_five_boundaries import boundaries


def replay(model, row):
    known = boundaries(model, row)
    triangles = model['triangles']
    incidence = defaultdict(list)
    around = defaultdict(set)
    for f, triangle in enumerate(triangles):
        for e in combinations(triangle, 2):
            incidence[frozenset(e)].append(f)
        for v in triangle:
            around[v].add(f)
    dual = nx.Graph()
    dual.add_nodes_from(range(len(triangles)))
    dual.add_edges_from(incidence.values())
    opened = dual.copy()
    opened.remove_edges_from(incidence[frozenset((row[i], row[(i+1) % 5]))] for i in range(5))
    shores = sorted(nx.connected_components(opened), key=lambda s: (len(s), min(s)))
    output = []
    for shore, observed in zip(shores, known['shores']):
        boundary = {f for f in shore if set(triangles[f]) & set(row)}
        length = len(boundary)
        assert length == observed['actual_simple_boundary_length']
        patch = dual.subgraph(shore)
        ports = {v for v in shore if patch.degree(v) == 2}
        assert len(ports) == 5 and ports <= boundary
        pure = {v for v in model['vertices'] if around[v] <= shore}
        vertices, edges, faces = len(shore), patch.number_of_edges(), len(pure)
        assert vertices - edges + faces == 1
        assert 2*edges == 3*vertices - 5
        assert 2*edges - length == sum(model['graph'].degree(v) for v in pure)
        assert 2*edges - length >= 5*faces
        assert vertices >= 2*length - 5
        interior = shore - boundary
        interior_edges = dual.subgraph(interior).number_of_edges()
        assert interior_edges >= len(interior)
        inward = [(u, v) for u, v in dual.edges() if (u in interior) != (v in interior)]
        assert len(inward) + 5 <= length
        if vertices > 5:
            assert interior and nx.cycle_basis(dual.subgraph(interior))
            assert nx.cycle_basis(dual.subgraph(set(dual)-interior))
            assert len(inward) >= 5 and length >= 10
        else:
            assert vertices == length == 5 and not interior and len(pure) == 1
        output.append(dict(shore_vertices=vertices, boundary_vertices=length,
                           degree_two_ports=5, inner_faces=faces,
                           strict_interior_vertices=len(interior), strict_interior_edges=interior_edges,
                           actual_inward_cut_edges=len(inward),
                           trivial_five_vertex_shore=vertices == 5))
    return dict(source_vertices=len(model['vertices']), shores=output,
                unfilled=known['cut']['degree_five_fillings'] == 0)


def main():
    checks = []
    for height, index, twist in [(1, 0, 0), (2, 1, 2), (5, 2, 4)]:
        model = assemble(wheel(5), wheel(5), height, twist)
        checks.append(replay(model, [('row', index, i) for i in range(5)]))
    residual, _, _, _, _ = models()
    hub = next(v for v in sorted(residual['graph']) if residual['graph'].degree(v) == 5)
    checks.append(replay(residual, residual['rings'][hub]))
    print(json.dumps(dict(status='fixed native five-port density and inward-cut checks passed',
                         cases=checks,
                         scope='Fixed native geometric controls of the Euler/forest mechanism. These computations do not prove universal ring attachment classification, finite peeling or cylinder recognition.'), indent=2))


if __name__ == '__main__':
    main()
