#!/usr/bin/env python3
"""Replay both actual pentacaps and the degree-six complement on fixed sources."""
import json

import networkx as nx

from check_arbitrary_cap_band import assemble, wheel
from check_native_five_peeling import native, outer_boundary


def check(height, row_index, twist):
    model = assemble(wheel(5), wheel(5), height, twist)
    dual, incident, around, orders = native(model)
    row = [('row', row_index, i) for i in range(5)]
    opened = dual.copy()
    opened.remove_edges_from(incident[frozenset((row[i], row[(i+1)%5]))]
                             for i in range(5))
    caps = []
    for original in sorted(nx.connected_components(opened), key=lambda s: (len(s), min(s))):
        shore = original
        while len(shore) > 15:
            shore = shore-set(outer_boundary(shore, orders))
        assert len(shore) == 15
        interior = shore-set(outer_boundary(shore, orders))
        centres = [v for v, faces in around.items() if faces == interior]
        assert len(centres) == 1
        centre = centres[0]
        cap = {centre, *model['graph'][centre]}
        assert len(cap) == 6
        assert all(model['graph'].degree(v) == 5 for v in cap)
        assert all(around[v] <= original for v in cap)
        caps.append(cap)
    assert len(caps) == 2 and not caps[0] & caps[1]
    defects = {v for v in model['graph'] if model['graph'].degree(v) == 5}
    assert len(defects) == 12 and caps[0] | caps[1] == defects
    complement = set(model['graph'])-defects
    assert all(model['graph'].degree(v) == 6 for v in complement)
    return dict(source_vertices=len(model['vertices']), height=height, row=row_index,
                twist=twist, actual_cap_sizes=[6, 6], disjoint=True,
                all_original_cap_stars_on_opposite_shores=True,
                exact_degree_five_union=12, degree_six_complement=len(complement))


if __name__ == '__main__':
    print(json.dumps(dict(status='native antipodal pentacap controls passed',
                         cases=[check(*args) for args in [(2, 1, 2), (5, 2, 4)]],
                         scope='Two preserved native sources. These finite checks '
                               'are not universal cylinder recognition or colouring.'), indent=2))
