#!/usr/bin/env python3
"""Read the fan interface and complete adjacency from an existing native sphere.

The universal port and whole-graph interpretation are Lean theorems. This
independent control reads actual hub and petal rotations before comparing
the reconstructed model. Only the saved minimum-degree-five sphere is
admitted; the two smaller controls do not satisfy that degree domain.
"""
from argparse import ArgumentParser
from hashlib import sha256
from itertools import combinations
from pathlib import Path
import json

from audit_winn_mixed_pair_repair import family
from bounded_fan_geometry import geometry

if not __debug__:
    raise SystemExit('Run without optimization: assertions are audit checks.')

MODULES = ['FanSevenNativePorts', 'FanSevenAmbientModel',
           'FanSevenMinimalModel', 'FanSevenAmbientAudit']


def control(source):
    stars = family(source, 'nativeStars', 2)
    H = {v: set(ns) for v, ns in enumerate(stars)}
    hub, rim = 8, stars[8]
    assert len(rim) == 7 and all(len(stars[v]) >= 5 for v in rim)
    assert all(len(stars[v]) == 5 for v in rim[3:])
    def point(i, k):
        ns = stars[rim[i]]
        return ns[(ns.index(rim[(i+1) % 7])+k) % len(ns)]
    hats = [point((i+1) % 7, 3) for i in range(7)]
    ports = rim[:3] + hats[2:]
    assert ports == list(range(8)) and len(set(ports)) == 8
    core = {hub} | set(rim[3:])
    assert set(ports).isdisjoint(core)
    assert all(ports[(i+1) % 8] in H[v] for i, v in enumerate(ports))
    assert all(w not in H[v] for v in ports[3::2] for w in ports[3::2])
    rows = []
    for i in range(3, 7):
        row = [rim[(i+1) % 7], hub, rim[i-1], hats[i-1], hats[i]]
        assert [point(i, p) for p in range(5)] == row
        assert set(row) == H[rim[i]] and len(set(row)) == 5
        rows.append(row)
    for a, b, c in combinations(H, 3):
        if b in H[a] and c in H[b] and a in H[c]:
            assert stars[a][(stars[a].index(b)+1) % len(stars[a])] == c or \
                stars[a][(stars[a].index(c)+1) % len(stars[a])] == b
    for a in H:
        for b in H[a]:
            for c in H[b] - {a}:
                for d in (H[c] & H[a]) - {b}:
                    assert c in H[a] or d in H[b]
    fan = geometry(7)
    outside = set(H) - core
    for v in H:
        expected = set(fan['adjacency'].get(v, ()))
        if v in outside:
            expected |= H[v] & outside
        assert expected == H[v]
    return dict(vertices=len(stars), hub=hub, complete_rim=rim,
                minimum_degree=min(map(len, stars)), ordered_ports=ports,
                core_vertices=sorted(core), complete_prescribed_stars=rows,
                distinct_ports=True, selected_hats_independent=True,
                all_triangles_facial=True, all_four_cycles_chorded=True,
                entire_ambient_adjacency_exact=True, exterior_vertices_retained=len(outside))


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--kernel-report', type=Path)
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    repo = Path(__file__).resolve().parents[3]
    directory = repo / 'lean/fourcolor-classical/MettapediaFourColor'
    mixed = (directory/'FanMixedPairNative.lean').read_text()
    result = dict(status='EXACT_NATIVE_FAN_PORTS_AND_WHOLE_AMBIENT_GRAPH',
        source_sha256={m: sha256((directory/(m+'.lean')).read_bytes()).hexdigest() for m in MODULES},
        native_input_sha256=sha256(mixed.encode()).hexdigest(),
        theorem_scope='Every native degree-seven hub with four consecutive degree-five '
                      'rim vertices and all other rim degrees at least five, using '
                      'the native minimal-counterexample short-cycle geometry. Eight '
                      'distinct ordered ports, all boundary edges, independent selected '
                      'hats, complete petal adjacency and an isomorphism to the entire '
                      'actual graph, retaining every exterior vertex and edge.',
        fixed_control=control(mixed),
        excluded_smaller_controls='The two thirteen-vertex controls have a rim vertex '
                                  'of degree four and are outside this native domain.',
        new_colouring_tables=False, new_original_certificate_removals=0,
        complete_assembly=dict(coverage_entries=633, original_certificates=533, rules=32),
        remaining='Transport the original ordered rotation and actual minimality through '
                  'this whole graph isomorphism, then integrate the exclusion and audit '
                  'the R024 replacement. Higher-degree source coverage remains separate.')
    if args.kernel_report:
        report = json.loads(args.kernel_report.read_text())
        assert report['completed']
        assert [row['module'] for row in report['modules']] == ['MettapediaFourColor.'+m for m in MODULES]
        assert all(row['exit_code'] == 0 and row['source_sha256'] == result['source_sha256'][m]
                   for row, m in zip(report['modules'], MODULES))
        for row, m in zip(report['modules'], MODULES):
            compiled = directory.parent/'.lake/build/lib/lean/MettapediaFourColor'/(m+'.olean')
            assert sha256(compiled.read_bytes()).hexdigest() == row['olean_sha256']
        result['kernel'] = [{k: row[k] for k in ('module', 'source_sha256', 'olean_sha256',
                           'olean_bytes', 'frontend_wall_seconds')} for row in report['modules']]
    text = json.dumps(result, indent=2)+'\n'
    if args.output:
        args.output.write_text(text)
    print(text, end='')


if __name__ == '__main__':
    main()
