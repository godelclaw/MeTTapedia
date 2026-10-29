#!/usr/bin/env python3
"""Check exposed native star arcs and replay the supplied fan reduction.

The connectedness theorem works on arbitrary finite exteriors. These
fixed controls read its middle facial corner and bypass paths from the
original rotations, then independently replay the literal smaller map
and physical reconstruction. No precomputed exterior tour is read.
"""
from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path
import json

from audit_winn_literal_fan_quotient import CLUSTER, control
from audit_winn_mixed_pair_repair import family

if not __debug__:
    raise SystemExit('Run without optimization: assertions are audit checks.')

MODULES = ['RotationStarBypass', 'FanSevenExteriorConnected',
           'FanSevenGeometricRepair', 'FanSevenGeometricConsumers', 'FanSevenGeometricAudit']


def star_arcs(source, j):
    stars = family(source, 'nativeStars', j)
    paths = []
    for hat, blocked in ((3, {9}), (5, {10, 11}), (7, {12})):
        ns = stars[hat]
        assert set(ns) & CLUSTER == blocked
        starts = [i for i, v in enumerate(ns) if v not in CLUSTER and ns[i-1] in CLUSTER]
        assert len(starts) == 1
        path = [ns[(starts[0]+k) % len(ns)] for k in range(len(ns)-len(blocked))]
        assert set(path) == set(ns) - CLUSTER
        assert all(v not in CLUSTER for v in path)
        assert all(v in stars[u] for u, v in zip(path, path[1:]))
        paths.append(dict(hat=hat, removed_neighbours=sorted(blocked),
                          surviving_neighbour_path=path))
    assert {2, 4} <= set(paths[0]['surviving_neighbour_path'])
    assert {4, 6} <= set(paths[1]['surviving_neighbour_path'])
    assert {6, 0} <= set(paths[2]['surviving_neighbour_path'])
    ns = stars[5]
    assert ns[(ns.index(10)+1) % len(ns)] == 11 or ns[(ns.index(11)+1) % len(ns)] == 10
    return paths


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--kernel-report', type=Path)
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    repo = Path(__file__).resolve().parents[3]
    directory = repo / 'lean/fourcolor-classical/MettapediaFourColor'
    mixed = (directory/'FanMixedPairNative.lean').read_text()
    controls = [dict(**control(mixed, j), exposed_star_arcs=star_arcs(mixed, j)) for j in range(3)]
    result = dict(status='GEOMETRY_SUPPLIES_FAN_COMPLEMENT_AND_REFERENCE_DESCENT',
        source_sha256={m: sha256((directory/(m+'.lean')).read_bytes()).hexdigest() for m in MODULES},
        native_input_sha256=sha256(mixed.encode()).hexdigest(),
        theorem_scope='Finite paired-fan exteriors with injective ports, independent '
                      'selected hats, boundary-cycle edges, the actual middle facial '
                      'triangle and a connected spherical triangular rotation. The '
                      'exposed star arcs supply the entire connected complement. '
                      'Ordered hub turns then give physical shared-witness reconstruction '
                      'from every proper smaller-carrier colouring, with strict actual '
                      'dart descent. A reference dart-minimal counterexample is excluded '
                      'once this exact graph and rotation model is supplied.',
        fixed_controls=controls, new_original_certificate_removals=0,
        new_colouring_tables=False, auxiliary_cone_read=False,
        precomputed_exterior_tours_read=False,
        complete_assembly=dict(coverage_entries=633, original_certificates=533, rules=32),
        remaining='Supply the exact graph and ordered-rotation model from every '
                  'admitted native fan occurrence, then integrate and audit the oracle. '
                  'Higher hubs and one-six variants are separate obligations.')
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
