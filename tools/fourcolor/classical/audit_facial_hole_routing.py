#!/usr/bin/env python3
"""Independently reconstruct both physical facial-peeling consumers.

The complete spheres are rebuilt from triangle-strip geometry. Each
peeling step checks a fresh core vertex, its complete cyclic star and its
earlier parent or adjacent parent pair. No colouring answers are stored.
"""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import re

from audit_facial_hole_mobility import sphere

if not __debug__:
    raise SystemExit('Run without Python optimization: assertions are audit checks.')


def port(source, name):
    match = re.search(r'def ' + name + r'Port\b.*?v ≠ (\d+).*?\(!\[([^]]+)\]',
                      source, re.S)
    assert match is not None, name
    return int(match[1]), [int(v) for v in match[2].split(',')]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    root = Path(__file__).resolve().parents[3]
    directory = root / 'lean/fourcolor-classical/MettapediaFourColor'
    modules = ['FacialHoleRouting', 'FacialHoleRoutingExamples', 'FacialHoleRoutingAudit']
    source = (directory / 'FacialHoleExamples.lean').read_text() + '\n' + (
        directory / 'FacialHoleRoutingExamples.lean').read_text()
    cases = [
        ('straight', 'L', [12, 13], ['straight6', 'straight11', 'straight5']),
        ('bent', 'LL', [14, 15], ['bent6', 'bent13', 'bent12', 'bent5']),
    ]
    consumers = []
    for name, turns, target, order in cases:
        rows, core, darts = sphere(turns)
        assert target[1] in rows[target[0]]
        seen, steps = set(target), []
        for star in order:
            centre, ports = port(source, star)
            assert centre in core and centre not in seen
            assert len(ports) == len(rows[centre]) and set(ports) == set(rows[centre])
            offset = rows[centre].index(ports[0])
            assert ports == rows[centre][offset:] + rows[centre][:offset]
            assert len(ports) in (5, 6)
            parents = ports[:len(ports) - 4]
            assert set(parents) <= seen
            if len(parents) == 2:
                assert parents[1] in rows[parents[0]]
            steps.append(dict(centre=centre, degree=len(ports), parents=parents,
                              complete_ordered_star=ports))
            seen.add(centre)
        assert seen == set(core)
        assert len(core) == len(target) + len(steps)
        consumers.append(dict(consumer=name, vertices=len(rows), darts=darts,
                              core=core, terminal_edge=target, peeling=steps,
                              maximum_exchanges=len(steps),
                              maximum_component_switches=len(steps) + 1))
    result = dict(status='EXACT_EMBEDDED_FACIAL_PEELING_REPLAY', consumers=consumers,
                  source_sha256={name: sha256((directory / (name + '.lean')).read_bytes()).hexdigest()
                                 for name in modules},
                  original_certificates_removed=0,
                  uniform_finishing_at_terminal_edge_claimed=False,
                  scope='One arbitrary-length routing induction with two independently supplied native peelings. The core remains intact; this is hole-index descent, not actual dart descent.')
    text = json.dumps(result, indent=2) + '\n'
    if args.output:
        args.output.write_text(text)
    print(text, end='')


if __name__ == '__main__':
    main()
