#!/usr/bin/env python3
"""Check final-triangle obstructions by independent source colouring search."""

from collections import Counter
from hashlib import sha256
from itertools import product
import json
from pathlib import Path

from audit_five_triangle_collapse import graph
from audit_independent_repair import complete_patch


SOURCE_SHA = '932265e50ca2493734dc03f20b4259d6506e968b6cbd8bc16b48f9f53083ae82'


def words(source, ring):
    """One proper boundary word per global palette permutation."""
    def visit(word):
        i = len(word)
        if i == ring:
            yield tuple(word)
            return
        for colour in range(min(3, max(word, default=-1) + 1) + 1):
            if any(word[j] == colour for j in source[i] if j < i):
                continue
            yield from visit(word + [colour])
    yield from visit([])


def audit():
    raw = Path(__file__).with_name('D0099.conf').read_bytes()
    if sha256(raw).hexdigest() != SOURCE_SHA:
        raise ValueError('Changed source pin')
    ring, source = graph(raw)
    if (ring, len(source)) != (11, 19):
        raise ValueError('Wrong source dimensions')
    # Put the retained core edge first so its two colours can be fixed.
    order = [*range(ring), 16, 17, *range(11, 16)]
    positions = {v: i for i, v in enumerate(order)}
    prior = tuple(frozenset(positions[w] for w in source[v] if w in positions)
                  for v in order)
    counts = Counter()
    examples = {}
    for boundary in words(source, ring):
        pairs = set()
        for a, b in product(range(4), repeat=2):
            fixed = (*boundary, a, b)
            if any(fixed[u] == fixed[v] for u in range(len(fixed))
                   for v in prior[u] if v < len(fixed)):
                continue
            if complete_patch(prior, fixed) is not None:
                pairs.add((a, b))
        available = set(range(4)) - {boundary[i] for i in source[18] if i < ring}
        closes = any(c not in pair for pair in pairs for c in available)
        full = complete_patch(source, boundary) is not None
        if closes != full:
            raise ValueError('Joint closing disagrees with whole source search')
        if full:
            counts['extends'] += 1
        elif not pairs:
            counts['empty_retained_relation'] += 1
        else:
            blockers = {c for c in range(4) if all(c in pair for pair in pairs)}
            if not available or not available <= blockers:
                raise ValueError('Missing common blocker')
            if len(available) == 1:
                kind = 'common_colour'
            elif len(available) == 2:
                u, v = sorted(available)
                if not pairs <= {(u, v), (v, u)}:
                    raise ValueError('Two blockers do not force a rigid pair')
                kind = 'rigid_pair'
            else:
                raise ValueError('Three available colours failed to close')
            counts[kind] += 1
            examples.setdefault(kind, {'boundary': list(boundary),
                                      'retained_pairs': sorted(pairs),
                                      'available': sorted(available)})
    return {'classification': 'INDEPENDENT_PROGRAM_CHECK',
            'source_sha256': SOURCE_SHA,
            'normalized_proper_boundaries': sum(counts.values()),
            'counts': dict(counts), 'examples': examples,
            'scope': 'Source boundary census only; no exterior repair policy or geometric supply.'}


if __name__ == '__main__':
    print(json.dumps(audit(), indent=2))
