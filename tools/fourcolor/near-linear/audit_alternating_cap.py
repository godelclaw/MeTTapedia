#!/usr/bin/env python3
"""Independently replay the alternating-cap entry and its two continuations.

Selectors retain partners from one noncrossing exterior matching. This
program enumerates those matchings as an independent check, while Lean
uses partner constraints and an interval recurrence. No strategy table,
matching table or source-colouring table is emitted.
"""
import argparse
from collections import Counter
from functools import lru_cache
from hashlib import sha256
from itertools import combinations
import json
from pathlib import Path
import time

from audit_adaptive_chords import flip, interval_possible
from audit_diamond_sources import require
from audit_five_triangle_collapse import graph, trace
from audit_independent_repair import complete_patch
from audit_strip_contraction_supply import palette_class
from audit_two_port_core import eliminate
from generate_exceptional_repair import boundary, pairings


def verify(here):
    start = time.monotonic()
    source = (here / 'D0099.conf').read_bytes()
    require(sha256(source).hexdigest() ==
            '932265e50ca2493734dc03f20b4259d6506e968b6cbd8bc16b48f9f53083ae82',
            'D0099 source pin differs')
    ring, adj = graph(source)
    require((ring, len(adj)) == (11, 19), 'Source carrier differs')
    symbolic = {palette_class(tuple(map(int, s))) for s in (
        '11121232111', '11123331111', '11121232221', '11123331221',
        '11121131111', '11121131221', '11121231121')}
    gates = [(0, 1, 0, 1, 3, 2, 3, 2, 3, 2, 3),
             (0, 1, 0, 1, 3, 0, 2, 3, 1, 0, 1)]
    gate_words = {palette_class(trace(b, ring)) for b in gates}
    direct_checks = Counter()

    @lru_cache(None)
    def direct(w):
        b = boundary(w)
        proper = all(b[u] != b[v] for u in range(ring) for v in adj[u] if v < ring)
        if not proper:
            return False
        assignment, _ = eliminate(adj, ring, b)
        dfs = complete_patch(adj, b)
        require((assignment is None) == (dfs is None),
                'Symbolic elimination and independent colouring search disagree')
        direct_checks['checked'] += 1
        if assignment is None:
            return False
        colours = b + [assignment[i] for i in range(ring, len(adj))]
        require(all(colours[u] != colours[v] for u in range(len(adj)) for v in adj[u]),
                'Reconstructed source colouring is improper')
        require(trace(colours, ring) == w, 'Source reconstruction changed its trace')
        direct_checks['extended'] += 1
        return True

    def ready(w):
        return direct(w) or palette_class(w) in symbolic | gate_words

    def selector(b, anchors, target):
        w = trace(b, ring)
        fixed = 3
        active = tuple(i for i, c in enumerate(w) if c != fixed)
        require(all(a in active for a in anchors), 'Inactive retained anchor')
        layouts = [[(active[a], active[b]) for a, b in p] for p in pairings(len(active))]
        bad = {(a, b) for a in active for b in active if a != b
               and not target(flip(w, fixed, [(a, b)]))}
        require(interval_possible(active, bad) ==
                any(all(ch in bad for ch in m) for m in layouts),
                'Interval recurrence and independent matching enumeration differ')
        single_failures, partner_tuples, continuations = 0, set(), Counter()
        for matching in layouts:
            mate = {a: b for a, b in matching} | {b: a for a, b in matching}
            partners = tuple(mate[a] for a in anchors)
            partner_tuples.add(partners)
            singles = [flip(w, fixed, [ch]) for ch in matching
                       if target(flip(w, fixed, [ch]))]
            if singles:
                answers = singles
            else:
                single_failures += 1
                pool = tuple(dict.fromkeys(anchors))
                answers = [flip(w, fixed, [(a, mate[a]), (b, mate[b])])
                           for a, b in combinations(pool, 2)
                           if target(flip(w, fixed, [(a, mate[a]), (b, mate[b])]))]
                require(answers, 'A matching defeats the retained-anchor selector')
            for t in answers:
                kind = 'direct' if direct(t) else (
                    'symbolic' if palette_class(t) in symbolic else 'alternating_gate')
                continuations[kind] += 1
        require(not direct(w), 'A displayed input already extends without repair')
        return {'boundary': list(b), 'word': list(w), 'fixed_colour': fixed,
                'anchors': list(anchors), 'matching_layouts_checked': len(layouts),
                'distinct_retained_partner_tuples': len(partner_tuples),
                'matchings_requiring_two_components': single_failures,
                'successful_continuations': dict(continuations)}

    gate_rows = [selector(b, a, direct) for b, a in zip(gates, [(0, 4, 6), (0, 2, 7)])]
    entries = [(0, 1, 0, 1, 2, *left, 1, 3, 1)
               for left in [(3, 2, 3), (0, 3, 2), (0, 2, 3)]]
    entry_rows = [selector(b, a, ready) for b, a in zip(
        entries, [(0, 2, 7, 9), (0, 2, 0, 2), (0, 2, 6, 7)])]
    require([r['matchings_requiring_two_components'] for r in gate_rows] == [8, 7],
            'Gate selection counts differ')
    require([r['matchings_requiring_two_components'] for r in entry_rows] == [10, 1, 5],
            'Entry selection counts differ')
    lean = here.parents[2] / 'lean/fourcolor-classical/MettapediaFourColor'
    return {'classification': 'INDEPENDENT_PROGRAM_REPLAY',
            'source_sha256': sha256(source).hexdigest(),
            'verifier_sha256': sha256(Path(__file__).read_bytes()).hexdigest(),
            'proof_source_sha256': {name: sha256((lean / (name + '.lean')).read_bytes()).hexdigest()
                                    for name in ('StripSourceDecision',
                                                 'StripAlternatingGate', 'StripAlternatingEntry',
                                                 'StripAlternatingReconstruction')},
            'gate_selectors': gate_rows, 'entry_selectors': entry_rows,
            'source_relation_cross_checks': dict(direct_checks),
            'new_original_input_forms': 3,
            'new_matching_or_colouring_table_bytes': 0,
            'wall_seconds': time.monotonic() - start,
            'limits': [
                'Matching enumeration here is an independent check, not a Lean proof.',
                'Later stages may read a fresh matching in the same exterior.',
                'The three R3 inputs remain outside this entry law.',
                'Automatic input supply by a smaller replacement remains unproved.',
                'No independent occurrence supply or catalogue reduction is established.']}


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    payload = json.dumps(verify(Path(__file__).resolve().parent), indent=2) + '\n'
    if args.output:
        args.output.write_text(payload)
    print(payload, end='')
