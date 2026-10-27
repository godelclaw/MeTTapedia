#!/usr/bin/env python3
"""Test a joint, costed strip observation against D-closure.

The complete twelve-by-twelve middle response and both cap lists use one
shared palette. Costs are truncated, rather than replaced by independent
endpoint possibilities. Widening after each D-round is a sound program
overapproximation. Surviving abstract states are not physical trapped
exteriors; finite successes do not prove the uniform strip conjecture.

The chromogram mirror follows Gonthier/Werner and Emery, and the original
reducibility mathematics is due to Robertson, Sanders, Seymour and Thomas.
No original configuration certificate is used.
"""

import argparse
from collections import defaultdict
from functools import lru_cache, reduce
from itertools import permutations, product
import json
from operator import xor
from pathlib import Path
import time

from audit_capped_triangle_strip import geometry
from bounded_fan_geometry import colour_boundary, extend
from probe_diamond_kempe import PERMS, apply_perm, grammar, matches

PAIRS = tuple((a, b) for a in range(4) for b in range(4) if a != b)
PAIR_INDEX = {pair: i for i, pair in enumerate(PAIRS)}
PALETTES = tuple(permutations(range(4)))
PAIR_PALETTES = tuple(tuple(PAIR_INDEX[p[a], p[b]] for a, b in PAIRS)
                      for p in PALETTES)


def canonical(word):
    names = {}
    return tuple(names.setdefault(c, len(names) + 1) for c in word)


@lru_cache(None)
def signature(turns, lists, cap):
    """Min-plus composition on actual ordered frontier colour pairs."""
    matrix = [[cap] * 12 for _ in range(12)]
    for row, (a, b) in enumerate(PAIRS):
        response = {(a, b): min(cap, int(not (lists[1] >> a) & 1) +
                               int(not (lists[2] >> b) & 1))}
        for k, vertex in enumerate(range(3, len(lists) - 1)):
            next_response = {}
            for (x, y), cost in response.items():
                for fresh in range(4):
                    if fresh == x or fresh == y:
                        continue
                    pair = (x, fresh) if turns[k] == "L" else (fresh, y)
                    value = min(cap, cost + int(not (lists[vertex] >> fresh) & 1))
                    next_response[pair] = min(value, next_response.get(pair, cap))
            response = next_response
        for pair, cost in response.items():
            matrix[row][PAIR_INDEX[pair]] = cost
    powers = [(cap + 1) ** i for i in range(144)]
    answers = []
    for palette, index in zip(PALETTES, PAIR_PALETTES):
        first = sum(1 << palette[c] for c in range(4) if (lists[0] >> c) & 1)
        last = sum(1 << palette[c] for c in range(4) if (lists[-1] >> c) & 1)
        code = sum(matrix[a][b] * powers[12 * index[a] + index[b]]
                   for a in range(12) for b in range(12))
        answers.append((first, last, code))
    return min(answers)


def matrix_good(observation, cap):
    first, last, code = observation
    for a, (x, y) in enumerate(PAIRS):
        if not first & ~(1 << x | 1 << y):
            continue
        for b, (u, v) in enumerate(PAIRS):
            value = code // (cap + 1) ** (12 * a + b) % (cap + 1)
            if value == 0 and last & ~(1 << u | 1 << v):
                return True
    return False


def probe(turns, cap):
    start = time.monotonic()
    graph = geometry(turns)
    ring = len(graph["ring"])
    universe = {w for w in product((1, 2, 3), repeat=ring) if reduce(xor, w, 0) == 0}
    chromograms = [matches(g) for g in grammar(ring)]
    good, groups = set(), defaultdict(set)
    for word in {canonical(w) for w in universe}:
        boundary = colour_boundary(graph["ring"], word)
        lists = tuple(sum(1 << c for c in set(range(4)) -
                          {boundary[x] for x in graph["adjacency"][v] if x < ring})
                      for v in graph["core"])
        observation = signature(turns, lists, cap)
        extends = extend(graph, boundary) is not None
        assert matrix_good(observation, cap) == extends
        groups[observation].add(word)
        if extends:
            good.update(apply_perm(word, p) for p in PERMS)
    group_of = {word: group for group in groups.values() for word in group}
    bad = universe - good
    levels = [len({canonical(w) for w in bad})]
    while bad:
        retained = set()
        for orbit in chromograms:
            if orbit <= bad:
                retained.update(orbit)
        next_bad = {w for w in retained if all(apply_perm(w, p) in retained for p in PERMS)}
        representatives = {canonical(w) for w in next_bad}
        widened = set().union(*(group_of[w] for w in representatives)) if representatives else set()
        full = {apply_perm(w, p) for w in widened for p in PERMS}
        assert full <= bad
        levels.append(len(widened))
        if full == bad:
            break
        bad = full
    survivors = {canonical(w) for w in bad}
    return dict(status="PROGRAM_INVARIANT_PROBE_ONLY", turns=turns,
                triangles=len(turns) + 2, ring=ring, cost_cap=cap,
                proper_boundary_orbits=sum(map(len, groups.values())),
                transfer_classes=len(groups), proper_bad_levels=levels,
                abstract_survivors=len(survivors), first=sorted(survivors)[:3],
                direct_semantics_crosscheck="All zero entries agree with independent graph-colouring search.",
                new_oracles=0, independent_certificates_removed=0,
                seconds=round(time.monotonic() - start, 3))


@lru_cache(None)
def ring_system(ring):
    universe = {w for w in product((1, 2, 3), repeat=ring) if reduce(xor, w, 0) == 0}
    palettes = {w: frozenset(apply_perm(w, p) for p in PERMS)
                for w in {canonical(w) for w in universe}}
    return palettes, [matches(g) for g in grammar(ring)]


def probe_family(turn_words, cap):
    """Widen identical observations across different lengths and turns too."""
    start = time.monotonic()
    cases, initial, occurrences = [], set(), defaultdict(set)
    for turns in turn_words:
        graph = geometry(turns)
        ring = len(graph["ring"])
        palettes, _ = ring_system(ring)
        observation_of = {}
        for word in palettes:
            boundary = colour_boundary(graph["ring"], word)
            lists = tuple(sum(1 << c for c in set(range(4)) -
                              {boundary[x] for x in graph["adjacency"][v] if x < ring})
                          for v in graph["core"])
            observation = signature(turns, lists, cap)
            assert matrix_good(observation, cap) == (extend(graph, boundary) is not None)
            observation_of[word] = observation
            if not matrix_good(observation, cap):
                initial.add(observation)
                occurrences[observation].add(turns)
        cases.append((turns, ring, observation_of))
    current, levels = initial, []
    while True:
        next_observations, counts = set(), {}
        for turns, ring, observation_of in cases:
            palettes, chromograms = ring_system(ring)
            representatives = {w for w, o in observation_of.items() if o in current}
            counts[turns] = len(representatives)
            bad = set().union(*(palettes[w] for w in representatives)) if representatives else set()
            retained = set()
            for orbit in chromograms:
                if orbit <= bad:
                    retained.update(orbit)
            survivors = {w for w in representatives if palettes[w] <= retained}
            next_observations.update(observation_of[w] for w in survivors)
        levels.append(dict(classes=len(current), proper_bad_by_family=counts))
        assert next_observations <= current
        if not current or next_observations == current:
            break
        current = next_observations
    return dict(status="PROGRAM_SHARED_INVARIANT_PROBE_ONLY", turns=turn_words,
                cost_cap=cap, initial_bad_classes=len(initial),
                classes_seen_in_multiple_geometries=sum(len(v) > 1 for v in occurrences.values()),
                levels=levels, closed_observation_classes=len(current),
                scope="Finite shared observer, not an unbounded theorem or a physical trapped class.",
                new_oracles=0, independent_certificates_removed=0,
                seconds=round(time.monotonic() - start, 3))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--turns", default="L")
    group.add_argument("--family", nargs="+", help="Share the observer across these geometries")
    parser.add_argument("--cost-cap", type=int, choices=(1, 2), default=2)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    turn_words = args.family if args.family is not None else [args.turns]
    if any(any(c not in "LR" for c in w) or "LLL" in w or "RRR" in w for w in turn_words):
        parser.error("expected admissible L/R turn words, without LLL or RRR")
    report = (probe_family(turn_words, args.cost_cap) if args.family is not None
              else probe(args.turns, args.cost_cap))
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
