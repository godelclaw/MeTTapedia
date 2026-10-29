#!/usr/bin/env python3
"""Replay the terminal fan cap factorization without storing colouring tables.

The original RSST software must be supplied separately. Its D-closure
routines remain unchanged. The independent six-ring chromogram calculation
checks the small core; the higher-ring identities are finite program evidence,
not a uniform fan-repair theorem.
"""
from argparse import ArgumentParser
from hashlib import sha256
from itertools import product
from functools import reduce
from operator import xor
from pathlib import Path
import json
import re
import subprocess
import time

import numpy as np

from audit_capped_triangle_strip import from_faces, verify_rotations
from audit_strip_round_observers import decode, encode
from bounded_fan_geometry import geometry, colour_boundary, extend
from measure_strip_fan_leverage import serialize
from probe_diamond_kempe import PERMS, apply_perm, grammar, matches, closure
from replay_capped_strip_dreducibility import SOURCE_HASH, prepare_checker

if not __debug__:
    raise SystemExit('Run without optimization: assertions check the replay.')


def triangle():
    faces = [[6,7,8],[6,8,0],[6,0,1],[6,1,2],[6,2,7],
        [7,2,3],[7,3,4],[7,4,8],[8,4,5],[8,5,0],[5,4,3,2,1,0]]
    graph = from_faces(faces, list(range(6)))
    graph['core'] = [6,7,8]
    verify_rotations(graph)
    assert [len(graph['adjacency'][v]) for v in graph['core']] == [5,5,5]
    return graph


def instrument(source):
    prepared = prepare_checker(source)
    expected = prepared.split('\nvoid\ntestmatch(', 1)[1]
    start = '      nlive = findlive(live, ncodes, angle, power, graph[0][2]);'
    final = '      (void) printf("FINAL_NLIVE %ld\\n", nlive);'
    assert prepared.count(start) == prepared.count(final) == 1
    prepared = prepared.replace(start, start +
        '\n      (void) printf("\\n");'
        '\n      for(i=0;i<ncodes;i++) if(live[i]) printf("START %ld\\n",i);')
    prepared = prepared.replace(final, final +
        '\n      for(i=0;i<ncodes;i++) if(live[i]) printf("LIVE %ld\\n",i);')
    assert prepared.split('\nvoid\ntestmatch(', 1)[1] == expected
    return prepared


def run(checker, directory, label, graph):
    path = directory/(label+'.conf')
    path.write_text(serialize(label, graph)+'\n\n')
    p = subprocess.run([str(checker), str(path)], cwd=directory,
        capture_output=True, text=True, check=True, timeout=60)
    initial = {int(x) for x in re.findall(r'^START (\d+)$', p.stdout, re.M)}
    terminal = {int(x) for x in re.findall(r'^LIVE (\d+)$', p.stdout, re.M)}
    assert len(terminal) == int(re.search(r'FINAL_NLIVE (\d+)', p.stdout)[1])
    extent = int(re.search(r'There are (\d+) colourings that extend', p.stdout)[1])
    return initial, terminal, extent


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--source', type=Path, required=True)
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    source = args.source.read_bytes()
    assert sha256(source).hexdigest() == SOURCE_HASH
    out = args.output.resolve()
    out.mkdir(parents=True, exist_ok=True)
    code = instrument(source.decode())
    (out/'reduce-terminal.c').write_text(code)
    subprocess.run(['gcc','-O2','-std=gnu89','-w','reduce-terminal.c',
        '-o','reduce-terminal'], cwd=out, check=True, capture_output=True, text=True)
    checker = out/'reduce-terminal'
    started = time.monotonic()
    base = triangle()
    base_initial, base_terminal, base_extent = run(checker, out, 'triangle555', base)
    codes, _, forward = decode(6)
    extending = [tuple(map(int, w)) for w in forward
        if extend(base, colour_boundary(base['ring'], tuple(map(int, w)))) is not None]
    assert len(extending) == base_extent == 14
    assert set(map(int, codes)) - set(map(int, encode(np.roll(
        np.array(extending, np.int8), 1, axis=1)))) == set(codes) & base_initial
    universe = frozenset(w for w in product((1,2,3), repeat=6)
        if reduce(xor, w, 0) == 0)
    good = {apply_perm(w, p) for w in extending for p in PERMS}
    grams = [(g, matches(g)) for g in grammar(6)]
    bad, levels, _ = closure(universe, grams, good)
    python_terminal = set(map(int, encode(np.roll(np.array(sorted(bad), np.int8),
        1, axis=1))))
    assert python_terminal == base_terminal and len(base_terminal) == 14

    results = []
    expected = [81,284,810,2471,7371]
    for d in range(7,12):
        graph = geometry(d, 1)
        verify_rotations(graph)
        initial, terminal, extent = run(checker, out, 'fan'+str(d), graph)
        codes, _, forward = decode(d+2)
        python_good = np.array([extend(graph, colour_boundary(graph['ring'],
            tuple(map(int, word)))) is not None for word in forward], dtype=bool)
        assert np.array_equal(python_good, ~np.isin(codes, list(initial)))
        assert int(python_good.sum()) == extent
        cap = np.concatenate([forward[:,:2], forward[:,-4:]], axis=1)
        zero = np.bitwise_xor.reduce(cap, axis=1) == 0
        cap_codes = encode(np.roll(cap, 1, axis=1))
        predicted = zero & np.isin(cap_codes, list(base_terminal))
        actual = np.isin(codes, list(terminal))
        assert np.array_equal(predicted, actual)
        assert int(actual.sum()) == expected[d-7]

        # Hold every cap colour fixed while testing a smaller middle game.
        # Cap and middle possibilities are never multiplied as marginals.
        m = d-4
        middle = frozenset(w for w in product((1,2,3), repeat=m)
            if reduce(xor, w, 0) == 0)
        middle_grams = [(g, matches(g)) for g in grammar(m)]
        max_rounds = 0
        for cap_word in extending:
            words = np.array([cap_word[:2]+w+cap_word[2:] for w in middle], np.int8)
            full_codes = encode(np.roll(words, 1, axis=1))
            good_middle = {w for w,c in zip(middle, full_codes) if int(c) not in initial}
            residual, sizes, _ = closure(middle, middle_grams, good_middle)
            assert not residual
            max_rounds = max(max_rounds, len(sizes)-1)
        row = dict(hub=d, ring=d+2, direct_extending_orbits=extent,
            terminal_bad_orbits=int(actual.sum()), factorization_mismatches=0,
            independent_initial_graph_support=True,
            middle_ring=m, middle_words=len(middle), supplied_cap_profiles=14,
            all_middle_games_clear=True, maximum_middle_rounds=max_rounds)
        results.append(row)
        print(json.dumps(row), flush=True)

    result = dict(status='PROGRAM_TERMINAL_CAP_FACTORIZATION_ONLY',
        source_sha256=SOURCE_HASH, script_sha256=sha256(Path(__file__).read_bytes()).hexdigest(),
        checker_changes='Initial/final live-code print statements; closure routines unchanged. '
            'Extent-claim exit and unrelated final contract check omitted.',
        core=dict(vertices=9, ring=6, interior_degrees=[5,5,5],
            direct_extending_orbits=base_extent, terminal_bad_orbits=len(base_terminal),
            independent_python_grammars=len(grams), python_round_sizes=levels),
        factorization='The terminal fan bad set equals: zero sum on the middle block, '
            'and first two plus last four edge colours in the triangle555 terminal bad set.',
        configurations=results, no_colouring_tables_saved=True,
        new_oracles=0, additional_original_certificates_removed=0,
        proof_scope='Finite program identities at hub degrees7 through11. The Lean cap '
            'projection and conserved-block laws are separate structural results. '
            'Uniform terminal-kernel containment and universal fan finishing are unproved.',
        seconds=round(time.monotonic()-started,3))
    (out/'results.json').write_text(json.dumps(result, indent=2)+'\n')


if __name__ == '__main__':
    main()
