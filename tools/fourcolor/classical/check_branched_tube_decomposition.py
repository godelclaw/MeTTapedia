#!/usr/bin/env python3
"""Replay varying branched controls through tubes, diamonds and facial reductions.

One selected B(k-2,k-2) insertion on each Goldberg GP(k,0), k=2..6, is
replayed. Every complete intermediate rotation is checked. The stricter
policy protecting all inserted vertices is tested before ordinary tube
shortening is permitted. A changed policy is recorded explicitly.

This is finite geometry evidence. No colouring history, Lean occurrence
bridge, unbounded supply or general normalization theorem is established.
"""
from collections import Counter
import argparse
import hashlib
import json
import re
from pathlib import Path

import networkx as nx

from alternating_cycle_probe import alternating_orbits, oriented_row, grow
from check_branched_constructor_repair import class_check, occurrences, insert, edge, rotation_hash
from check_branched_corner_supply import template, identify, SOURCE
from check_branched_square_continuation import normalize
from check_branched_internal_variation import terminal_kind
from diamond_supply_probe import control

HERE = Path(__file__).resolve().parent
RECEIPT = HERE / 'branched-tube-decomposition-replay.json'
PIECE = template('JointDiamondTangle', 34, 8)

if not __debug__:
    raise SystemExit('Run without Python optimization: assertions are audit checks.')


def exterior_guards(rot, inside, ports):
    outside = set(rot) - inside
    graph = nx.Graph()
    graph.add_nodes_from(outside)
    graph.add_edges_from((v,w) for v in outside for w in rot[v] if w in outside)
    rho = lambda d: (d[0], rot[d[0]][(rot[d[0]].index(d[1])+1) % 3])
    darts = {(v,w) for v in outside for w in rot[v]}
    phi = {d: rho(d) if d[1] in inside else rho(d[::-1]) for d in darts}
    boundary = [tuple(p)[::-1] for p in ports]
    indices = {d:i for i,d in enumerate(boundary)}
    returns = []
    for p in boundary:
        cursor = phi[p]
        for _ in range(len(phi)):
            if cursor in indices:
                returns.append(indices[cursor]); break
            cursor = phi[cursor]
        else:
            raise AssertionError('Missing exterior first return')
    return dict(connected=nx.is_connected(graph), bridges=len(list(nx.bridges(graph))),
                return_code=returns, opposite_return=returns==[(i-1)%len(ports) for i in range(len(ports))])


def tube_candidates(rot, protected):
    graph, faces, labels = class_check(rot)
    alpha = {d: d[::-1] for d in labels}
    rho = {d: (d[0], rot[d[0]][(rot[d[0]].index(d[1])+1) % 3]) for d in labels}
    face_of = {d: faces[f] for d, f in labels.items()}
    seen, result = set(), []
    for orbit in alternating_orbits(alpha, rho):
        row = oriented_row(graph, rho, orbit)
        if row is None:
            continue
        history = grow(graph, alpha, rho, face_of, row)
        if history['successful_extensions'] < 1:
            continue
        a, b = history['rows'][:2]
        cut = set(a) | set(b)
        k = len(a)//2
        if cut & protected:
            continue
        third = lambda v, r: next(w for w in rot[v] if w not in r)
        left = [third(a[2*i], a) for i in range(k)]
        right = [third(b[2*i+1], b) for i in range(k)]
        redirects = {}
        for i in range(k):
            j = (i+1) % k
            redirects[left[j], a[2*j]] = right[i]
            redirects[right[i], b[2*i+1]] = left[j]
        target = {v: [redirects.get((v,w), w) for w in ns]
                  for v, ns in rot.items() if v not in cut}
        try:
            _, target_faces, _ = class_check(target)
        except AssertionError:
            continue
        if not set(map(len, target_faces)) <= {5,6}:
            continue
        digest = rotation_hash(target)
        if digest in seen:
            continue
        seen.add(digest)
        result.append((target, dict(width=k, rows=[a,b], source_vertices=len(rot),
                                    target_vertices=len(target),
                                    unchanged_branch_stars=sum(rot[v]==target[v] for v in protected))))
    return result


def joint_occurrences(rot):
    _, faces, labels = class_check(rot)
    rho = lambda d: (d[0],rot[d[0]][(rot[d[0]].index(d[1])+1) % 3])
    length = lambda d: len(faces[labels[d]])
    roots = [d for d in labels if length(d)==length(d[::-1])==6
             and length(rho(rho(d)))==length(rho(rho(d[::-1])))==5]
    result, seen = [], set()
    for d in roots:
        selected = {labels[x] for x in (d,d[::-1],rho(rho(d)),rho(rho(d[::-1])))}
        inside = {v for f in selected for v,w in faces[f]}
        if frozenset(inside) in seen:
            continue
        seen.add(frozenset(inside))
        reading = identify(rot,inside,PIECE)
        if reading is None:
            result.append(dict(root=d, status='face mask without exact template'))
            continue
        ports = [tuple(p) for p in reading['ordered_ports']]
        outside = set(rot)-inside
        darts = {(v,w) for v in outside for w in rot[v]}
        boundary = [p[::-1] for p in ports]
        bindex = {d:i for i,d in enumerate(boundary)}
        phi = {d:rho(d) if d[1] in inside else rho(d[::-1]) for d in darts}
        returns = []
        for p in boundary:
            cursor = phi[p]
            for _ in range(len(phi)):
                if cursor in bindex:
                    returns.append(bindex[cursor]); break
                cursor = phi[cursor]
            else:
                raise AssertionError('Missing first return')
        x,y = max(rot)+1,max(rot)+2
        outer = [w for v,w in ports]
        target = {v:list(ns) for v,ns in rot.items() if v in outside}
        try:
            for i,j in [(0,1),(4,5)]:
                v,w = ports[i]; a,b = ports[j]
                target[w][target[w].index(v)] = b
                target[b][target[b].index(a)] = w
            for i,new in [(2,x),(3,x),(6,y),(7,y)]:
                v,w = ports[i]
                target[w][target[w].index(v)] = new
            target[x] = [outer[2],outer[3],y]
            target[y] = [outer[6],outer[7],x]
            class_check(target)
            terminal,steps = normalize(target)
        except (AssertionError, ValueError, KeyError) as error:
            result.append(dict(root=d,status='wiring geometry failed',error=type(error).__name__,
                               exact_template=True,return_code=returns))
            continue
        result.append(dict(root=d,status='complete reduction geometry',exact_template=True,
                           return_code=returns,opposite_return=returns==[(i-1)%8 for i in range(8)],
                           exterior_connected=exterior_guards(rot, inside, ports)['connected'],
                           exterior_bridges=exterior_guards(rot, inside, ports)['bridges'],
                           complete_reading=reading,
                           core_vertices=len(inside),ordered_ports=ports,
                           target_vertices=len(target),normalized_vertices=len(terminal),
                           normalized_face_counts=dict(Counter(map(len,class_check(terminal)[1]))),
                           normalization_steps=steps,terminal_rotation=terminal))
    return result


def tree_replace(rot, inside, reading):
    source = (SOURCE / 'PentagonalLobeTreeGeometry.lean').read_text()
    def decode(pattern):
        match = re.search(pattern, source, re.S)
        assert match
        return [ord(c)-65 for c in json.loads(match.group(1))]
    quoted = r'("(?:[^"\\]|\\.)*")'
    owners = decode(r'def vertex .*?lookup ' + quoted)
    rho = decode(r'def rho .*?toFun := rotate ' + quoted)
    alpha = decode(r'def alpha .*?toFun := lookup ' + quoted)
    assert len(owners) == len(rho) == 12 and len(alpha) == 6
    nodes = list(range(max(rot)+1, max(rot)+5))
    ports = reading['ordered_ports']
    outer = [w for v,w in ports]
    target = {v:list(ns) for v,ns in rot.items() if v not in inside}
    for p,(v,w) in enumerate(ports):
        target[w][target[w].index(v)] = nodes[owners[6+p]]
    for v,node in enumerate(nodes):
        start = owners.index(v)
        cycle = [start]
        while rho[cycle[-1]] != start:
            cycle.append(rho[cycle[-1]])
            assert len(cycle) <= 3
        assert len(cycle) == 3 and all(owners[d] == v for d in cycle)
        target[node] = [nodes[owners[alpha[d]]] if d < 6 else outer[d-6] for d in cycle]
    return target


def six_port_occurrences(rot):
    piece = template('PentagonalDiamondTangle', 30, 6)
    _, faces, labels = class_check(rot)
    result, seen = [], set()
    for face in faces:
        if len(face) != 5:
            continue
        for offset in range(5):
            neighbours = [faces[labels[face[(offset+i)%5][::-1]]] for i in range(3)]
            if list(map(len, neighbours)) != [5,5,5]:
                continue
            inside = {v for f in [face]+neighbours for v,w in f}
            if frozenset(inside) in seen:
                continue
            seen.add(frozenset(inside))
            reading = identify(rot, inside, piece)
            if reading is None:
                continue
            ports = reading['ordered_ports']
            guards = exterior_guards(rot, inside, ports)
            if not guards['connected'] or not guards['opposite_return']:
                continue
            target = tree_replace(rot, inside, reading)
            try:
                class_check(target)
                terminal, steps = normalize(target)
            except AssertionError:
                continue
            result.append(dict(status='complete reduction geometry', piece='PentagonalDiamondTangle',
                               core_vertices=len(inside), complete_reading=reading,
                               opposite_return=guards['opposite_return'], return_code=guards['return_code'],
                               exterior_connected=guards['connected'], exterior_bridges=guards['bridges'],
                               target_vertices=len(target), normalized_vertices=len(terminal),
                               normalization_steps=steps, terminal_rotation=terminal))
    return result


def native_continuations(rot):
    candidates = joint_occurrences(rot) + six_port_occurrences(rot)
    result = []
    for candidate in candidates:
        if candidate['status'] != 'complete reduction geometry':
            continue
        candidate['piece'] = candidate.get('piece', 'JointDiamondTangle')
        terminal = terminal_kind(candidate['terminal_rotation'])
        if terminal not in ('tetrahedron', 'cube'):
            continue
        if not candidate['opposite_return'] or not candidate['exterior_connected']:
            continue
        if candidate['piece'] == 'JointDiamondTangle' and candidate['exterior_bridges']:
            continue
        candidate['terminal'] = terminal
        result.append(candidate)
    return result


def replay():
    saved = json.loads((HERE / 'branched-diamond-supply-input.json').read_text())
    results = []
    for frequency in (2,3,4,5,6):
        raw = control(frequency)
        parent = {v:list(map(int,row.split(','))) for v,row in enumerate(raw['rotation'].split(';'))}
        i = j = frequency-2
        sites = occurrences(parent, set(), i, j)
        assert sites
        site = next(s for s in sites if list(s[0]) == saved['path']) if frequency==3 else sites[0]
        rot, rim = insert(parent, *site)
        initial_hash = rotation_hash(rot)
        protected = set(rim)
        branch_edges = {edge(v,w) for v in protected for w in rot[v] if w in protected}
        trace, changed_policy = [], False
        for _ in range(12):
            continuations = native_continuations(rot)
            if continuations:
                chosen = min(continuations, key=lambda c:(c['normalized_vertices'], c['target_vertices']))
                break
            guard = protected & set(rot)
            candidates = tube_candidates(rot, guard)
            policy = 'preserve inserted vertices'
            if not candidates:
                candidates = tube_candidates(rot, set())
                policy = 'ordinary all-width tube'
                changed_policy = True
            assert candidates, (frequency, len(rot), 'No permitted continuation in bounded test')
            target, step = min(candidates, key=lambda r:(-r[1]['unchanged_branch_stars'], r[1]['target_vertices']))
            target_edges = {edge(v,w) for v in target for w in target[v]}
            retained = branch_edges <= target_edges
            if policy == 'preserve inserted vertices':
                assert retained
            step.update(policy=policy, all_initial_branch_edges_retained=retained,
                        source_rotation_sha256=rotation_hash(rot), target_rotation_sha256=rotation_hash(target))
            trace.append(step)
            rot = target
        else:
            raise AssertionError('Bounded continuation limit reached')
        result = dict(parameters=[i,j], frequency=frequency, recognized_constructor_sites=len(sites),
                      selected_insertions_replayed=1, source_vertices=len(parent),
                      constructed_vertices=len(parent)+len(site[0]), inserted_vertices=len(rim),
                      source_rotation_sha256=rotation_hash(parent), constructed_rotation_sha256=initial_hash,
                      constructor_path=list(site[0]), constructor_ports=list(site[1]),
                      tube_reductions=trace, changed_protected_policy=changed_policy, continuation=chosen)
        results.append(result)
    pins = ['alternating_cycle_probe.py', 'check_branched_constructor_repair.py',
            'check_branched_corner_supply.py', 'check_branched_square_continuation.py',
            'check_branched_internal_variation.py', 'diamond_supply_probe.py',
            'branched-diamond-supply-input.json']
    source_pins = {name:hashlib.sha256((HERE/name).read_bytes()).hexdigest() for name in pins}
    for name in ('JointDiamondTangle', 'PentagonalDiamondTangle', 'PentagonalLobeTreeGeometry'):
        source_pins[name+'.lean'] = hashlib.sha256((SOURCE/(name+'.lean')).read_bytes()).hexdigest()
    return dict(scope='Independent finite geometry; no universal repair, Lean occurrence supply or family induction.',
                source_pins=source_pins, results=results, catalogue_entries_removed=0)


def receipt_json(value, depth=0):
    """Keep each small geometry record and its integer arrays on one line."""
    short = json.dumps(value, separators=(',', ':'))
    if len(short) <= 700 or not isinstance(value, (dict, list)):
        return short
    pad = '  ' * depth
    if isinstance(value, list):
        rows = [receipt_json(v, depth+1) for v in value]
        return '[\n' + ',\n'.join(pad+'  '+r for r in rows) + '\n'+pad+']'
    rows = [json.dumps(k)+': '+receipt_json(v, depth+1) for k,v in value.items()]
    return '{\n' + ',\n'.join(pad+'  '+r for r in rows) + '\n'+pad+'}'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args()
    data = json.loads(json.dumps(replay()))
    if args.check:
        assert data == json.loads(RECEIPT.read_text())
    else:
        RECEIPT.write_text(receipt_json(data)+'\n')
    for r in data['results']:
        c = r['continuation']
        counts = [r['constructed_vertices']]+[s['target_vertices'] for s in r['tube_reductions']]
        counts += [c['target_vertices']]
        print(f"B{tuple(r['parameters'])}: " + ' -> '.join(map(str,counts)) +
              f" -> {c['normalized_vertices']} ({c['terminal']}; " +
              f"{len(c['normalization_steps'])} facial steps)")


if __name__ == '__main__':
    main()
