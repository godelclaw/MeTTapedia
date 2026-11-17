#!/usr/bin/env python3
"""Replay literal triangle caps on the two fixed adaptive-budget controls.

This is an independent program check, not the universal Lean proof. No
colouring search, embedding replacement or source reachability is assumed.
"""

import argparse
import json
from pathlib import Path

import check_native_adaptive_triangle as native


def control25():
    source = native.original
    left, right = source.cap(), source.cap()
    for i, face in enumerate(source.INSERTIONS):
        left = source.insert(left, face, 10 + i)
    seam = {0, 8, 9}
    left_cap = next(f for f in left if set(f) == seam)
    right_cap = next(f for f in right if set(f) == seam)
    rename = {v: v if v in seam else v + 100 for f in right for v in f}
    faces = [f for f in left if f != left_cap]
    faces += [tuple(rename[v] for v in reversed(f)) for f in right if f != right_cap]
    return native.from_faces(faces)


def probe(name, state, core=0):
    rho, face, label = state
    degree, graph, parent = native.summary(rho, face, label, core)
    assert min(degree.values()) >= 3 and parent['odd_noncore'] <= 12
    facial = native.cycles(face)
    owner = {d: i for i, f in enumerate(facial) for d in f}
    results, visited = [], set()
    for point in sorted(rho, key=repr):
        hub = label[point]
        if hub in visited or degree[hub] != 4 or label[native.alpha(point)] != core:
            continue
        visited.add(hub)
        spokes = [point]
        for _ in range(3):
            spokes.append(rho[spokes[-1]])
        rim = [label[native.alpha(d)] for d in spokes]
        other = rim[2]
        if other == core or other not in graph[core]:
            continue
        chords = {d[0] for d in rho if label[d] == core and label[native.alpha(d)] == other}
        for chord in sorted(chords, key=repr):
            cut = {spokes[0][0], spokes[2][0], chord}
            assert len(cut) == 3
            dual = {i: set() for i in range(len(facial))}
            for d in rho:
                if d[0] not in cut:
                    dual[owner[d]].add(owner[native.alpha(d)])
            parts, unseen = [], set(dual)
            while unseen:
                found = {min(unseen)}
                todo = list(found)
                while todo:
                    for v in dual[todo.pop()] - found:
                        found.add(v)
                        todo.append(v)
                unseen -= found
                parts.append(found)
            assert len(parts) == 2
            caps, joint = [], set()
            for part in parts:
                kept = {d for d in rho if owner[d] in part or owner[native.alpha(d)] in part}
                nr = native.restrict(rho, kept)
                nf = {d: nr[native.alpha(d)] for d in kept}
                nl = {d: label[d] for d in kept}
                dg, gr, shape = native.summary(nr, nf, nl, core)
                assert min(dg.values()) >= 3 and dg[hub] == 3
                outside = [d for d in kept if owner[d] not in part]
                assert len(outside) == 3 and {nl[d] for d in outside} == {hub, core, other}
                assert len(kept) < len(rho)
                interior = {v for v, n in dg.items() if v not in {hub, core, other} and n % 2}
                assert interior and not (interior & joint)
                joint |= interior
                for v in dg:
                    assert gr[v] == graph[v] & set(dg)
                    if v not in {hub, core, other}:
                        assert dg[v] == degree[v]
                root = next(d for d in nr if nl[d] == hub and nl[native.alpha(d)] == core)
                hs = [root, nr[root], nr[nr[root]]]
                index = next(i for i in (1, 2) if nl[native.alpha(hs[i])] == other)
                deleted = native.delete_three(nr, nf, nl, root)[:3]
                chosen = native.summary(*deleted, core)[2] if dg[other] % 2 else shape
                assert chosen['odd_noncore'] <= len(interior) + 1 <= parent['odd_noncore']
                caps.append(dict(vertices=shape['vertices'], darts=shape['darts'],
                    raw_odd=shape['odd_noncore'], seam_index=index, interior_odd=len(interior),
                    choice='delete' if dg[other] % 2 else 'retain',
                    selected_odd=chosen['odd_noncore']))
            assert all(v != core and degree[v] % 2 for v in joint)
            results.append(dict(hub=hub, opposite=other,
                other_degree_sum=degree[rim[1]] + degree[rim[3]], caps=caps))
    assert results
    return dict(name=name, parent=parent, cuts=results)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    cases = [probe('fixed_deletion_25', control25()), probe('over_guard_27', native.build()[2])]
    result = dict(status='program_checked_fixed_native_face_side_caps', cases=cases,
        scope='All blocked-triangle chord choices in two fixed native maps. '
        'Literal rotation, reversal, first returns, facial triangles, connectedness, '
        'cyclic vertex fibres, Euler identity, full graph observation and joint odd '
        'count checked. No original-source reachability is inferred.')
    text = json.dumps(result, indent=2) + '\n'
    if args.output:
        args.output.write_text(text)
    else:
        print(text, end='')


if __name__ == '__main__':
    main()
