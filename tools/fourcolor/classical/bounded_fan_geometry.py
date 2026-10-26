#!/usr/bin/env python3
"""Exact free completions and joint boundary tests for bounded fans.

The fan has hub degree d, d-3 consecutive prescribed neighbours, and three
unrestricted remaining neighbours. All prescribed neighbours have degree 5,
except the penultimate one, which has degree 5+e. This is a geometry and
witness probe, not a reducibility theorem. RSST sources are supplied separately.
"""
from itertools import product
from collections import Counter
from functools import reduce
from operator import xor
from pathlib import Path
import argparse
import json
from hashlib import sha256

from audit_capped_triangle_strip import from_faces, map_iso, proper
from configuration_map_isomorphism import EXPECTED_HASHES, records

if not __debug__:
    raise SystemExit('Run without Python optimization: assertions are audit checks.')

CATALOGUE = {(7,0):24,(7,1):26,(8,0):324,(8,1):327,
             (9,0):567,(9,1):570,(10,0):622,(10,1):623,(11,0):633}


def geometry(d, e=0):
    assert d >= 6 and e in (0,1)
    k = d-3
    core = list(range(k+1))
    faces = [[0,i,i+1] for i in range(1,k)]
    degree = [d]+[5]*k
    degree[k-1] += e
    internal = [k]+[2]+[3]*(k-2)+[2]
    hats = [k+1+i for i in range(k+1)]
    fresh = 2*(k+1)
    ring = []
    free = {}
    for i,v in enumerate(core):
        path = [hats[(i-1) % len(core)]]
        for _ in range(degree[i]-internal[i]-2):
            free[v] = fresh
            path.append(fresh)
            fresh += 1
        path.append(hats[i])
        assert len(path) == degree[i]-internal[i]
        ring.extend(path[:-1])
        faces.extend([v,a,b] for a,b in zip(path,path[1:]))
        faces.append([(i+1) % len(core),v,hats[i]])
    faces.append(ring[::-1])
    labels = {v:i for i,v in enumerate(ring+core)}
    faces = [[labels[v] for v in f] for f in faces]
    ring = list(range(len(ring)))
    g = from_faces(faces,ring)
    assert len(g['adjacency']) == 2*d-1+e and len(ring) == d+1+e
    g.update(d=d,e=e,core=[labels[v] for v in core],hub=labels[0],
             petals=[labels[v] for v in core[1:]],hats=[labels[v] for v in hats],
             free={v:labels[w] for v,w in free.items()})
    assert all(len(g['adjacency'][labels[v]]) == degree[v] for v in core)
    return g


def record(g):
    """Convert an already ring-first literal graph for the pinned map verifier."""
    assert g['ring'] == list(range(len(g['ring'])))
    return dict(vertices=len(g['adjacency']), ring=len(g['ring']),
                darts=[(v+1,w+1) for v in sorted(g['stars']) for w in g['stars'][v]])


def relabel(g):
    order = g['ring']+sorted(set(g['adjacency'])-set(g['ring']))
    labels = {v:i for i,v in enumerate(order)}
    out = from_faces([[labels[v] for v in f] for f in g['faces']],list(range(len(g['ring']))))
    return out,labels


def grow(g):
    """Actual subdivision/fan target and an ear/fan comparison source.

    The source retains the old boundary edge, whereas the target flips it
    to the old hub and the fresh ear. No colouring transport is assumed.
    """
    u,b,left = g['free'][0],g['hats'][0],g['free'][1]
    hub = g['hub']
    ear = len(g['adjacency'])
    cap = ear+1
    faces = []
    found = 0
    for f in g['faces'][:-1]:
        if len(f)==3 and u in f and f[(f.index(u)+1)%3] == b:
            assert f[(f.index(u)+2)%3] == hub
            faces.extend([[u,ear,hub],[ear,b,hub]])
            found += 1
        else:
            faces.append(f)
    assert found == 1
    ring = g['ring'].copy()
    i = ring.index(b)
    assert ring[(i-1)%len(ring)] == u and ring[(i+1)%len(ring)] == left
    ring[i:i+1] = [ear,cap]
    fan_faces = [[b,ear,cap],[left,b,cap]]
    target = from_faces(faces+fan_faces+[ring[::-1]],ring)
    source = from_faces(g['faces'][:-1]+[[b,u,ear]]+fan_faces+[ring[::-1]],ring)
    assert len(target['adjacency'][b]) == 5
    assert len(target['adjacency'][hub]) == g['d']+1
    assert len(source['adjacency'][hub]) == g['d']
    assert {(v,w) for v in source['adjacency'] for w in source['adjacency'][v]} - \
           {(v,w) for v in target['adjacency'] for w in target['adjacency'][v]} == {(u,b),(b,u)}
    assert {(v,w) for v in target['adjacency'] for w in target['adjacency'][v]} - \
           {(v,w) for v in source['adjacency'] for w in source['adjacency'][v]} == {(hub,ear),(ear,hub)}
    canonical,labels = relabel(target)
    assert map_iso(geometry(g['d']+1,g['e']),record(canonical)) is not None
    return source,target,dict(old_edge=[u,b],new_edge=[hub,ear],ear=ear,cap=cap,
                              output_ring=ring,hub=hub,old_hat=b,left=left,
                              target_labels=labels)


def colour_boundary(ring, word):
    assert len(ring)==len(word) and reduce(xor,word,0)==0
    colour = 0
    result = {}
    for v,c in zip(ring,word):
        result[v] = colour
        colour ^= c
    assert colour == 0 and len(result)==len(ring)
    return result


def extend(g, boundary, equal=None, fixed=None):
    """Independent small-domain search returning a complete genuine witness."""
    adjacency = g['adjacency']
    colours = dict(boundary)
    if fixed:
        assert not (set(fixed)&set(colours))
        colours.update(fixed)
    ignored = {frozenset(equal)} if equal else set()

    def adjacent(a,b):
        return b in adjacency[a] and frozenset((a,b)) not in ignored

    def visit():
        if equal and all(v in colours for v in equal) and colours[equal[0]]!=colours[equal[1]]:
            return None
        if len(colours)==len(adjacency):
            return colours.copy()
        domains = {}
        for v in adjacency:
            if v in colours:continue
            allowed = set(range(4))-{colours[w] for w in adjacency[v]
                                    if w in colours and adjacent(v,w)}
            if equal and v in equal:
                w = equal[1] if v == equal[0] else equal[0]
                if w in colours:allowed &= {colours[w]}
            if not allowed:return None
            domains[v] = allowed
        v = min(domains,key=lambda v:(len(domains[v]),-len(adjacency[v]),v))
        for c in sorted(domains[v]):
            colours[v] = c
            out = visit()
            if out is not None:return out
            del colours[v]
        return None

    if any(colours[v]==colours[w] for v in colours for w in adjacency[v]
           if w in colours and adjacent(v,w)):
        return None
    return visit()


def words(r):
    # Fix the first nonzero edge colour; the remaining palette symmetries are
    # harmless for support-inclusion checks and save a factor three.
    for tail in product((1,2,3),repeat=r-2):
        prefix=(1,)+tail
        last=reduce(xor,prefix,0)
        if last:yield prefix+(last,)


def transfer_probe(d,e):
    parent=geometry(d,e)
    source,target,op=grow(parent)
    counts=Counter()
    failures=[]
    for word in words(len(target['ring'])):
        boundary=colour_boundary(target['ring'],word)
        old=extend(source,boundary)
        if old is None:continue
        counts['source_supported']+=1
        new=extend(target,boundary)
        if new is None:
            counts['transfer_failures']+=1
            if len(failures)<3:
                failures.append(dict(word=word,boundary=boundary,source_colouring=old))
        else:counts['target_supported']+=1
    return dict(hub=d,e=e,operation=op,counts=counts,failures=failures)


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--configurations',type=Path,required=True)
    p.add_argument('--output',type=Path,required=True)
    p.add_argument('--transfer',type=int,nargs='*',default=[7])
    args=p.parse_args()
    raw=args.configurations.read_bytes()
    assert sha256(raw).hexdigest()==EXPECTED_HASHES['configurations']
    rs=records(raw.decode())
    bridges=[]
    for d in range(7,12):
        for e in (0,1):
            g=geometry(d,e)
            ordinal=CATALOGUE.get((d,e))
            bridge=map_iso(g,rs[ordinal-1]) if ordinal else None
            if ordinal:assert bridge is not None,(d,e,ordinal)
            bridges.append(dict(hub=d,e=e,ring=len(g['ring']),vertices=len(g['adjacency']),
                                configuration=ordinal,complete_rotation_bridge=bridge))
    trials=[transfer_probe(d,e) for d in args.transfer for e in (0,1)]
    receipt=dict(status='PROGRAM_GEOMETRY_AND_JOINT_TRANSFER_TEST_ONLY',
                 source_sha256=sha256(raw).hexdigest(),family_bridges=bridges,transfer_trials=trials)
    args.output.write_text(json.dumps(receipt,indent=2)+'\n')
    print(json.dumps([dict(hub=t['hub'],e=t['e'],**t['counts']) for t in trials],indent=2))


if __name__=='__main__':main()
