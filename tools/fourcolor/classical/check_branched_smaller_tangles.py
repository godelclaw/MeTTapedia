#!/usr/bin/env python3
"""Test repair-free planar forest and single-cycle replacements on eight ports.

This enumerates the stated rooted-tree/cyclic-block syntax only. It does
not enumerate all smaller tangles, or establish physical impossibility.
"""
from itertools import combinations,product
from functools import lru_cache
from check_branched_boundary_game import b00_extends

WORDS=tuple(w for w in product((1,2,3),repeat=8) if all(w.count(c)%2==0 for c in (1,2,3)))
BAD=frozenset(w for w in WORDS if not b00_extends(w))
ALL_MASK=(1<<len(WORDS))-1


def flow(w,ports):
    result=0
    for p in ports:result^=w[p]
    return result


@lru_cache(None)
def trees(ports):
    if len(ports)==1:return ((),)
    result=[]
    for cut in range(1,len(ports)):
        for left in trees(ports[:cut]):
            for right in trees(ports[cut:]):
                result.append((ports,)+left+right)
    return tuple(result)


@lru_cache(None)
def forests(ports):
    if not ports:return ((),)
    result=[]
    for size in range(2,len(ports)+1):
        for rest in combinations(range(1,len(ports)),size-1):
            indices=(0,)+rest
            block=tuple(ports[i] for i in indices)
            gaps=[ports[a+1:b] for a,b in zip(indices,indices[1:])]+[ports[indices[-1]+1:]]
            for fillings in product(*(forests(g) for g in gaps)):
                result.append((block,)+sum(fillings,()))
    return tuple(result)


@lru_cache(None)
def forest_block_masks(block):
    result=[]
    for shape in trees(block[1:]):
        mask=0
        for i,w in enumerate(WORDS):
            if flow(w,block)==0 and all(flow(w,a)!=0 for a in shape):mask|=1<<i
        result.append((mask,shape))
    return tuple(result)


@lru_cache(None)
def rooted_masks(block):
    result=[]
    for shape in trees(block):
        mask=0
        for i,w in enumerate(WORDS):
            if flow(w,block)!=0 and all(flow(w,a)!=0 for a in shape):mask|=1<<i
        result.append((mask,shape))
    return tuple(result)


def cycle_extends(extras):
    for seed in (1,2,3):
        current=seed
        for extra in extras:
            current^=extra
            if current==0:break
        else:
            if current==seed:return True
    return False


def compare(mask):
    words=[w for i,w in enumerate(WORDS) if (mask>>i)&1]
    bad=[w for w in words if w in BAD]
    return len(words),len(bad),bad[0] if bad else None


def run():
    fs=[];cs=[];passers=[]
    for partition in forests(tuple(range(8))):
        for blocks in product(*(forest_block_masks(b) for b in partition)):
            mask=ALL_MASK
            for bmask,shape in blocks:mask&=bmask
            size,bad,w=compare(mask)
            record=dict(kind='forest',vertices=8-2*len(partition),partition=partition,
                        shapes=[s for m,s in blocks],support=size,failing_words=bad,witness=w)
            fs.append(record)
            if bad==0:passers.append(record)
    for size in range(3,9):
        for cuts in combinations(range(8),size):
            blocks=tuple(tuple((cut+j)%8 for j in range((cuts[(i+1)%size]-cut)%8))
                         for i,cut in enumerate(cuts))
            cycle_mask=0
            for i,w in enumerate(WORDS):
                extras=tuple(flow(w,b) for b in blocks)
                if all(extras) and cycle_extends(extras):cycle_mask|=1<<i
            for choices in product(*(rooted_masks(b) for b in blocks)):
                mask=cycle_mask
                for bmask,shape in choices:mask&=bmask
                count,bad,w=compare(mask)
                record=dict(kind='single-cycle',vertices=8,cycle_size=size,blocks=blocks,
                            shapes=[s for m,s in choices],support=count,failing_words=bad,witness=w)
                cs.append(record)
                if bad==0:passers.append(record)
    result=dict(scope='Finite interface-syntax test only: noncrossing cubic forests and a single cycle with exterior rooted trees.',
                boundary_ports=8,forest_candidates=len(fs),single_cycle_candidates=len(cs),
                universal_fixed_boundary_replacements=len(passers),passing_candidates=passers,
                best_forest=min(fs,key=lambda r:r['failing_words']),
                best_single_cycle=min(cs,key=lambda r:r['failing_words']))
    return result
