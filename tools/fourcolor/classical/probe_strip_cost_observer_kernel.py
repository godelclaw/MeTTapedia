"""Replay a two-state obstruction to the cost-two strip observation.

Each abstract state supplies one representative word. For every colour pair
it has a balanced noncrossing matching whose ENTIRE switched orbit remains
in the two abstract states. This postfixed kernel defeats D-closure followed
by widening to the complete cost-two matrix and both cap lists.

The representatives need not be the actual next response words. Therefore
this is not a consistent set of physical boundary words or a counterexample
to strip D-reducibility. A more informative observation may still succeed.

The chromogram mirror follows Gonthier/Werner and Emery. The original
reducibility mathematics is due to Robertson, Sanders, Seymour and Thomas.
This script uses no original configuration certificate or completed theorem.
"""
from collections import Counter
from functools import lru_cache
from itertools import product
import argparse
import json
import time
from pathlib import Path
from audit_capped_triangle_strip import geometry,verify_rotations
from bounded_fan_geometry import colour_boundary
from probe_strip_transfer_invariant import signature
from probe_diamond_kempe import matches,matchg

if not __debug__:
    raise SystemExit('Run without Python optimization: assertions are audit checks.')

TURNS='LR'*6
WORDS=[(1,1,1,1,1,1,2,2,1,1,1,1,2,2,2,2,2,2,2,2),
       (1,1,1,1,1,1,2,2,1,1,2,2,1,1,1,1,2,2,2,2)]
G=geometry(TURNS);R=len(G['ring']);MIDDLE=tuple(G['core'][1:-1])

def lists_at(word):
    field=colour_boundary(G['ring'],word)
    return tuple(sum(1<<c for c in range(4) if all(field[x]!=c
                 for x in G['adjacency'][v] if x<R)) for v in G['core'])

def pairing_choices(word,a,b):
    positions=[i for i,c in enumerate(word) if c==a or c==b]
    assert len(positions)%2==0
    if not positions:return [()]
    n=len(positions)
    return [tuple(zip(positions[::2],positions[1::2])),
            tuple([(positions[-1],positions[0])]+list(zip(positions[1:-1:2],positions[2::2]))),
            tuple((positions[i],positions[-1-i]) for i in range(n//2))]

def noncrossing(pairs):
    normalized=[tuple(sorted(p)) for p in pairs]
    return all(not (a<c<b<d or c<a<d<b) for i,(a,b) in enumerate(normalized)
               for c,d in normalized[i+1:])

def chromogram(word,pairs,a,b):
    gram=['s']*len(word)
    for u,v in pairs:
        u,v=sorted((u,v))
        gram[u]='['
        gram[v]='0' if word[u]==word[v] else '1'
    gram=''.join(gram)
    assert (gram.count('s')+gram.count('1'))%2==0
    palette={6-a-b:1,a:2,b:3}
    normalize=lambda w:tuple(palette[c] for c in w)
    assert matchg(normalize(word),gram)
    assert matches(gram)=={normalize(w) for w in outcomes(word,pairs,a,b)}
    return gram

def outcomes(word,pairs,a,b):
    for bits in product((False,True),repeat=len(pairs)):
        result=list(word)
        for flip,(u,v) in zip(bits,pairs):
            if flip:result[u]=a+b-result[u];result[v]=a+b-result[v]
        yield tuple(result)

def short_class(lists):
    a,b=lists[0],lists[-1]
    if a.bit_count()!=2 or b.bit_count()!=2:return None
    intersection=(a&b).bit_count()
    return 2-intersection if intersection in (1,2) else None

@lru_cache(None)
def zero_one_possible(masks):
    """Actual induced graph search; no transfer matrix or cap constraints.

    Free each possible single exceptional middle vertex in turn. A proper
    middle field with zero/one list violations would be found in one trial.
    """
    adjacency=[{j for j,v in enumerate(MIDDLE) if v in G['adjacency'][u]}
               for u in MIDDLE]
    def search(domains):
        if any(not d for d in domains):return False
        singles=[i for i,d in enumerate(domains) if d.bit_count()==1]
        # Arc propagation is independent of the ordered twelve-pair transfer.
        pending=list(singles)
        while pending:
            i=pending.pop();bit=domains[i]
            for j in adjacency[i]:
                if not domains[j]&bit:continue
                if domains[j]==bit:return False
                domains[j]&=~bit
                if domains[j].bit_count()==1:pending.append(j)
        unresolved=[i for i,d in enumerate(domains) if d.bit_count()>1]
        if not unresolved:return True
        i=min(unresolved,key=lambda i:(domains[i].bit_count(),-len(adjacency[i])))
        for c in range(4):
            if domains[i]&(1<<c):
                changed=domains.copy();changed[i]=1<<c
                if search(changed):return True
        return False
    for free in range(len(masks)):
        domains=list(masks);domains[free]=15
        if search(domains):return True
    return False


def run(output):
    start=time.monotonic();states=[]
    verify_rotations(G)
    assert zero_one_possible((15,)*len(MIDDLE))
    assert not zero_one_possible((0,)*len(MIDDLE))
    expected=[signature(TURNS,lists_at(w),2) for w in WORDS]
    saturated=3**144-1
    assert expected==[(3,3,saturated),(3,5,saturated)]
    unique_outcomes=set();counts=Counter()
    for si,word in enumerate(WORDS):
        defenses=[]
        for a,b in ((1,2),(1,3),(2,3)):
            chosen=None
            for pairs in pairing_choices(word,a,b):
                reached=Counter()
                for other in outcomes(word,pairs,a,b):
                    obs=signature(TURNS,lists_at(other),2)
                    if obs not in expected:break
                    reached[expected.index(obs)]+=1
                else:
                    chosen=(pairs,reached);break
            assert chosen is not None
            pairs,reached=chosen
            active={i for i,c in enumerate(word) if c in (a,b)}
            assert {x for p in pairs for x in p}==active
            assert len(active)==2*len(pairs)
            assert noncrossing(pairs)
            gram=chromogram(word,pairs,a,b)
            # Independent full-orbit verification, including all simultaneous
            # flips; cap-class identification uses literal set cardinalities.
            for other in outcomes(word,pairs,a,b):
                assert len(other)==R and set(other)<={1,2,3}
                total=0
                for color in other:total^=color
                assert total==0
                masks=lists_at(other)
                result=short_class(masks)
                assert result in (0,1)
                assert not zero_one_possible(masks[1:-1])
                unique_outcomes.add(other);counts[result]+=1
            defenses.append(dict(colour_pair=[a,b],matching=pairs,
                                 chromogram=gram,
                                 all_subset_responses=2**len(pairs),reached_classes=dict(reached)))
        states.append(dict(word=word,cap_class=si,defenses=defenses))
    result=dict(status='PROGRAM_COUNTEREXAMPLE_TO_ABSTRACTION_ONLY',
                turns=TURNS,triangles=len(TURNS)+2,ring=R,
                abstract_states=[dict(cap_masks=[3,3],matrix='Every entry is 2'),
                                 dict(cap_masks=[3,5],matrix='Every entry is 2')],
                states=states,unique_response_words=len(unique_outcomes),
                response_counts=dict(counts),independent_list_problems=zero_one_possible.cache_info().currsize,
                independent_check='Actual induced graph has no proper field with at most one middle-list violation; all matched-pair subset flips checked.',
                meaning='Each observation has a representative whose every colour-pair choice admits a noncrossing matching with every subset response in these two observations. This is a postfixed kernel of observation-widened D, not a consistent set of actual boundary words or a physical trapped exterior.',
                new_oracles=0,certificates_removed=0,seconds=round(time.monotonic()-start,3))
    output.parent.mkdir(parents=True,exist_ok=True)
    output.write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(result,indent=2),flush=True)

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output',type=Path,required=True)
    run(parser.parse_args().output)
