#!/usr/bin/env python3
"""Compare the two symbolic Lean rim patterns with the exact co-closure.

The physical interpretation and spherical-shore reconstruction are Lean
theorems. This program independently identifies their finite boundary domain
and checks all decoded recipes against literal rim incidences.
"""
from __future__ import annotations

import argparse
import hashlib
from itertools import permutations
import json
from pathlib import Path
import re

import check_l0_defect_selector as n

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[2]
LEAN = REPO/'lean/mettapedia/Mettapedia/GraphTheory/FourColor'


def definition(text, name):
    found = re.search(r'^def '+re.escape(name)+r'\b.*?(?=^def |^theorem |^private |^end )',
                      text, re.MULTILINE | re.DOTALL)
    assert found is not None, name
    return found.group(0)


def replay():
    source = LEAN/'L0RimCoclosure.lean'
    text = source.read_text()
    mates = [tuple(map(int,row.split(',')))
             for row in re.findall(r'!\[([0-9,]+)\]',definition(text,'fullMate'))]
    assert len(mates)==5
    decoded = {tuple(sorted((i,m[i]) for i in range(6) if i<m[i])) for m in mates}
    assert decoded == set(n.matchings(tuple(range(6))))
    words = [row.split(',') for row in re.findall(r'!\[([ab,]+)\]',definition(text,'patternWord'))]
    selectors = [tuple(map(int,row.split(',')))
                 for row in re.findall(r'\{([0-9,]+)\}',definition(text,'selectedPorts'))]
    recipes = [row.split(',') for row in re.findall(r'!\[([ab+,]+)\]',definition(text,'completion'))]
    assert len(words)==2 and len(selectors)==10 and len(recipes)==10
    assert all(len(w)==6 for w in words) and all(len(x)==9 for x in recipes)
    small, accepted = n.words()
    parity, winning = n.rim_coclosure(accepted)
    extra = set()
    checks = 0
    for a,b in permutations((1,2,3),2):
        values = {'a':a,'b':b,'a+b':a^b}
        for kind,w in enumerate(words):
            word = tuple(values[t] for t in w)
            extra.add(word)
            assert word not in small and word not in accepted
            for pattern,mate in enumerate(mates):
                selected = set(selectors[kind*5+pattern])
                assert all((p in selected)==(mate[p] in selected) for p in range(6))
                switched = tuple(a^b^c if p in selected else c for p,c in enumerate(word))
                assert switched in accepted
                internal = [values[t] for t in recipes[kind*5+pattern]]
                stars = [[] for _ in range(8)]
                for i,(u,v) in enumerate([(j,(j+1)%8) for j in range(8)]+[(1,5)]):
                    stars[u].append(internal[i]);stars[v].append(internal[i])
                for p,v in enumerate((0,2,3,4,6,7)):
                    stars[v].append(switched[p])
                assert all(sorted(star)==[1,2,3] for star in stars)
                checks += 1
    assert winning == accepted|extra
    assert (len(parity),len(accepted),len(extra),len(winning))==(183,75,12,87)
    assert small&winning == small&accepted and len(small&winning)==6
    sources = [Path(__file__).resolve(),source,LEAN/'L0RimCoclosureAudit.lean']
    return {'parity_words':len(parity),'direct_rim_words':len(accepted),
            'additional_pattern_words':len(extra),'exact_coclosure_words':len(winning),
            'complete_noncrossing_mates':len(mates),'literal_recipe_checks':checks,
            'smaller_words':len(small),'smaller_words_in_coclosure':len(small&winning),
            'new_smaller_words_supplied':0,'global_L0_proved':False,
            'sha256':{str(p.relative_to(REPO)):hashlib.sha256(p.read_bytes()).hexdigest() for p in sources}}


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check',action='store_true')
    args=parser.parse_args()
    result=replay()
    if args.check:
        saved=json.loads((HERE/'l0-rim-coclosure-measurements.json').read_text())
        assert saved['program_result']==result
        print('Rim co-closure: exact two-pattern domain, all five mates and sixty literal recipes passed.')
    else:
        print(json.dumps(result,indent=2))


if __name__=='__main__':
    main()
