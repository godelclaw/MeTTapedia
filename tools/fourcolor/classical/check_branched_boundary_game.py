#!/usr/bin/env python3
"""Adversarial ordered-boundary test; not a physical counterexample checker.

All matchings here are noncrossing. Each turn may forget correlations with
other colour pairs, so a failed game does not establish physical failure.
Winning would be sufficient for any exterior supplying those matchings.
"""
from functools import lru_cache
from itertools import product, combinations


@lru_cache(None)
def matchings(active):
    if not active:
        return ((),)
    p = active[0]
    result = []
    for j in range(1, len(active), 2):
        for inside in matchings(active[1:j]):
            for outside in matchings(active[j+1:]):
                result.append(((p,active[j]),)+inside+outside)
    return tuple(result)


def b00_extends(word):
    positions = (0,1,4,5,6,8,9,11)
    port = dict(zip(positions,word))
    for seed, u, v in product((1,2,3),repeat=3):
        previous = seed
        for vertex in range(12):
            extra = port.get(vertex, u if vertex in (2,10) else v)
            if extra == previous:
                break
            previous ^= extra
        else:
            if previous == seed:
                return True
    return False


def replies(word,pair,matching,unions):
    result = set()
    subsets = range(1,1<<len(matching)) if unions else [1<<i for i in range(len(matching))]
    for selected in subsets:
        next_word = list(word)
        for i,(p,q) in enumerate(matching):
            if (selected>>i)&1:
                next_word[p] ^= pair[0]^pair[1]
                next_word[q] ^= pair[0]^pair[1]
        result.add(tuple(next_word))
    return frozenset(result)


def run(unions):
    words = tuple(w for w in product((1,2,3),repeat=8)
                  if all(w.count(c)%2 == 0 for c in (1,2,3)))
    good = {w for w in words if b00_extends(w)}
    actions = {}
    for w in words:
        if w in good:
            continue
        actions[w] = {
            pair: tuple(replies(w,pair,m,unions)
                        for m in matchings(tuple(i for i,c in enumerate(w) if c in pair)))
            for pair in combinations((1,2,3),2)
        }
    ranks = dict.fromkeys(good,0)
    histogram = [len(good)]
    while True:
        reached = {w for w in actions if w not in ranks and
                   any(all(any(reply in ranks for reply in options)
                           for options in completions)
                       for completions in actions[w].values())}
        if not reached:
            break
        histogram.append(len(reached))
        ranks.update(dict.fromkeys(reached,len(histogram)-1))
    bad = sorted(set(words)-ranks.keys())
    witness = bad[0] if bad else None
    obstructions = {}
    if witness:
        for pair in combinations((1,2,3),2):
            active = tuple(i for i,c in enumerate(witness) if c in pair)
            for m in matchings(active):
                if all(reply not in ranks for reply in replies(witness,pair,m,unions)):
                    obstructions[str(pair)] = m
                    break
    return {
        'scope':'Adversarial noncrossing game; independent matching choices are an overapproximation of an actual common exterior.',
        'allow_union_of_components':unions,
        'parity_words':len(words), 'direct_extensions':len(good),
        'winning_words':len(ranks), 'unresolved_words':len(bad),
        'rank_counts':histogram, 'smallest_unresolved':witness,
        'blocking_matchings':obstructions,
        'unresolved_modulo_palette':len({normalize(w) for w in bad}),
        'unresolved_words_list':bad,
    }


def normalize(w):
    names = {}
    return tuple(names.setdefault(c,len(names)+1) for c in w)
