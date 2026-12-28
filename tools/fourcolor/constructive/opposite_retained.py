"""An obstruction to a boundary game with two opposite retained vertices.

Use only cyclic words. The opponent may choose a new noncrossing matching
after each move. There is no claim of a single exterior realizing them all.
"""

from functools import cache
from itertools import product


def rename(word):
    names = {}
    return tuple(names.setdefault(x, len(names)) for x in word)


def words(prefix=(0, 1)):
    """Proper eight-cycles, once each up to a global colour permutation."""
    if len(prefix) == 8:
        if prefix[-1] != prefix[0]:
            yield prefix
        return
    for x in range(min(4, max(prefix) + 2)):
        if x != prefix[-1]:
            yield from words(prefix + (x,))


def fills(w):
    # The retained neighbours are at slots 1 and 5. Each intervening
    # pair of pentagons sees two consecutive edges on the boundary.
    def free(i):
        return set(range(4)) - {w[i], w[(i+1) % 8]}

    for r in product([w[1]], free(2), free(3), [w[5]], free(6), free(7)):
        if len(set(r)) < 4 and all(x != r[i-1] for i, x in enumerate(r)):
            return True
    return False


@cache
def pairings(gaps):
    if not gaps:
        return [()]
    if len(gaps) % 2:
        raise ValueError("the two colour classes must alternate")
    return [((gaps[0], gaps[j]),) + inside + outside
            for j in range(1, len(gaps), 2)
            for inside in pairings(gaps[1:j])
            for outside in pairings(gaps[j+1:])]


def answers(w, d, matching):
    """Allow every combination of both class flips on each paired interval."""
    orbit = {w}
    for i, j in matching:
        for first in (False, True):
            orbit |= {tuple(x ^ d if i < t <= j and ((x in (0, d)) == first) else x
                            for t, x in enumerate(v)) for v in orbit}
    return {rename(v) for v in orbit}


def survives(w, pool):
    for d in (1, 2, 3):
        gaps = tuple(i for i, x in enumerate(w) if x ^ w[(i+1) % 8] != d)
        if not any(answers(w, d, m) <= pool for m in pairings(gaps)):
            return False
    return True


def main():
    universe = set(words())
    pool = {w for w in universe if not fills(w)}
    history = [len(pool)]
    while True:
        rest = {w for w in pool if survives(w, pool)}
        if rest == pool:
            break
        pool = rest
        history.append(len(pool))
    if len(universe) != 274 or len(pool) != 127 or any(fills(w) for w in pool):
        raise ValueError("unexpected fixed point")
    if min(pool) != (0, 1, 0, 1, 0, 1, 0, 2):
        raise ValueError("missing representative")
    print("Proper words", len(universe), "unresolved", history, "first", min(pool))


if __name__ == "__main__":
    main()
