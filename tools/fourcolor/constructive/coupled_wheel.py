"""Coupled five- and six-petal wheels, in ordinary set notation.

The Lean proof computes directly on all named colours with the first
position fixed, and the last as well for the longer rim.
This replay uses one representative per colour orbit.
Intervals omit the earlier gap position and include the later one.
"""

from itertools import product


def name(word):
    names = {}
    return tuple(names.setdefault(x, len(names)) for x in word)


def proper(word):
    return all(x != word[i-1] for i, x in enumerate(word))


def fills(w):
    sectors = [w[:2]] + [(w + w[:1])[j:j+3] for j in range(1, len(w), 2)]
    choices = [set(range(4)) - set(row) for row in sectors]
    return any(proper(p) and len(set(p)) < 4 for p in product(*choices))


def replies(w, i, j, d):
    lo, hi = sorted((i, j))
    for pair in ((0, d), set(range(4)) - {0, d}, range(4)):
        yield name(x ^ d if lo < r <= hi and x in pair else x for r, x in enumerate(w))


def escapes(w, blocked):
    for d in (1, 2, 3):
        turns = [i for i in range(len(w)) if w[i] ^ w[(i+1) % len(w)] != d]
        for i in turns:
            if all(any(v not in blocked for v in replies(w, i, j, d)) for j in turns if j != i):
                return True
    return False


def proper_names(n, prefix=(0, 1)):
    if len(prefix) == n:
        if prefix[-1] != 0:
            yield prefix
        return
    for x in range(min(4, max(prefix) + 2)):
        if prefix[-1] != x:
            yield from proper_names(n, prefix + (x,))


def replay(n, total, expected):
    shapes = set(proper_names(n))
    blocked = {w for w in shapes if not fills(w)}
    sizes = [len(blocked)]
    while blocked:
        smaller = {w for w in blocked if not escapes(w, blocked)}
        if smaller == blocked:
            raise ValueError(f"stationary at {len(blocked)}")
        blocked = smaller
        sizes.append(len(blocked))
    if len(shapes) != total or sizes != expected:
        raise ValueError((len(shapes), sizes))
    print(len(shapes), "proper words up to colour permutations")
    print("unfilled after each round, starting at zero", *sizes)


if __name__ == "__main__":
    replay(9, 820, [563, 461, 385, 317, 235, 110, 3, 0])
    replay(11, 7381, [6000, 4950, 4399, 3951, 3406, 2722, 1855, 945, 374, 27, 0])
