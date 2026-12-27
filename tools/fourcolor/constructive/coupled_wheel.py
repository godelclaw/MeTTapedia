"""Seven rounds on the five-petal wheel, in ordinary set notation.

The Lean proof computes directly on all named colours with the first
position fixed. This replay uses one representative per colour orbit.
Intervals omit the earlier gap position and include the later one.
"""

from itertools import product


def name(word):
    names = {}
    return tuple(names.setdefault(x, len(names)) for x in word)


def proper(word):
    return all(x != word[i-1] for i, x in enumerate(word))


def fills(w):
    sectors = (w[:2], w[1:4], w[3:6], w[5:8], w[7:] + w[:1])
    choices = [set(range(4)) - set(row) for row in sectors]
    return any(proper(p) and len(set(p)) < 4 for p in product(*choices))


def replies(w, i, j, d):
    lo, hi = sorted((i, j))
    for pair in ((0, d), set(range(4)) - {0, d}, range(4)):
        yield name(x ^ d if lo < r <= hi and x in pair else x for r, x in enumerate(w))


def escapes(w, blocked):
    for d in (1, 2, 3):
        turns = [i for i in range(9) if w[i] ^ w[(i+1) % 9] != d]
        for i in turns:
            if all(any(v not in blocked for v in replies(w, i, j, d)) for j in turns if j != i):
                return True
    return False


def main():
    words = {(0, 1) + rest for rest in product(range(4), repeat=7)
             if proper((0, 1) + rest)}
    shapes = set(map(name, words))
    blocked = {w for w in shapes if not fills(w)}
    sizes = [len(blocked)]
    while blocked:
        smaller = {w for w in blocked if not escapes(w, blocked)}
        if smaller == blocked:
            raise ValueError(f"stationary at {len(blocked)}")
        blocked = smaller
        sizes.append(len(blocked))
    if len(shapes) != 820 or sizes != [563, 461, 385, 317, 235, 110, 3, 0]:
        raise ValueError((len(shapes), sizes))
    print(len(shapes), "proper words up to colour permutations")
    print("unfilled after each round, starting at zero", *sizes)


if __name__ == "__main__":
    main()
