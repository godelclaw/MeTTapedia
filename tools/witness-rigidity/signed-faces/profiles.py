"""Audit the six-site width hypotheses against a fresh catalogue.cpp output.

The enumeration is a separate premise. No assumption about a *unique*
admissible shift is needed for rows containing the constant word.
"""
from collections import Counter
from pathlib import Path
import sys

from pairs import action, solve, symbol


def orbit(words, generators):
    seen = {words}
    todo = [words]
    while todo:
        current = todo.pop()
        for perm in generators:
            image = tuple(sorted(perm[w] for w in current))
            if image not in seen:
                seen.add(image)
                todo.append(image)
    return seen


def audit(catalogue, reps):
    rows = {tuple(map(int, line.split())) for line in catalogue}
    assert len(rows) == 600240 and all(len(r) == 23 for r in rows)
    # The generators must fix the constant word and preserve each width.
    width = [sum(symbol(w, j) != 0 for j in range(6)) for w in range(729)]
    generators = [p for p, _ in action()]
    for p in generators:
        assert sorted(p) == list(range(729))
        assert all(width[w] == width[p[w]] for w in range(729))
    types = Counter()
    zero, second = [], []
    for line_no, line in enumerate(reps, 1):
        shift, *pairs = map(int, line.split())
        words = tuple(pairs[::2])
        assert len(pairs) == 46 and words in rows
        assert words == tuple(sorted(set(words))) and 0 <= words[0] <= words[-1] < 729
        # Exact rational elimination also determines whether shift zero is possible.
        c, coeffs = solve(words)
        assert shift == (c or 0) and all(16*a == v for (a, _), v in zip(coeffs, pairs[1::2]))
        if c is None:
            assert 0 in words
            zero.append(line_no)
        else:
            assert c != 0
        counts = Counter(width[w] for w in words)
        assert counts[4] == counts[5] == 0
        profile = counts[6], counts[3]
        assert profile in ((8, 8), (16, 0))
        if profile == (16, 0):
            second.append(line_no)
        expanded = orbit(words, generators)
        assert expanded <= rows
        rows.difference_update(expanded)
        types[profile, 'all' if c is None else abs(c)] += len(expanded)
    assert not rows
    print('All shifts, including zero:', zero)
    print('Width (16,0):', second)
    print('Labelled support counts by (width profile, absolute shift)')
    for key, value in types.items():
        print(key, value)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions must be enabled')
    with open(sys.argv[1]) as catalogue, Path(__file__).with_name('orbits.txt').open() as reps:
        audit(catalogue, reps)
