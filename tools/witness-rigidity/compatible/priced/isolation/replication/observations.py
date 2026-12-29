"""Exhaust fixed-support profiles, alias transport, and short separating suffixes."""
from collections import Counter
from itertools import product


def profiles(n, top):
    return product(range(top + 1), repeat=n)


def word(v):
    return tuple(i for i, count in enumerate(v) for _ in range(count))


def above(row, r=1):
    return {i for i, count in Counter(row).items() if count > r}


def contexts():
    checked = witnesses = 0
    for r in range(5):
        suffixes = [()] + [(i,)*k for i in range(3) for k in range(1, r+2)]
        known = {}
        for v in profiles(3, r+3):
            capped = tuple(min(a, r+1) for a in v)
            row = word(v)
            answers = tuple(len(above(row+w, r)) for w in suffixes)
            assert known.setdefault(answers, capped) == capped
            checked += 1
        assert len(known) == (r+2)**3
        # If suffixes are shorter, the zero and singleton profiles may agree.
        if r:
            assert all(len(above(w, r)) == len(above((0,)+w, r))
                       for w in suffixes if len(w) < r)
            assert above((0,)*r, r) != above((0,)*(r+1), r)
            witnesses += 1
    print("Capped count checks, insufficient suffix-length examples", checked, witnesses)


def image(taps, sites):
    return {taps[i] for i in sites if taps[i] is not None}


def project(taps, row):
    return tuple(taps[i] for i in row if taps[i] is not None)


def budget():
    checked = combined = overlap = 0
    for taps in product((None, 0, 1, 2), repeat=4):
        maxima = Counter()
        for v in profiles(4, 3):
            row = word(v)
            used = set(row)
            target = above(project(taps, row))
            aliases = above(project(taps, used))
            surviving = image(taps, above(row))
            assert target == aliases | surviving
            overlap += bool(aliases & surviving)
            for r in range(len(above(row)), 5):
                key = frozenset(used), r
                maxima[key] = max(maxima[key], len(target))
            checked += 1
        for mask in profiles(4, 1):
            used = set(word(mask))
            aliases = above(project(taps, used))
            for r in range(5):
                expected = min(len(image(taps, used)), len(aliases)+r)
                assert maxima[frozenset(used), r] == expected
                combined += 1
    print("Word projections, exact maxima, overlapping charges", checked, combined, overlap)


def composition():
    pairs = 0
    for p in product((None, 0, 1), repeat=3):
        for q in product((None, 0, 1, 2), repeat=3):
            for mask in profiles(3, 1):
                mid = project(q, word(mask))
                target = above(project(p, mid))
                assert target == image(p, above(mid)) | above(project(p, set(mid)))
                pairs += 1
    print("Two-stage projection checks", pairs)


if __name__ == "__main__":
    contexts()
    budget()
    composition()
