"""Cross-check all four-query tables with two positive and two forbidden rows."""

from itertools import product


def subsets(s):
    t = s
    while t:
        yield t
        t = (t-1) & s
    yield 0


def singleton(x):
    return x.bit_count() == 1


def check(rows, s):
    hits = [x for x in rows[:2] if singleton(x & s)]
    bad = rows[2:]
    if not hits or any(singleton(x & s) for x in bad):
        return None
    comparisons = [x ^ z for x in hits for z in bad]
    by_pair = {t for t in subsets(s) if all(t & d for d in comparisons)}
    by_answer = {t for t in subsets(s)
                 if {x & t for x in hits}.isdisjoint(z & t for z in bad)}
    assert by_pair == by_answer and s in by_pair
    for t in by_pair:
        private = all(any(t & d == i for d in comparisons)
                      for i in [1, 2, 4, 8] if t & i)
        minimal = not any(u != t and u & t == u for u in by_pair)
        assert private == minimal
        if private:
            profiles = set()
            for i in [1, 2, 4, 8]:
                if t & i:
                    profile = tuple(bool(i & d) for d in comparisons)
                    assert any(profile) and profile not in profiles
                    profiles.add(profile)
    return min(map(int.bit_count, by_pair))


def main():
    counts = [0]*5
    for rows in product(range(16), repeat=4):
        for s in subsets(15):
            size = check(rows, s)
            if size is not None:
                counts[size] += 1
    print("65536 tables, 1048576 table-column pairs, minimum sizes 0..4", counts)

    # Keeping only the distinguishing bit reverses success.
    legal, forbidden = 1, 3
    assert singleton(legal) and not singleton(forbidden)
    assert check([legal, legal, forbidden, forbidden], 3) == 1
    assert not singleton(legal & 2) and singleton(forbidden & 2)

    # A sole constant legal profile says nothing about variation across the gap.
    assert legal & 1 == forbidden & 1
    assert (legal ^ forbidden) & 2

    # A four-element pool may need two tests while each positive alone needs one.
    rows = (1, 2, 0, 0)
    assert check(rows, 15) == 2
    assert all(check((x, x, 0, 0), 15) == 1 for x in rows[:2])


if __name__ == "__main__":
    main()
