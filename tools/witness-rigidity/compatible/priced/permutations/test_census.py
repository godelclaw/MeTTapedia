"""Direct checks of earlier examples and of incomplete observation rules."""

from census import orbits, verify
from layers import ALL, EVEN, ODD, det, layers, normalized


def check(lookup, case):
    labels = case.split()
    s, k, unique = verify(labels)
    value = lookup[s]
    print(f"{value:04x}", k, bool(unique), det(s))
    return value, k, unique


def main():
    if not __debug__:
        raise SystemExit("Enable assertions for the tests")
    lookup, counts = orbits()
    assert sum(n for s, n in counts.items() if abs(det(s)) == 8) == 21504
    assert sum(abs(det(s)) == 8 for s in counts) == 19
    assert len(layers(False)) == 18159

    # ChihweiLHBird on the minimum, then the two examples from Misha-QED.
    assert check(
        lookup,
        "1234 1234 1243 2134 1234 1324 1243 1324 "
        "1342 1243 1342 2143 1432 1423 1432 1423",
    ) == (0x136D, 8, 0)
    assert check(
        lookup,
        "1234 3214 1234 2314 2134 1234 3124 1324 "
        "2134 3214 2134 2314 2134 1234 3142 1342",
    ) == (0x136D, 8, 0)
    assert check(
        lookup,
        "3214 2134 1234 2314 3241 4231 2431 2341 "
        "3412 1423 1432 1342 3142 4132 1423 4312",
    ) == (0x16AC, 15, 1)

    # The same normalized sign template can be feasible or impossible.
    i, j = 0x5803, 0x5803 ^ 15
    assert lookup[i] == 0x016A and lookup[j] == 0x0136
    assert normalized(i) == normalized(j)
    print(f"row switch {i:04x} to {j:04x}, orbits {lookup[i]:04x} to {lookup[j]:04x}")

    # Separate marginals can balance without a common coupling.
    def marg(m):
        return sorted((m & t).bit_count() for t in EVEN) == sorted(
            (m & t).bit_count() for t in ODD
        )

    def joint(a, b):
        def counts(ts):
            return sorted(((a & t).bit_count(), (b & t).bit_count()) for t in ts)

        return counts(EVEN) == counts(ODD)

    a, b = 1 | (1 << 5), (1 << 10) | (1 << 15)
    assert marg(a) and marg(b) and not joint(a, b)
    # Complementing preserves all zero comparisons but changes disjointness.
    assert joint(a, ALL ^ a) and a & (ALL ^ a) == 0 and a & a


if __name__ == "__main__":
    main()
