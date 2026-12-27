"""Direct tests of shared NOT gates, chain packings and repeated reads."""

from collections import Counter
from itertools import combinations, combinations_with_replacement, permutations, product
from math import comb


def weight_bound(m, phases):
    return sum(min(phases, comb(m, j)) for j in range(m + 1))


def chains(m):
    # Every inclusion chain can be completed to a maximal one.
    for p in permutations(range(m)):
        yield tuple(sum(1 << x for x in p[:j]) for j in range(m + 1))


def pack():
    count = 0
    tests = 0
    for m in range(7):
        words = [sum(1 << v for v in c) for c in chains(m)]
        for h in range(1, (comb(m, m // 2) if m <= 4 else 2) + 1):
            best = 0
            for pieces in combinations(words, h):
                count += 1
                bits = 0
                for cover in pieces:
                    bits |= cover
                best = max(best, bits.bit_count())
            assert best == weight_bound(m, h)
            tests += 1
    print("lattices and chain counts", tests, "packings", count)


def gate_controls():
    # A truth table is a byte. A vector output is an ordered pair of bytes.
    edges = [(s, t) for s in range(8) for t in range(8) if s & t == s]

    def increasing(f, gate):
        # Both endpoints have the same value of the shared negated signal,
        # or inclusion already fails on that signal.
        return all(
            not (f >> s & 1) or f >> t & 1 or ((gate >> s ^ gate >> t) & 1)
            for s, t in edges
        )

    def works(a, b):
        seen = {}
        for s in range(8):
            reply = (a >> s & 1, b >> s & 1)
            legal = s or 8
            seen[reply] = seen.get(reply, 15) & legal
        return all(seen.values())

    mono = [v for v in range(256) if increasing(v, 0)]
    assert len(mono) == 20
    assert not any(works(a, b) for a, b in product(mono, repeat=2))
    strategies = set()
    for gate in mono:
        after = [v for v in range(256) if increasing(v, gate)]
        strategies.update(product(after, repeat=2))
    successes = sum(works(a, b) for a, b in strategies)
    assert successes > 0
    print(
        "three candidates, two bits",
        len(strategies),
        "vectors with one NOT,",
        successes,
        "successful",
    )

    # Six consecutive priority levels in two increasing runs.
    code = [0, 1, 3, 7, 2, 6]
    for s, t in product(range(32), repeat=2):
        if s & t != s:
            continue
        i, j = s.bit_length(), t.bit_length()
        assert i <= j
        if (i >= 4) == (j >= 4):
            assert code[i] & code[j] == code[i]
        decoded = code.index(code[i])
        assert (decoded == 0 and s == 0) or (decoded > 0 and s >> (decoded - 1) & 1)
    assert len(set(code)) == weight_bound(3, 2) == 6

    # Charging a separate negation at each output is a weaker restriction.
    gray = [0, 1, 3, 2, 6, 4, 5, 7]
    assert len(set(gray)) == 8
    drops = [a & ~b for a, b in zip(gray, gray[1:])]
    assert all(sum((x >> i) & 1 for x in drops) <= 1 for i in range(3))
    assert sum(bool(x) for x in drops) == 2


def two_rounds():
    # Two independent batches on comparable inputs. At most one NOT in total.
    # Enumerate maximal chain unions in round one, and again separately
    # inside each visible fibre. Each ordered reply pair is counted once.
    plain = tuple(sum(1 << i for i in c) for c in chains(2))
    shared = tuple(a | b for a, b in combinations_with_replacement(plain, 2))
    for first, second in [(plain, shared), (shared, plain)]:
        counts = Counter()
        for mask in first:
            rows = [i for i in range(4) if (mask >> i) & 1]
            for labels in product(second, repeat=len(rows)):
                result = sum(y << (4 * i) for i, y in zip(rows, labels))
                counts[result.bit_count()] += 1
        assert max(counts) == 12
        print("two fresh batches", sorted(counts.items()))


if __name__ == "__main__":
    pack()
    gate_controls()
    two_rounds()
