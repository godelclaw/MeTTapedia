"""Enumerate all filters, then compare two independent minimum covers."""
from itertools import product


def coverage(words, masks, columns):
    classes = []
    for mask in masks:
        buckets = {}
        for j, y in enumerate(words):
            key = tuple(a for i, a in enumerate(y) if not (mask >> i & 1))
            buckets[key] = buckets.get(key, 0) | 1 << j
        classes.extend(buckets.values())

    def visible(f):
        ans = 0
        for c in classes:
            hit = c & f
            if hit.bit_count() == 1:
                ans |= hit
        return ans

    return [visible(f) for f in columns]


def minimum(all_words, options):
    cost = [0] + [all_words+1] * all_words
    for target in range(1, all_words+1):
        bit = target & -target
        cost[target] = min((1 + cost[target & ~c] for c in options if bit & c),
                           default=all_words+1)
    return cost[-1]


def inspect(q, n, masks):
    words = list(product(range(q), repeat=n))
    size = len(words)
    whole = (1 << size)-1
    outputs = coverage(words, masks, range(1 << size))
    support = [sum((v != 0) << i for i, v in enumerate(y)) for y in words]
    base = sum(any(not (s & mask) for mask in masks) for s in support)
    if base == 0:
        assert not any(outputs)
        return 0
    private = {f for f, hit in enumerate(outputs) if f == hit}
    feasible = max(map(int.bit_count, private))
    assert set(outputs) == private
    c = minimum(whole, set(outputs))
    # Verify a second way. Color by private sets, using only disjoint parts.
    dp = [0] + [size+1]*whole
    for target in range(1, whole+1):
        sub = target
        while sub:
            if sub in private:
                dp[target] = min(dp[target], 1+dp[target ^ sub])
            sub = (sub-1) & target
    assert dp[whole] == c
    assert c*base >= c*feasible >= size
    assert c <= ((size+feasible-1)//feasible) * ((size-1).bit_length()+1)
    assert c <= ((size+base-1)//base) * (n+1) * ((size-1).bit_length()+1)
    return c - ((size+feasible-1)//feasible)


def layers():
    tested = 0
    for q, n in [(2, 2), (2, 3), (2, 4), (3, 3), (3, 6), (4, 5)]:
        words = list(product(range(q), repeat=n))
        columns = [sum(1 << j for j, y in enumerate(words) if y.count(a) == k)
                   for a in range(q) for k in range(n+1)]
        for t in range(1, n+1):
            masks = [s for s in range(1 << n) if s.bit_count() == t]
            outputs = coverage(words, masks, columns)
            hit = 0
            for cover in outputs:
                hit |= cover
            if (t-1)*q < n:
                assert hit == (1 << len(words))-1
            tested += len(words)
    return tested


def check():
    gaps = []
    for n, q in [(0, 2), (1, 2), (2, 2), (3, 2), (2, 3)]:
        for i in range(1 << (1 << n)):
            masks = [s for s in range(1 << n) if i >> s & 1]
            gaps.append(inspect(q, n, masks))
    print("directions, strict rounding gaps, largest gap", len(gaps), sum(g > 0 for g in gaps), max(gaps))
    print("distance layer checks", layers())


if __name__ == "__main__":
    check()
