"""Exhaustive integer comparison on three letters. No LP solver required."""

from itertools import permutations, product


edges = list(permutations(range(3), 2))


def dot(a, b):
    return sum(u*v for u, v in zip(a, b))


def balanced(limit):
    for w in product(range(limit+1), repeat=len(edges)):
        if not 0 < sum(w) <= limit:
            continue
        if all(sum(n*((i == z) - (j == z)) for n, (i, j) in zip(w, edges)) == 0
               for z in range(3)):
            yield w


def proof(c, p, totals, values):
    # Choose the slope as a numerator and a positive denominator.
    a, b = 0, 1
    for v, w in zip(totals, values):
        if v > 0 and b*w > a*v:
            a, b = w, v
    # Compute potentials by simultaneous relaxation, starting all at zero.
    gain = [b*y-a*x for x, y in zip(c, p)]
    f = [0]*3
    for _ in range(2):
        old = f.copy()
        for (i, j), g in zip(edges, gain):
            f[j] = max(f[j], old[i]+g)
    return all(f[i]+g <= f[j] for (i, j), g in zip(edges, gain))


def check():
    words = sorted(balanced(8), key=sum)
    cycles = [w for w in words if sum(w) <= 3]
    assert len(cycles) == 5
    prices = list(product((-1, 0, 1), repeat=6))
    sums = {v: [dot(v, w) for w in cycles] for v in prices}
    mask = {v: sum(1 << i for i, w in enumerate(words) if dot(v, w) <= 0) for v in prices}
    passed = 0
    lengths = [0]*9
    for c, p in product(prices, repeat=2):
        lost = mask[c] & ~mask[p]
        assert proof(c, p, sums[c], sums[p]) == (not lost)
        if not lost:
            passed += 1
            continue
        first = (lost & -lost).bit_length() - 1
        length = sum(words[first])
        lengths[length] += 1
        assert any(
            x > 0 > y and -y*u + x*v > 0
            for x, u in zip(sums[c], sums[p])
            for y, v in zip(sums[c], sums[p])
        ) or any(x <= 0 < u for x, u in zip(sums[c], sums[p]))
    print(len(prices)**2, passed, lengths)

    # Positive costs of the same sign on every simple cycle need not be
    # proportional even on a complete relation.
    assert mask[(1,)*6] == 0
    assert all(dot((1, 2, 1, 1, 1, 1), w) > 0 for w in words)
    # Allowing real penalties makes short checks inconclusive. The two
    # directed two-cycles through 0 have multiplicities m,k. A failure
    # requires k > m and (u-1)k <= um.
    for u in (2, 3, 7, 17, 100):
        assert min(2*(m+k) for m in range(u+1) for k in range(u+1)
                   if k > m and (u-1)*k <= u*m) == 4*u-2


if __name__ == "__main__":
    check()
