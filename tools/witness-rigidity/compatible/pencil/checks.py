"""Direct tests of affine kernel support and the sign collision bound over F_3."""

from collections import Counter
from itertools import product


def words(n):
    return tuple(product(range(3), repeat=n))


def add(x, y):
    return tuple((a + b) % 3 for a, b in zip(x, y))


def distributions(n):
    all_words = words(n)
    signs = tuple(x for x in all_words if 0 not in x)
    zero = (0,) * n
    profiles = Counter()
    for coeffs in product(range(3), repeat=n**3):
        def pencil(t, y):
            return tuple((y[i] + sum(t[k] * y[j] * coeffs[(i*n + j)*n + k]
                                    for j in range(n) for k in range(n))) % 3
                         for i in range(n))

        if any(pencil(t, y) == zero
               for t in all_words for y in all_words
               if any(a == 0 and b != 0 for a, b in zip(t, y))):
            continue
        images = [Counter(pencil(t, y) for y in all_words) for t in signs]
        # All constant offsets are allowed. Identify translations yielding
        # the same coset and normalize the first offset to zero.
        options = [{frozenset(add(z, x) for x in img) for z in all_words}
                   for img in images[1:]]
        least = len(all_words)
        most = 0
        for row in product([frozenset(images[0])], *options):
            dist = Counter()
            for coset in row:
                dist.update({x: len(all_words) // len(coset) for x in coset})
            least = min(least, len(dist))
            most = max(most, sum(v*v for v in dist.values()))
        assert least >= 2**n and most <= 18**n
        profiles[least, most, max(map(len, images))] += 1
    return profiles


def controls():
    signs = (1, 2)
    # A(0) injective alone does not force the conclusion.
    # Each sign selects one of two complementary three-dimensional spaces.
    def weak(t, y):
        return tuple(v * (1 + t[0] * (1 if i < 3 else -1)) % 3
                     for i, v in enumerate(y))
    assert weak((1, 0, 0, 0, 0, 0), (0, 0, 0, 1, 0, 0)) == (0,) * 6
    assert len({weak(t, y) for t in product(signs, repeat=6)
                for y in words(6)}) == 53 < 2**6
    # Without the affine hypothesis a supported family can vanish on the signs.
    assert all((1-t*t)*y % 3 == 0 for t in signs for y in range(3))
    # A single quadratic mark separates but uniform sign energy exceeds 18.
    mark = lambda t, y: (y*y - t*t) % 3
    assert all((mark(t, y) == 1) == (t == 0 and y != 0) for t, y in words(2))
    hits = Counter(mark(t, y) for t in signs for y in range(3))
    assert sum(v*v for v in hits.values()) == 20


if __name__ == "__main__":
    controls()
    for n in (1, 2):
        ps = distributions(n)
        print(n, sum(ps.values()), "supported", sorted(ps.items()))
