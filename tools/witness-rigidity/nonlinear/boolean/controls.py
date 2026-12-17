"""Direct checks of the Boolean and signed boundaries over the three-element field.

Independent of Lean and of the existing witness computation library.
Tables are listed by nonzero values before the parity change.
"""
from fractions import Fraction


def dimension(points, n):
    pivots = {}
    for x in points:
        row = [1] + [(x >> i) & 1 for i in range(n)]
        for i in range(n + 1):
            t = row[i]
            if t:
                if i not in pivots:
                    pivots[i] = [v*t % 3 for v in row]
                    break
                row = [(v-t*w) % 3 for v, w in zip(row, pivots[i])]
    return len(pivots)-1


def measure(n, values, show=True):
    assert values and all(0 <= x < (1 << n) and v in (1, 2)
                          for x, v in values.items())
    t = [values.get(x, 0) for x in range(1 << n)]
    for i in range(n):
        bit = 1 << i
        for x in range(1 << n):
            if x & bit:
                t[x] = (t[x] - t[x ^ bit]) % 3
    d = max(x.bit_count() for x, a in enumerate(t) if a)
    m = n-d
    r = dimension(values, n)-m
    w = Fraction(len(values), 1 << m)
    boolean = all(v == 1 for v in values.values())
    if show:
        print("indicator" if boolean else "signed", n, m, len(values), r, w)
    assert r >= 0
    if r >= 2:
        assert w >= 2-Fraction(2, 1 << r)
    if boolean and r >= 4:
        assert w > 2-Fraction(2, 1 << r)
    return r, w


def rectangle():
    # A hypothetical nonzero contraction. Test every dimension allowed
    # by the ambient rank and retain both branches of the cost bound.
    count = 0
    for s in range(3):
        for t in range(4):
            for c in range(1, s+1):
                for e in range(c):
                    for d in range(5):
                        h = d-c+e
                        if h < 0 or d+s < 4+c:
                            continue
                        for k in range(5-c):
                            l = 8-s-t-k
                            if not 0 <= l <= h:
                                continue
                            count += 1
                            # The side would cost strictly less than 8.
                            assert 4+2*s-c-e < 8
                            # If cancellation is impossible then the two
                            # dimensions must fit the last corner.
                            if k <= h:
                                assert min(3, d)+h+2*l+2*s+2*t > 14+c+e
    assert count
    print("rectangle profiles before the last two tests", count)


def controls():
    print("type n m weight extra ratio")
    # Endpoints at the first three positive ranks.
    six = (4, 11, 14, 23, 24, 30)
    assert measure(4, dict.fromkeys((0, 7, 11, 13, 14), 1)) == (1, Fraction(5, 4))
    assert measure(5, dict.fromkeys(six, 1)) == (2, Fraction(3, 2))
    assert measure(7, dict.fromkeys((127, 112, 76, 62, 61, 43, 23), 1)) == (3, Fraction(7, 4))
    for r in range(4, 10):
        threshold = 2-Fraction(2, 1 << r)
        sides = {x: 1 for x in range(1, 1 << r)}
        sides.update({x << r: 2 for x in range(1, 1 << r)})
        assert measure(2*r, sides) == (r, threshold)
        # Replacing all signs by +1 can raise the degree.
        assert measure(2*r, dict.fromkeys(sides, 1), False)[1] > threshold
        if r % 2 == 0:
            # Pick a residue by its exact multiplicity.
            counts = [sum(x.bit_count() % 3 == b for x in range(1 << r))
                      for b in range(3)]
            residue = counts.index(((1 << r)-1)//3)
            product = {x + (y << 5): 1 for x in six for y in range(1 << r)
                       if y.bit_count() % 3 == residue}
            assert measure(5+r, product) == (3, threshold)
    for m in range(3, 9):
        selector = {(x << 1) + 1: 1 for x in range(1 << m)}
        selector.update({x << (m+1): 1 for x in range(1 << m)})
        assert measure(2*m+1, selector) == (m+1, 2)


if __name__ == "__main__":
    rectangle()
    controls()
