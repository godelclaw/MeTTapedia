"""Signed cycle controls with three groups sharing the same point labels."""
from itertools import permutations, product


def sign(x):
    return (x > 0) - (x < 0)


def cycles(letters):
    for i, x in enumerate(letters):
        for k in range(len(letters)-i):
            for tail in permutations(letters[i+1:], k):
                yield (x,)+tail


def main():
    pts = range(3)
    letters = list(product(pts, repeat=2))
    n = len(letters)
    cap = 2*32**3
    scale = n*cap+1

    def swap(g, i, j):
        # The two groups with indices i and j have opposite skews on {i,j}.
        return g == max(i, j)

    def good(g, i, j):
        return i == j or g == min(i, j)

    def skew(x, y):
        g, i = x
        h, j = y
        if g != h or i == j:
            return 0
        e = 3*min(i, j)+max(i, j)
        return sign(j-i)*(1-2*swap(g, i, j))*2**e

    cross = n*(2+scale*sum(abs(skew(x, y)) for x in letters for y in letters))+cap

    def charge(d, x, y):
        g, i = x
        h, j = y
        if x == y:
            return 0
        if g != h:
            return -cross
        return (2 if good(g, i, j) else -d) + scale*skew(x, y)

    table = {(x, y): (charge(1, x, y), charge(cap, x, y))
             for x, y in product(letters, repeat=2)}
    assert all(sign(p) == sign(q) for p, q in table.values())
    counts = [0]*3
    for v in cycles(letters):
        edges = zip(v, v[1:]+v[:1])
        p, q = map(sum, zip(*(table[e] for e in edges)))
        assert sign(p) == sign(q)
        counts[sign(p)+1] += 1
    print("Negative, zero, positive", counts)
    for i, j in permutations(pts, 2):
        a, b = table[(i, i), (i, j)]
        u, v = table[(j, i), (j, j)]
        assert a+u == 1 and b+v == 2-cap
    print("All ordered pairs cancel skew between the partnered groups")
    # Removing the distinctness of the exponents can make a triangle switch.
    for d, wanted in [(1, 1), (cap, -1)]:
        assert sign((2+scale)+(2+scale)+(-d-2*scale)) == wanted


if __name__ == "__main__":
    main()
