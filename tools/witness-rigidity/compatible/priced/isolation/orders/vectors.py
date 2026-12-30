"""An exact check in Z[r] with r squared equal to 1-r, plus a direct search."""
from itertools import product, permutations
from pentagons import price, letters, A


def mul(x, y):
    a, b = x
    c, d = y
    return a*c+b*d, a*d+b*c-b*d


def dot(x, y):
    # The common coordinate contributes 25r after scaling by five.
    products = [(0, 25)] + [mul(a, b) for a, b in zip(x, y)]
    return tuple(map(sum, zip(*products)))


def vector(x):
    side, i = divmod(x, 5)
    v = [(4, -2), (-1, -2), (-1, 3), (-1, 3), (-1, -2)]
    j = (1+side)*i
    return [v[(k-j) % 5] for k in range(5)]


def optimum(d, n):
    words = list(product(letters, repeat=n))
    neighbors = [0]*len(words)
    for i, j in permutations(range(len(words)), 2):
        x, y = words[i], words[j]
        if all(sum(price(d, a, b) for a, b in zip(u, v)) > 0
               for u, v in [(x, y), (y, x)]):
            neighbors[i] |= 1 << j

    def largest(candidates):
        best = 0
        while candidates.bit_count() > best:
            bit = candidates & -candidates
            candidates ^= bit
            best = max(best, 1 + largest(candidates & neighbors[bit.bit_length()-1]))
        return best
    return largest((1 << len(words))-1)


def main():
    positive = 0
    for i in letters:
        assert dot(vector(i), vector(i)) == mul((0, 25), (1, 2)) == (50, -25)
        for j in letters:
            if price(1, i, j)+price(1, j, i) > 0:
                assert dot(vector(i), vector(j)) == (0, 0)
                positive += 1
    print(positive, "orthogonality checks")
    for d in [1, A]:
        print("Penalty", d, "packing numbers", [optimum(d, n) for n in [1, 2]])


if __name__ == "__main__":
    main()
