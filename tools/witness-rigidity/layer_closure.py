"""Minimum-degree separators for arbitrary unions of Boolean layers.

One elimination per number of exchange pairs suffices for all targets
and degree bounds. All arithmetic is exact in the field of prime order p.
Run with n p followed by the layer weights, optionally --show TARGET.
"""

from argparse import ArgumentParser
from dataclasses import dataclass
from itertools import product
from math import comb, isqrt, prod


def split(n, p):
    """Count of ordinary bits held in each slot and number of high bits."""
    m = max(0, (n + 1) // p - 1)
    a = min(n, p - 1)
    return a, n - a - p*m, m


def slots(n, p):
    weight = 1
    while True:
        a, b, m = split(n, p)
        yield a, weight
        yield b, weight
        if not m:
            break
        n = m
        weight *= p


def project(bits, p):
    """A fixed surjection from bit tuples to the degree-preserving grid."""
    a, b, m = split(len(bits), p)
    r = sum(bits[:a])
    high = []
    for k in range(m):
        start = a + k*p
        carry, r = divmod(r + sum(bits[start:start+p]), p)
        high.append(carry)
    result = (r, sum(bits[a+p*m:]))
    return result + project(high, p) if m else result


def unproject(point, n, p):
    """Produce one bit tuple mapping to a specified grid point."""
    a, b, m = split(n, p)
    high = unproject(point[2:], m, p) if m else ()
    r, u = point[:2]
    bits = [0] * n
    bits[a+p*m:a+p*m+u] = [1] * u
    for k in reversed(range(m)):
        total = r + p * high[k]
        r = min(total, a)
        group = total - r
        start = a + k*p
        bits[start:start+group] = [1] * group
    bits[:r] = [1] * r
    return tuple(bits)


def pascal(x, t, p):
    return prod(comb(a, b) for a, b in zip(x, t, strict=True)) % p


@dataclass(frozen=True)
class Separator:
    """Product of coordinate differences times a grid polynomial."""

    p: int
    degree: int
    pairs: int
    example: tuple
    terms: tuple  # (coefficient, grid column)

    def evaluate(self, bits):
        if len(bits) != len(self.example) or any(t not in (0, 1) for t in bits):
            raise ValueError("Expected a Boolean assignment of the same length")
        m = 2 * self.pairs
        sign = prod(bits[i] - bits[i+1] for i in range(0, m, 2))
        if not sign:
            return 0
        y = project(bits[m:], self.p)
        return sign * sum(c * pascal(y, t, self.p) for c, t in self.terms) % self.p


class Echelon:
    """Reduced leading terms in order of increasing column cost."""

    def __init__(self, n, p):
        self.p = p
        shape = tuple(slots(n, p))

        def cost(y):
            return sum(u*w for u, (_, w) in zip(y, shape, strict=True))

        self.points = sorted(product(*(range(a+1) for a, _ in shape)), key=cost)
        self.weights = tuple(map(cost, self.points))
        self.index = {x: j for j, x in enumerate(self.points)}
        self.rows = {}

    def leading(self, x, insert=False):
        """Reduce one row, stopping at its first new pivot."""
        row = {self.index[t]: pascal(x, t, self.p)
               for t in product(*(range(a+1) for a in x))}
        while row:
            t = min(row)
            c = row[t]
            if t not in self.rows:
                if insert:
                    inv = pow(c, -1, self.p)
                    self.rows[t] = {i: inv * v % self.p for i, v in row.items()}
                return t
            for i, v in self.rows[t].items():
                a = (row.get(i, 0) - c*v) % self.p
                if a:
                    row[i] = a
                else:
                    row.pop(i, None)
        return None

    def separating_terms(self, t):
        """Set the new column to one and recover all required earlier pivots."""
        coeff = {t: 1}
        for j in sorted(self.rows, reverse=True):
            if j < t:
                c = -sum(v * coeff.get(i, 0) for i, v in self.rows[j].items()) % self.p
                if c:
                    coeff[j] = c
        return tuple((v, self.points[i]) for i, v in sorted(coeff.items()))


def separators(n, p, layers):
    """At index j return a minimum-degree separator, or None for j in layers."""
    if n < 0 or p < 2 or any(p % u == 0 for u in range(2, isqrt(p) + 1)):
        raise ValueError("n must be nonnegative and p prime")
    layers = set(layers)
    if any(i < 0 or i > n for i in layers):
        raise ValueError("Layer outside the cube")
    answers = [None] * (n + 1)
    for s in range(n//2 + 1):
        m = n - 2*s
        grid = Echelon(m, p)
        for x, w in zip(grid.points, grid.weights):
            if w+s in layers:
                grid.leading(x, insert=True)
        improvements = {}
        for x, w in zip(grid.points, grid.weights):
            j = w + s
            if j in layers:
                continue
            t = grid.leading(x)
            if t is None:
                continue
            d = s + grid.weights[t]
            if answers[j] is not None and answers[j].degree <= d:
                continue
            if j not in improvements or d < improvements[j][0]:
                improvements[j] = d, x, t
        for j, (d, x, t) in improvements.items():
            raw = (1, 0) * s + unproject(x, m, p)
            answers[j] = Separator(p, d, s, raw, grid.separating_terms(t))
    return tuple(answers)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int)
    parser.add_argument("p", type=int)
    parser.add_argument("layers", nargs="*", type=int)
    parser.add_argument("--show", type=int, help="print a separator at this weight")
    args = parser.parse_args()
    answers = separators(args.n, args.p, args.layers)
    print("minimum degrees", [a.degree if a else None for a in answers])
    if args.show is not None:
        if not 0 <= args.show <= args.n:
            parser.error("Target outside the cube")
        print(answers[args.show])


if __name__ == "__main__":
    main()
