"""Compile a ternary quadratic into its distinct continuations.

The order is the coefficient order. The upper triangular entries in
pairs[i] multiply x_i by x_{i+1}, ..., x_{n-1}, in that order.
No truth table is needed. Weights can be integers, exact probabilities
or any objects supporting addition and multiplication with 0 and 1.
"""
from dataclasses import dataclass


@dataclass(frozen=True)
class Quadratic:
    constant: int
    slopes: tuple
    pairs: tuple

    def __post_init__(self):
        if len(self.pairs) != self.n or any(len(row) != self.n-i-1
                                            for i, row in enumerate(self.pairs)):
            raise ValueError("expected strict upper triangle")

    @property
    def n(self):
        return len(self.slopes)

    def evaluate(self, bits):
        if len(bits) != self.n:
            raise ValueError("wrong number of bits")
        return (self.constant + sum(b*(self.slopes[i]+sum(
            a*x for a, x in zip(self.pairs[i], bits[i+1:])))
            for i, b in enumerate(bits))) % 3

    def cross(self, i, j):
        if i == j:
            return 0
        if i > j:
            i, j = j, i
        return self.pairs[i][j-i-1] % 3

    def compile(self, limit=None):
        """Keep exactly the reachable offsets and remaining slopes."""
        keys = {(self.constant % 3, tuple(a % 3 for a in self.slopes)): 0}
        steps = []
        for row in self.pairs:
            states, edges = {}, []
            for c, slopes in keys:
                tail = slopes[1:]
                low = states.setdefault((c, tail), len(states))
                new = tuple((a+b) % 3 for a, b in zip(tail, row))
                high = states.setdefault(((c+slopes[0]) % 3, new), len(states))
                edges.append((low, high))
            if limit is not None and len(states) > limit:
                raise ValueError("continuation width exceeded")
            steps.append(tuple(edges))
            keys = states
        return Diagram(tuple(steps), tuple(c for c, _ in keys))


@dataclass(frozen=True)
class Diagram:
    steps: tuple
    values: tuple

    def widths(self):
        return tuple(map(len, self.steps)) + (len(self.values),)

    def partition(self, weights):
        """Masses of q=0, q=1 and q=2, with no division by the total."""
        if len(weights) != len(self.steps):
            raise ValueError("expected one pair of weights per bit")
        mass = [1]
        for (u, v), edges, size in zip(weights, self.steps, self.widths()[1:]):
            dest = [0]*size
            for w, (a, b) in zip(mass, edges):
                dest[a] += u*w
                dest[b] += v*w
            mass = dest
        out = [0]*3
        for t, w in zip(self.values, mass):
            out[t] = w
        return tuple(out)
