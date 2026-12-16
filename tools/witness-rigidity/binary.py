"""An explicit minimum-support instance for biased weighted counting.

A parity is a mask of message coordinates. The first r outputs are
the r message bits, so both a pivot and the zero witness are known.
The physical order differs from Lean's sum-type order by a permutation.
The decoder uses just sizes, weights and one exact Bernoulli probability.
"""
from dataclasses import dataclass
from fractions import Fraction
from math import gcd


@dataclass(frozen=True)
class Code:
    r: int
    masks: tuple[int, ...]

    @property
    def n(self):
        return len(self.masks)

    @property
    def degree(self):
        return self.n-self.r

    def encode(self, message):
        if not 0 <= message < (1 << self.r):
            raise ValueError("message outside the cube")
        return sum(((message & mask).bit_count() & 1) << j
                   for j, mask in enumerate(self.masks))

    def accepts(self, word):
        return word == self.encode(word & ((1 << self.r)-1))


def repetitions(m):
    return m//2+1


def physical(m, e):
    return 2*m+1+2*repetitions(m)*(2+3*e)


def build(m, edges):
    """Vertices 0 through m-1. Edges may be listed in either order."""
    if m < 0:
        raise ValueError("negative vertex count")
    switch = 1 << m
    partners = [switch | 1 << i for i in range(m)]
    tests = [switch, switch]
    for i, j in edges:
        if i == j or not (0 <= i < m and 0 <= j < m):
            raise ValueError("invalid edge")
        tests.extend((partners[i], partners[j], (1 << i) | (1 << j)))
    tests *= repetitions(m)
    r = m+1+len(tests)
    path_end = [mask | 1 << (m+1+i) for i, mask in enumerate(tests)]
    return Code(r, tuple(1 << i for i in range(r)) + tuple(partners+path_end))


def recover(m, e, a, b, probability):
    """Read #independent sets. P(1) = b/(a+b), all bits independent."""
    if min(a, b) <= 0 or a == b or gcd(a, b) != 1:
        raise ValueError("require distinct, positive, coprime weights")
    if not isinstance(probability, Fraction) or not 0 <= probability <= 1:
        raise ValueError("expected an exact rational probability")
    k = repetitions(m)
    same, diff = a*a+b*b, 2*a*b
    radix = same if same % 2 else same//2
    modulus = radix**(2*k)
    weight = probability * (a+b)**physical(m, e)
    if weight.denominator != 1:
        raise ValueError("nonintegral scaled answer")
    y, rem = divmod(weight.numerator, same**(e*k))
    if rem:
        raise ValueError("unexpected common factor")
    c = b * pow(a*b, m, modulus) * pow(diff, 2*(e+1)*k, modulus)
    return (y * pow(c, -1, modulus)) % modulus
