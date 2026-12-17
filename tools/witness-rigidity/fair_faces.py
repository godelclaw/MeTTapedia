"""Smallest fair face on which counting extensions biases an answer.

Inputs are full tables on n bits in binary mask order. All counts must
be positive. Returns None if every independent prior is safe. Worst-case
time O(n^2 2^n) and space O(2^n), counting a mask operation as one step.
"""
from collections import deque
from fractions import Fraction
from typing import NamedTuple


class Face(NamedTuple):
    ones: int
    free: int

    def worlds(self):
        z = self.free
        while True:
            yield self.ones | z
            if z == 0:
                return
            z = (z-1) & self.free

    def frequencies(self, answer, counts):
        words = tuple(self.worlds())
        return (Fraction(sum(answer[x] for x in words), len(words)),
                Fraction(sum(answer[x]*counts[x] for x in words),
                         sum(counts[x] for x in words)))


def smallest(answer, counts):
    """Minimize the number of unpinned bits by a multi-source cube search."""
    size = len(answer)
    if not size or size & (size-1) or size != len(counts):
        raise ValueError("two tables of the same power-of-two size required")
    if any(v not in (0, 1) for v in answer):
        raise ValueError("expected a Boolean query")
    if any(not isinstance(c, int) or c <= 0 for c in counts):
        raise ValueError("expected positive integer counts")
    bits = tuple(1 << i for i in range(size.bit_length()-1))
    best = None
    for bit in bits:
        # Project each parallel edge to the endpoint having a zero at bit.
        todo = deque(x for x in range(size)
                     if not x & bit and answer[x] != answer[x | bit])
        origin = {x: x for x in todo}
        while todo:
            x = todo.popleft()
            y = origin[x]
            free = bit | (x ^ y)
            if best and free.bit_count() >= best.free.bit_count():
                break
            if counts[x] != counts[x | bit]:
                best = Face(x & y, free)
                if free == bit:
                    return best
                break
            for other in bits:
                if bit != other and x ^ other not in origin:
                    origin[x ^ other] = y
                    todo.append(x ^ other)
    return best


def interior(face, answer, counts):
    """Replace pins by finite integer odds. Return exact probabilities.

    Conditional on matching the pins, the two frequencies are exactly
    those of the face. The mass of a pin error tends to zero under
    both measures, so doubling eventually preserves the gap's sign.
    """
    left, right = face.frequencies(answer, counts)
    if left == right:
        raise ValueError("the supplied face exhibits no change")
    fixed = (len(answer)-1) ^ face.free
    value = 2
    while True:
        w = [value ** ((~(x ^ face.ones) & fixed).bit_count()) for x in range(len(answer))]
        v = [a*b for a, b in zip(w, counts, strict=True)]
        a = Fraction(sum(x*y for x, y in zip(w, answer, strict=True)), sum(w))
        b = Fraction(sum(x*y for x, y in zip(v, answer, strict=True)), sum(v))
        if (b-a)*(right-left) > 0:
            return value, a, b
        value *= 2
