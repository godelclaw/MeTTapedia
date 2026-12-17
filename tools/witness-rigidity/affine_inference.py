"""Exact support mass for a ternary quadratic with Boolean affine outputs.

Input bits are followed by output bits in the weight array. Each output
is (offset, coefficients). As in the structural theorem, the caller
promises that every output is Boolean at every nonzero of q.
"""
from dataclasses import dataclass
from itertools import product

from syndrome import add, basis, build


@dataclass(frozen=True)
class Direct:
    diagram: object
    wires: tuple

    def partition(self, weights):
        n = len(self.diagram.steps)
        if len(weights) != n+len(self.wires):
            raise ValueError("expected weights for inputs then outputs")
        pairs = list(weights[:n])
        offset = 1
        for (i, a, b), w in zip(self.wires, weights[n:]):
            if i is None:
                offset *= w[a]
            else:
                u, v = pairs[i]
                pairs[i] = u*w[a], v*w[b]
        _, left, right = self.diagram.partition(pairs)
        return offset*(left+right)


def top(q):
    for i, row in enumerate(q.pairs):
        for j, a in enumerate(row, start=i+1):
            if a % 3:
                return {i, j}
    for i, a in enumerate(q.slopes):
        if a % 3:
            return {i}
    return set()


def three_sums(q, outputs, reserve, b, d, sites):
    """Compute q by subtracting its value at a forced zero."""
    i = next((k for k in sites if k in reserve), None)
    if i is None:
        raise ValueError("non-Boolean output on a full projection")
    j = next(k for k in sites if k != i)
    pair = {i, j}
    columns = tuple((d[k] % 3, q.cross(i, k), q.cross(j, k))
                    if k not in pair else (0, 0, 0) for k in range(q.n))
    fixed = reserve | pair
    fixed |= basis(3, columns, set(range(q.n))-fixed)
    assert len(fixed) <= 6

    def accept(z, t):
        for k, bit in z.items():
            if bit:
                t = add(t, columns[k])
        a, u, v = t
        # Both completions have the same residual quadratic term.
        left = q.slopes[i]+u
        right = q.slopes[j]+v
        cross = q.cross(i, j)
        x, y = next((x, y) for x, y in product(range(2), repeat=2)
                    if (b+a+x*d[i]+y*d[j]) % 3 == 2)
        return ((z[i]-x)*left + (z[j]-y)*right + (z[i]*z[j]-x*y)*cross) % 3 != 0

    result = build(3, columns, fixed, accept, outputs, frozen=pair)
    assert len(result.branches) <= 1728
    return result


def compile_support(q, outputs=()):
    """The width ceiling is guaranteed when density is at most 7/16.

    With a genuinely multivariate Boolean affine output, or degree
    below two, no density bound is needed. Invalid inputs outside
    the promise are not necessarily detected.
    """
    outputs = tuple(outputs)
    if any(len(d) != q.n for _, d in outputs):
        raise ValueError("wrong number of affine coefficients")
    reserve = top(q)
    if not reserve and q.constant % 3 == 0:
        return Direct(q.compile(), ((None, 0, 0),)*len(outputs))
    wires = []
    for b, d in outputs:
        sites = [i for i, a in enumerate(d) if a % 3]
        if len(sites) >= 2:
            return three_sums(q, outputs, reserve, b, d, sites)
        if not sites:
            if b % 3 == 2:
                raise ValueError("non-Boolean constant")
            wires.append((None, b % 3, b % 3))
        else:
            i, = sites
            # The output promise excludes any illegal bit value
            # on a nonzero, so either placeholder is harmless there.
            a, z = b % 3, (b+d[i]) % 3
            wires.append((i, a if a != 2 else z, z if z != 2 else a))
    return Direct(q.compile(limit=6561), tuple(wires))
