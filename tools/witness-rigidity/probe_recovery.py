"""Recover a signed ternary polynomial and compile exact support counts.

Supply n, a maximum-degree monomial mask D, its nonzero coefficient
and a function from masks to coefficients mod 3. Promise: the degree
is d=|D| and the weight is strictly below (2-2**(-radius))*2**(n-d).
The default recover() uses radius two and also compiles support counts.
The code assumes this promise. It does not certify black-box inputs.
"""
from dataclasses import dataclass
from itertools import combinations

from affine_inference import compile_support
from quadratic import Quadratic


@dataclass(frozen=True)
class Recovery:
    inputs: tuple
    rest: tuple
    q: Quadratic
    outputs: tuple
    program: object

    def value(self, mask):
        bits = tuple(mask >> i & 1 for i in self.inputs)
        for i, (b, d) in zip(self.rest, self.outputs):
            if (mask >> i & 1) != (b+sum(a*x for a, x in zip(d, bits))) % 3:
                return 0
        return self.q.evaluate(bits)*(-1)**(mask.bit_count()+sum(bits)) % 3

    def partition(self, weights):
        order = self.inputs+self.rest
        if len(order) != len(weights):
            raise ValueError("one weight pair per physical bit required")
        return self.program.partition([weights[i] for i in order])


def extend(rows, row, radius=2):
    """Update a reduced basis of the residual rows. Rank is at most the radius."""
    def eliminate(v, j, u):
        return [(x-v[j]*a) % 3 for x, a in zip(v, u)] if v[j] else v

    for j, u in rows.items():
        row = eliminate(row, j, u)
    j = next((i for i, a in enumerate(row) if a), None)
    if j is None:
        return
    if len(rows) >= radius:
        raise ValueError("affine dimension exceeds the promise")
    row = [a*row[j] % 3 for a in row]
    for k, v in rows.items():
        rows[k] = eliminate(v, j, row)
    rows[j] = row


@dataclass(frozen=True)
class AffineHull:
    inputs: tuple
    rest: tuple
    outputs: tuple
    extra: int

    def contains(self, mask):
        bits = tuple(mask >> i & 1 for i in self.inputs)
        return all((mask >> i & 1) == (b+sum(a*x for a, x in zip(d, bits))) % 3
                   for i, (b, d) in zip(self.rest, self.outputs))


@dataclass(frozen=True)
class Signed:
    hull: AffineHull
    terms: tuple

    def value(self, mask):
        if not self.hull.contains(mask):
            return 0
        neg = sum(mask >> i & 1 for i in self.hull.rest) % 2
        q = sum(c for t, c in self.terms if mask & t == t)
        return (-q if neg else q) % 3


def _basis(n, top, lead, read, radius):
    if radius < 2:
        raise ValueError("radius must be at least two")
    if not 0 <= top < 1 << n or not lead % 3:
        raise ValueError("invalid leading monomial")
    all_bits = (1 << n)-1
    y = all_bits ^ top
    free = tuple(i for i in range(n) if y >> i & 1)
    sites = tuple(i for i in range(n) if top >> i & 1)
    m = len(free)
    cache = {y: lead*(-1)**len(sites) % 3}

    def face(t):
        if t.bit_count() < m:
            return 0
        if t not in cache:
            mask = all_bits ^ t
            cache[t] = read(mask)*(-1)**mask.bit_count() % 3
        return cache[t]

    # Eliminate the constant and m pivot columns on rows Y and Y-i.
    # Since p is nonzero, its multiplicative inverse is p.
    p = face(y)
    offset = [(1-p*face(y | 1 << a)) % 3 for a in sites]
    slope = [[p*face((y ^ 1 << i) | 1 << a) % 3 for a in sites] for i in free]
    rows = {}
    # The long rows have m-1 fixed bits. Only rows with at most
    # one outside site also need m fixed bits.
    for size in range(1, min(m, radius)+1):
        for omit in combinations(range(m), size):
            u = y ^ sum(1 << free[k] for k in omit)
            for added in combinations(sites, max(size-1, 1)):
                t = u | sum(1 << i for i in added)
                b = face(t)
                row = [b*(1-offset[j])-face(t | 1 << i) for j, i in enumerate(sites)]
                for k in omit:
                    v = b-face(t | 1 << free[k])
                    if v:
                        row = [x-v*s for x, s in zip(row, slope[k])]
                extend(rows, [x % 3 for x in row], radius)

    inputs = free+tuple(sites[j] for j in rows)
    rest, outputs = [], []
    for j, a in enumerate(sites):
        if j in rows:
            continue

        def adjust(v):
            return (v[j]-sum(v[k]*r[j] for k, r in rows.items())) % 3

        rest.append(a)
        outputs.append((adjust(offset), tuple(map(adjust, slope))+tuple(r[j] for r in rows.values())))

    return AffineHull(inputs, tuple(rest), tuple(outputs), len(rows)), face


def affine_hull(n, top, lead, read, radius):
    """Use exactly the least fixed query set for the affine equations."""
    return _basis(n, top, lead, read, radius)[0]


def recover_signed(n, top, lead, read, radius):
    """Take a second batch on the chosen projection for direct evaluation.

    The additional coefficients can be below the two highest layers.
    The two-layer uniqueness theorem is independent of this decoder.
    """
    hull, face = _basis(n, top, lead, read, radius)
    s = sum(1 << i for i in hull.inputs)
    terms = []
    for k in range(hull.extra+1):
        for sites in combinations(hull.inputs, k):
            t = sum(1 << i for i in sites)
            c = (-1)**k*face(s ^ t) % 3
            if c:
                terms.append((t, c))
    return Signed(hull, tuple(terms))


def recover(n, top, lead, read):
    hull, face = _basis(n, top, lead, read, 2)
    inputs, rest, outputs = hull.inputs, hull.rest, hull.outputs
    # Parity-adjust the projection. Only the constant may be missing.
    s = sum(1 << i for i in inputs)
    linear = tuple(-face(s ^ 1 << i) % 3 for i in inputs)
    pairs = tuple(tuple(face(s ^ 1 << i ^ 1 << j) for j in inputs[k+1:])
                  for k, i in enumerate(inputs))
    if hull.extra < 2:
        c = face(s)
    else:
        # A constant shift permutes the final answers, preserving width.
        hist = Quadratic(0, linear, pairs).compile(limit=6561).partition([(1, 1)]*len(inputs))
        t = max(range(3), key=hist.__getitem__)
        if 16*hist[t] <= 9*(1 << len(inputs)):
            raise ValueError("no sufficiently sparse constant shift")
        c = -t % 3
    q = Quadratic(c, linear, pairs)
    return Recovery(inputs, rest, q, outputs, compile_support(q, outputs))
