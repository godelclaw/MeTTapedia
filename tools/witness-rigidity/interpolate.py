"""Local coefficient interpolation for the small-support promise.

Coordinates are zero-based. Assignments and squarefree monomials use integer
bit masks. The coefficient oracle receives a monomial mask and returns its
ordinary multilinear coefficient, in the prime field F_p.

The caller supplies a prime, a known nonzero degree-d monomial and the
promise of degree <= d and weight < 3*2^(n-d)/2. An optional seed replaces
the degree-(d-1) readings only for ternary Boolean indicators. The local
tests do not certify the promise on an untrusted black box.
"""
from dataclasses import dataclass

from witness import Code


def _bit(x, i):
    return (x >> i) & 1


def _sign(x):
    return (-1)**x.bit_count()


def _dot(row, indices, x):
    return sum(c for j, c in zip(indices, row) if _bit(x, j))


@dataclass(frozen=True)
class Chart:
    p: int
    pivot: tuple[int, ...]
    scalar: int
    slopes: tuple[tuple[int, ...], ...]
    offsets: tuple[int, ...]
    axis: int | None
    ratios: tuple[int, ...]
    anchored: bool

    def _mean(self, j, x):
        return (self.offsets[j] + _dot(self.slopes[j], self.pivot, x)) % self.p

    def value(self, x):
        """Recover the original function at a single input."""
        if not 0 <= x < (1 << len(self.slopes)):
            raise ValueError("Invalid input")
        correction = 0
        fraction = 1
        if self.axis is not None:
            i = self.axis
            mu = self._mean(i, x)
            correction = _bit(x, i) - mu
            fraction = mu if _bit(x, i) else 1-mu
        for j, c in enumerate(self.ratios):
            if (self._mean(j, x) + c*correction - _bit(x, j)) % self.p:
                return 0
        if self.anchored:
            return 1
        parity = _sign(x)*(-1)**sum(_bit(x, j) for j in self.pivot)
        return parity*self.scalar*fraction % self.p

    def affine_rows(self):
        """Rows in the independent coordinates (pivot, optional extra bit)."""
        for j, r in enumerate(self.ratios):
            if self.axis is None:
                yield self.offsets[j], self.slopes[j]
            else:
                i = self.axis
                v = tuple((a-r*b) % self.p for a, b in zip(self.slopes[j], self.slopes[i]))
                yield (self.offsets[j] - r*self.offsets[i]) % self.p, v + (r,)

    def ternary_code(self):
        """Compile a promised ternary Boolean chart to pins, literals and one check."""
        if self.p != 3:
            raise ValueError("Expected a ternary Boolean indicator")
        m = len(self.pivot)
        dimension = m + (self.axis is not None)
        patterns = {}
        for j in range(dimension):
            for b, unit in enumerate((1, 2)):
                row = (0,)*j + (unit,) + (0,)*(dimension-j-1)
                patterns[row] = (j, b)
        columns = (0,)*m
        extra = None
        if self.axis is not None:
            columns = self.slopes[self.axis] + (1, 1)
            extra = m+1
            for b, unit in enumerate((2, 1)):
                row = tuple(unit*c % 3 for c in columns[:-1])
                patterns[row] = (extra, b)
        wires = []
        target = 0
        for intercept, row in self.affine_rows():
            j, b = patterns.get(row, (None, intercept))
            if j == extra and j is not None:
                target = (intercept if b == 0 else 1-intercept) % 3
            elif (j is None and (any(row) or b not in (0, 1))) or b != intercept:
                raise ValueError("Unrecognized literal")
            wires.append((j, b))
        return Code(tuple(wires), columns, target)


def interpolate(n, p, top, coefficient, seed=None):
    """Use at most 1 + d(n-d) + max(d-1,0) top and d next-layer reads."""
    if not isinstance(p, int) or p < 2:
        raise ValueError("Expected a prime")
    if n < 0 or not 0 <= top < 1 << n:
        raise ValueError("Invalid top monomial")
    if seed is not None and (p != 3 or not 0 <= seed < 1 << n):
        raise ValueError("Seed mode is for ternary Boolean indicators only")
    pivot = tuple(i for i in range(n) if not _bit(top, i))
    outside = tuple(i for i in range(n) if _bit(top, i))

    def face(mask):
        return _sign(mask)*coefficient(mask) % p

    scalar = face(top)
    if scalar == 0:
        raise ValueError("A nonzero top coefficient is required")
    inv = pow(scalar, -1, p)
    slopes = [None]*n
    for a, i in enumerate(pivot):
        slopes[i] = tuple(int(a == b) for b in range(len(pivot)))
    offsets = [0]*n
    axis = None
    for j in outside:
        base = top ^ (1 << j)
        row = tuple(inv*face(base | (1 << i)) % p for i in pivot)
        slopes[j] = row
        if seed is None:
            offsets[j] = (1-inv*face(base)) % p
        else:
            offsets[j] = (_bit(seed, j) - _dot(row, pivot, seed)) % p
        if axis is None and p != 2:
            changes = [a for a, v in enumerate(row) if v]
            if len(changes) >= 2:
                axis = j
                a, b = changes[:2]

    ratios = [0]*n
    if axis is not None:
        i = axis
        u, v = slopes[i][a], slopes[i][b]
        den = pow(2*u*v % p, -1, p)
        ratios[i] = 1
        enlarged = (top ^ (1 << i)) | (1 << pivot[a]) | (1 << pivot[b])
        for j in outside:
            if j != i:
                entry = face(enlarged ^ (1 << j))*inv % p
                ratios[j] = (v*slopes[j][a] + u*slopes[j][b] - entry)*den % p
    return Chart(p, pivot, scalar, tuple(slopes), tuple(offsets), axis, tuple(ratios),
                 seed is not None)
