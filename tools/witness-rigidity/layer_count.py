"""Weighted inference from a promised small-support chart over an odd prime.

The only finite-state arithmetic in the forward pass is a sum modulo 1,
3 or 5. All unary weights and their sums are kept in the user's semiring.
A last bit, if used, is determined by the final state. A terminal value
of None rejects. Integer masks use little-endian bit positions.
"""
from dataclasses import dataclass

from interpolate import Chart
from witness import Code, _transition


@dataclass(frozen=True)
class Counter:
    layout: Code
    inputs: int
    terminal: tuple[int | None, ...]

    def __post_init__(self):
        if len(self.terminal) != self.layout.modulus:
            raise ValueError("Provide one terminal action per state")
        if len(self.layout.columns) - self.inputs not in (0, 1) or self.inputs < 0:
            raise ValueError("At most one extra column")
        if any(v not in (0, 1, None) for v in self.terminal):
            raise ValueError("Expected output bits or rejection")

    def word(self, z):
        """Encode a message. Return None on a rejected message."""
        if not 0 <= z < 1 << self.inputs:
            raise ValueError("Message outside cube")
        t = sum(c for j, c in enumerate(self.layout.columns) if (z >> j) & 1)
        v = self.terminal[t % len(self.terminal)]
        if v is None:
            return None
        z |= v << self.inputs
        return sum((b if j is None else b ^ ((z >> j) & 1)) << i
                   for i, (j, b) in enumerate(self.layout.wires))

    def _plan(self, weights, observations):
        pins, w = self.layout._collect(weights, observations)
        last = w.pop() if len(w) > self.inputs else (1, 1)
        final = tuple(0 if v is None else pins*last[v] for v in self.terminal)
        return w, final

    def total(self, weights=None, observations=None):
        """One pass with a vector of size at most five after weight collection."""
        w, final = self._plan(weights, observations)
        state = (1,) + (0,)*(len(final)-1)
        for c, pair in zip(self.layout.columns, w):
            state = _transition(state, c, pair)
        return sum(a*b for a, b in zip(state, final))

    def marginals(self, weights=None, observations=None):
        """Partition function and all unnormalized marginal pairs without division."""
        w, final = self._plan(weights, observations)
        q = len(final)
        forward = [(1,) + (0,)*(q-1)]
        for c, pair in zip(self.layout.columns, w):
            forward.append(_transition(forward[-1], c, pair))
        last = [0, 0]
        for v, a, b in zip(self.terminal, forward[-1], final):
            if v is not None:
                last[v] += a*b
        total = sum(last)
        pairs = [None]*self.inputs + [tuple(last)]
        suffix = final
        for j in reversed(range(self.inputs)):
            c = self.layout.columns[j]
            shifted = suffix[c:] + suffix[:c]
            lo, hi = w[j]
            pairs[j] = (lo*sum(a*b for a, b in zip(forward[j], suffix)),
                        hi*sum(a*b for a, b in zip(forward[j], shifted)))
            suffix = tuple(lo*a + hi*b for a, b in zip(suffix, shifted))
        answer = []
        for j, b in self.layout.wires:
            pair = (total, 0) if j is None else pairs[j]
            answer.append(pair[::-1] if b else pair)
        return total, tuple(answer)


def compile_chart(chart: Chart) -> Counter:
    """Compile the support, allowing arbitrary nonzero values on it.

    As with interpolate(), the degree and weight conditions are promises.
    The seeded ternary mode uses an observed residue column for the offset.
    """
    p = chart.p
    if p == 2:
        raise ValueError("Binary affine codes require a different algorithm")
    if chart.anchored:
        code = chart.ternary_code()
        terminal = tuple(0 if t == code.target else None for t in range(3))
        return Counter(code, len(code.columns), terminal)
    axis = chart.axis
    n = len(chart.pivot) + (axis is not None)
    if axis is None:
        q, cols, terminal = 1, (0,)*n, (0,)
        offset = 0
    else:
        # Validity means mu(z) + x_axis - 1 != 0. Normalize signed units.
        q = 3 if p == 3 else 5
        row = chart.slopes[axis] + (1,)
        if any(c not in (0, 1, p-1) for c in row):
            raise ValueError("Expected unit directions")
        cols = tuple(q-1 if c == p-1 else c for c in row)
        k = sum(c != 0 for c in row)
        offset = (chart.offsets[axis]-1) % p
        target = (row.count(p-1)-offset) % p
        if q == 5:
            levels = {t for t in (k//2, (k+1)//2) if t % p == target}
            if not 3 <= k <= 8 or len(levels) != 1:
                raise ValueError("Expected a single central exclusion")
            offset = (row.count(p-1)-levels.pop()) % q
        terminal = tuple(None if (t+offset) % q == 0 else
                         (t+offset) % q - 1 if q == 3 else 0 for t in range(q))

    patterns = {(0, (0,)*n): (None, 0), (1, (0,)*n): (None, 1)}
    for j in range(n):
        for b, unit in enumerate((1, p-1)):
            patterns[b, (0,)*j + (unit,) + (0,)*(n-j-1)] = (j, b)
    if q == 3:
        patterns[(offset-1) % p, row] = (n, 0)
        patterns[(2-offset) % p, tuple(-c % p for c in row)] = (n, 1)
    try:
        wires = tuple(patterns[key] for key in chart.affine_rows())
    except KeyError as exc:
        raise ValueError("Unrecognized output column") from exc
    if any(j == n for j, _ in wires):
        cols += (0,)
    return Counter(Code(wires, cols, modulus=q), n, terminal)
