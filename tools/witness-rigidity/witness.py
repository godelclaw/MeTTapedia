"""Exact weighted queries on a copy map with one cyclic additive check.

Labels range from 0 to len(columns)-1. A wire (j, b) reads bit j XOR b.
(None, b) is pinned to b. The default ring of check values is Z/3Z.
Coefficients of the counts can be integers, Fractions or other scalars
supporting +, *, 0 and 1. No division is used in the recurrence.
"""
from dataclasses import dataclass
from fractions import Fraction


Wire = tuple[int | None, int]


def _validate(wires, labels):
    seen = set()
    for j, b in wires:
        if b not in (0, 1):
            raise ValueError("Invalid literal")
        if j is not None:
            if not isinstance(j, int) or not 0 <= j < labels:
                raise ValueError("Invalid label")
            seen.add(j)
    if len(seen) != labels:
        raise ValueError("Every latent bit must occur")


def _transition(v, c, w):
    lo, hi = w
    return tuple(lo*x + hi*v[i-c] for i, x in enumerate(v))


def _join(v, w, a):
    return sum(x*w[a-i] for i, x in enumerate(v))


@dataclass(frozen=True)
class Code:
    wires: tuple[Wire, ...]
    columns: tuple[int, ...]
    target: int = 0
    modulus: int = 3

    def __post_init__(self):
        if not isinstance(self.modulus, int) or self.modulus < 1:
            raise ValueError("Positive modulus required")
        if any(not isinstance(x, int) or not 0 <= x < self.modulus
               for x in (*self.columns, self.target)):
            raise ValueError("Use residues from 0 to modulus-1")
        _validate(self.wires, len(self.columns))

    def compose(self, wires):
        """Apply an additional literal map to the physical coordinates."""
        wires = tuple(wires)
        _validate(wires, len(self.wires))
        out = []
        for i, b in wires:
            j, a = self.wires[i] if i is not None else (None, 0)
            out.append((j, a ^ b))
        return Code(tuple(out), self.columns, self.target, self.modulus)

    def _checked(self, observations):
        for i, b in observations.items():
            if not isinstance(i, int) or not 0 <= i < len(self.wires) or b not in (0, 1):
                raise ValueError("Invalid observation")
            yield i, b

    def condition(self, observations):
        """Return the residual code in the original coordinates or None if infeasible."""
        fixed = {None: 0}
        for i, b in self._checked(observations):
            j, a = self.wires[i]
            if fixed.setdefault(j, a ^ b) != a ^ b:
                return None
        index = {}
        target = self.target
        cols = []
        for j, c in enumerate(self.columns):
            if j in fixed:
                target -= c*fixed[j]
            else:
                index[j] = len(cols)
                cols.append(c)
        wires = tuple((index.get(j), a ^ fixed.get(j, 0)) for j, a in self.wires)
        reduced = Code(wires, tuple(cols), target % self.modulus, self.modulus)
        return reduced if reduced.total() else None

    def _collect(self, weights, observations):
        if weights is not None and len(weights) != len(self.wires):
            raise ValueError("Expected one pair per wire")
        if observations is not None:
            for _ in self._checked(observations):
                pass
        partial = [[1, 1] for _ in self.columns]
        pins = 1
        for i, (j, b) in enumerate(self.wires):
            lo, hi = (1, 1) if weights is None else weights[i]
            if observations is not None and i in observations:
                if observations[i]:
                    lo = 0
                else:
                    hi = 0
            if b:
                lo, hi = hi, lo
            if j is None:
                pins *= lo
            else:
                partial[j][0] *= lo
                partial[j][1] *= hi
        return pins, partial

    def total(self, weights=None, observations=None):
        """Partition sum of all matching assignments."""
        pins, w = self._collect(weights, observations)
        v = (1,) + (0,)*(self.modulus-1)
        for c, pair in zip(self.columns, w):
            v = _transition(v, c, pair)
        return pins*v[self.target]

    def marginals(self, weights=None, observations=None):
        """Return total and one unnormalized pair per physical bit, including pins."""
        pins, w = self._collect(weights, observations)
        a, q = self.target, self.modulus
        left = [(1,) + (0,)*(q-1)]
        for c, pair in zip(self.columns, w):
            left.append(_transition(left[-1], c, pair))
        total = pins*left[-1][a]
        right = left[0]
        pairs = [None]*len(w)
        for j in reversed(range(len(w))):
            c = self.columns[j]
            lo, hi = w[j]
            pairs[j] = (pins*lo*_join(left[j], right, a),
                        pins*hi*_join(left[j], right, (a-c) % q))
            right = _transition(right, c, w[j])
        out = []
        for j, b in self.wires:
            pair = (total, 0) if j is None else pairs[j]
            out.append((pair[1], pair[0]) if b else pair)
        return total, tuple(out)

    def posterior(self, biases, observations=None):
        """Exact P(bit = 1 | member, observations) for each bit. None at zero mass."""
        weights = []
        for p in biases:
            if not isinstance(p, (int, Fraction)) or not 0 <= p <= 1:
                raise ValueError("Use rational biases in [0,1]")
            weights.append((1-p, p))
        total, pairs = self.marginals(weights, observations)
        if not total:
            return None
        return tuple(Fraction(y, total) for _, y in pairs)
