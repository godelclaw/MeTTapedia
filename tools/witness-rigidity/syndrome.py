"""Compile Boolean inputs with ternary sums and extra affine output bits.

columns[i] is the vector added when input i is one. An output is
(constant, slopes) over F3, promised Boolean on accepted words.
The independent weights passed to partition list all inputs, then all
outputs. No truth table, division or sampling is needed.
"""
from dataclasses import dataclass
from itertools import product


def add(a, b):
    return tuple((u+v) % 3 for u, v in zip(a, b))


def dot(a, b):
    return sum(u*v for u, v in zip(a, b)) % 3


def sums(rank, columns):
    seen = {(0,)*rank}
    for c in columns:
        seen |= {add(x, c) for x in seen}
    return seen


def scan(rank, columns, target):
    """Select an inclusion-maximal nonzero Boolean derivative."""
    suffix = [{(0,)*rank}]
    for c in reversed(columns):
        seen = suffix[-1]
        suffix.append(seen | {add(x, c) for x in seen})
    if target not in suffix.pop():
        raise ValueError("unreachable derivative target")
    derivative = {target: 1}
    reserve = set()
    for i, c in enumerate(columns):
        tail = suffix.pop()
        delta = {v: (derivative.get(v, 0)-derivative.get(add(v, c), 0)) % 3
                 for v in tail}
        if any(delta.values()):
            reserve.add(i)
            derivative = delta
    assert len(reserve) <= 2*rank and derivative.get((0,)*rank)
    return reserve


def basis(rank, columns, free):
    """Greedy independent columns, updating the entire small span."""
    pivots = set()
    span = {(0,)*rank}
    for i in sorted(free):
        c = columns[i]
        if c not in span:
            pivots.add(i)
            neg = tuple(-x % 3 for x in c)
            span |= {add(x, c) for x in span} | {add(x, neg) for x in span}
    return pivots


def residual(columns, free, slopes, duals):
    """Subtract a functional so the remainder uses at most one bit."""
    for p in duals:
        exception, step = None, 0
        for i in free:
            d = (slopes[i]-dot(p, columns[i])) % 3
            if d:
                if exception is not None:
                    break
                exception, step = i, d
        else:
            return p, exception, step
    return None


@dataclass(frozen=True)
class Branch:
    bits: tuple
    target: tuple
    # (None, b) is the pin b, (i, b) is input i XOR b.
    wires: tuple


@dataclass(frozen=True)
class Program:
    rank: int
    columns: tuple
    outputs: int
    controls: tuple
    free: tuple
    branches: tuple

    def partition(self, weights):
        n = len(self.columns)
        if len(weights) != n+self.outputs:
            raise ValueError("expected weights for inputs then outputs")
        result = 0
        for branch in self.branches:
            offset = 1
            for i, b in zip(self.controls, branch.bits):
                offset *= weights[i][b]
            pairs = list(weights[:n])
            for (i, b), w in zip(branch.wires, weights[n:]):
                if i is None:
                    offset *= w[b]
                else:
                    u, v = pairs[i]
                    pairs[i] = u*w[b], v*w[1-b]
            dist = {(0,)*self.rank: offset}
            for i in self.free:
                new = {}
                u, v = pairs[i]
                for x, val in dist.items():
                    y = add(x, self.columns[i])
                    new[x] = new.get(x, 0) + val*u
                    new[y] = new.get(y, 0) + val*v
                dist = new
            result += dist.get(branch.target, 0)
        return result


def build(rank, columns, controls, accept, outputs, trim=True, frozen=()):
    """Conditional compiler. accept(fixed_bits, free_sum) decides a branch.

    The caller supplies sufficient controls. A control in frozen is
    required by the predicate even if all outputs are already unary.
    """
    n = len(columns)
    duals = tuple(product(range(3), repeat=rank))
    if any(len(d) != n for _, d in outputs):
        raise ValueError("wrong number of affine coefficients")

    def fit(removed):
        free = tuple(i for i in range(n) if i not in removed)
        forms = []
        for b, d in outputs:
            row = residual(columns, free, d, duals)
            if row is None:
                return None
            forms.append((b, d, *row))
        return free, forms

    fixed = set(controls)
    shape = fit(fixed)
    if shape is None:
        raise ValueError("no unary residual on these coordinates")
    if trim:
        for i in sorted(fixed-set(frozen), reverse=True):
            reduced = fit(fixed-{i})
            if reduced is not None:
                fixed.remove(i)
                shape = reduced
    free, forms = shape
    fixed = tuple(sorted(fixed))
    seen = sorted(sums(rank, (columns[i] for i in free)))
    without = {}

    def wire(value, i, step, target):
        if i is None:
            if value == 2:
                raise ValueError("non-Boolean output")
            return None, value
        a, b = value, (value+step) % 3
        if a != 2 and b != 2:
            return i, a
        # A forced variable can hide an illegal value at the other bit.
        c = columns[i]
        if c not in without:
            without[c] = sums(rank, (columns[j] for j in free if j != i))
        need = target if a == 2 else tuple((x-y) % 3 for x, y in zip(target, c))
        if need in without[c]:
            raise ValueError("non-Boolean output")
        return None, b if a == 2 else a

    branches = []
    for bits in product(range(2), repeat=len(fixed)):
        z = dict(zip(fixed, bits))
        for t in seen:
            if accept(z, t):
                wires = tuple(wire((b+dot(p, t)+sum(d[j]*v for j, v in z.items())) % 3,
                                   i, step, t) for b, d, p, i, step in forms)
                branches.append(Branch(bits, t, wires))
    return Program(rank, columns, len(outputs), fixed, free, tuple(branches))


def compile_sums(rank, columns, accepted, outputs=(), trim=True):
    """Compile any predicate of r sums with at most 3r controls."""
    if rank < 0:
        raise ValueError("negative rank")
    columns = tuple(tuple(a % 3 for a in c) for c in columns)
    accepted = {tuple(a % 3 for a in v) for v in accepted}
    outputs = tuple(outputs)
    if any(len(c) != rank for c in (*columns, *accepted)):
        raise ValueError("wrong syndrome dimension")
    live = sums(rank, columns) & accepted
    free = set(range(len(columns)))
    if not live:
        return Program(rank, columns, len(outputs), (), tuple(sorted(free)), ())
    fixed = scan(rank, columns, min(live))
    fixed |= basis(rank, columns, free-fixed)

    def accept(z, t):
        for i, bit in z.items():
            if bit:
                t = add(t, columns[i])
        return t in live

    program = build(rank, columns, fixed, accept, outputs, trim)
    assert len(program.controls) <= 3*rank and len(program.branches) <= 24**rank
    return program
