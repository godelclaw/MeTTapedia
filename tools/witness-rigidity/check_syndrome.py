"""Cross-check literal reduction, derivative scan and semiring evaluation."""
from collections import Counter
from itertools import combinations_with_replacement, product
from math import prod
from random import Random

from syndrome import compile_sums, dot, scan


def total(r, cols, x):
    return tuple(sum(c[j]*b for c, b in zip(cols, x)) % 3 for j in range(r))


def verify(r, cols, accept, stats, rng, exhaustive=True):
    n = len(cols)
    points = tuple(product(range(2), repeat=n))
    values = {x: total(r, cols, x) for x in points}
    models = [x for x in points if values[x] in accept]
    live = {values[x] for x in models}
    if not live:
        p = compile_sums(r, cols, accept)
        assert not p.branches and p.partition([(1, 1)]*n) == 0
        stats["empty"] += 1
        return
    target = min(live)
    selected = scan(r, cols, target)
    parity = {}
    for x in points:
        key = tuple(v for i, v in enumerate(x) if i not in selected)
        value = int(values[x] == target)*(-1)**sum(x[i] for i in selected)
        parity[key] = (parity.get(key, 0)+value) % 3
    assert len(set(parity.values())) == 1 and all(parity.values())

    # Attach all affine readings that are Boolean on this domain,
    # including very different formulas for the same observation.
    forms = []
    literals = set(zip(*models))
    literals |= {tuple(1-a for a in v) for v in literals}
    slopes = product(range(3), repeat=n) if exhaustive else (
        tuple(rng.randrange(3) for _ in cols) for _ in range(25))
    for d in slopes:
        vals = tuple(dot(d, x) for x in models)
        for b in range(3):
            v = tuple((b+a) % 3 for a in vals)
            if 2 not in v:
                forms.append((b, d))
                stats["nonliteral"] += int(len(set(v)) == 2 and v not in literals)
    p = compile_sums(r, cols, accept, forms)
    raw = compile_sums(r, cols, accept, forms, trim=False)
    assert len(p.controls) <= len(raw.controls) <= 3*r
    edges = {(a.bits, a.target): a.wires for a in p.branches}
    assert len(edges) == len(p.branches)
    expected = {}
    for x in points:
        key = tuple(x[i] for i in p.controls), total(r, [cols[i] for i in p.free],
                                                     [x[i] for i in p.free])
        assert (key in edges) == (values[x] in accept)
        if key in edges:
            observed = tuple(b if i is None else b ^ x[i] for i, b in edges[key])
            assert observed == tuple((b+dot(d, x)) % 3 for b, d in forms)
            expected[x] = x+observed
    w = [(rng.randint(1, 3), rng.randint(1, 3)) for _ in range(n+len(forms))]
    if n and rng.random() < .5:
        w[0] = (0, 1)
    brute = sum(prod(pair[b] for pair, b in zip(w, x)) for x in expected.values())
    assert p.partition(w) == raw.partition(w) == brute
    stats["instances"] += 1
    stats["forms"] += len(forms)
    stats["max controls"] = max(stats["max controls"], len(p.controls))
    stats["max branches"] = max(stats["max branches"], len(p.branches))


def selectors(k):
    columns = []
    forms = []
    for i in range(k):
        columns.extend((0,)*(2*i)+c+(0,)*(2*(k-i-1))
                       for c in ((2, 1), (1, 0), (1, 0), (0, 1), (0, 1)))
        forms.append((0, (0,)*(5*i)+(0, 0, 1, 0, 1)+(0,)*(5*(k-i-1))))
    p = compile_sums(2*k, columns, [(0, 1)*k], forms)
    assert len(p.controls) == k and len(p.branches) == 2**k
    assert p.partition([(1, 1)]*(6*k)) == 4**k
    assert p.partition([(1, 1)]*(5*k)+[(3, 5)]*k) == 16**k


def main():
    rng = Random(8293)
    verify(0, (), {()}, Counter(), rng)
    stats = Counter()
    for n in range(7):
        for k in range(n+1):
            for mask in range(8):
                allowed = {(i,) for i in range(3) if mask >> i & 1}
                verify(1, ((1,),)*k+((0,),)*(n-k), allowed, stats, rng)
    print("One sum", dict(stats))
    stats = Counter()
    directions = ((0, 0), (1, 0), (0, 1), (1, 1), (1, 2))
    for cols in combinations_with_replacement(directions, 5):
        for t in product(range(3), repeat=2):
            verify(2, cols, {t}, stats, rng)
    assert stats["nonliteral"]
    print("Two sums", dict(stats))
    stats = Counter()
    for _ in range(128):
        r = rng.randrange(1, 4)
        group = tuple(product(range(3), repeat=r))
        cols = tuple(rng.choice(group) for _ in range(8))
        accept = {v for v in group if rng.randrange(5) == 0}
        verify(r, cols, accept, stats, rng, exhaustive=False)
    print("Random predicates", dict(stats))
    for k in range(4):
        selectors(k)
    print("Selectors through three components match both exact optima")

    # A non-Boolean extension must be rejected even on a forced bit.
    for target, offset in [((0,), 2), ((1,), 1)]:
        try:
            compile_sums(1, ((1,),), {target}, ((offset, (1,)),))
        except ValueError:
            continue
        raise AssertionError("invalid output accepted")


if __name__ == "__main__":
    main()
