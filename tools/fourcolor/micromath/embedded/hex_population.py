"""An invariant for straight strips using counts of colourings.

The only switch data stored across a join are restrictions on words.
Inside each patch, all tests apply to the same population. Arithmetic
is exact. No list of surviving words or elimination trace is an input.
"""

from collections import Counter
from fractions import Fraction
from functools import cache
from heapq import heappop, heappush
from itertools import combinations
from math import gcd
from pathlib import Path
from runpy import run_path
from types import SimpleNamespace


if not __debug__:
    raise RuntimeError("Enable assertions for the finite check.")

r = SimpleNamespace(**run_path(str(Path(__file__).with_name("hex_ribbon.py"))))


def rename(w):
    # Every permutation of the four colours takes binary splits to binary
    # splits. These sums use all three, and compare colours only for equality.
    names = {}
    return tuple(names.setdefault(x, len(names)) for x in w)


def unfilled(name):
    cells = range(len(name))
    edges = r.attachments(name, cells)
    return {w for w in r.rings(len(r.CHARTS[name]))
            if rename(w) == w and not any(r.fills(name, cells, edges, w))}


def project(recipe, words):
    name, kept, start, rim = recipe
    free = [i for i in range(len(name)) if not start <= i < start + len(kept)]
    edges = r.attachments(name, free)
    return {w: {rename(p[i] for i in rim) for p in r.fills(name, free, edges, w)}
            for w in words}


@cache
def orbits(w):
    return [[{rename(r.painted(w, a, mask)) for mask in d} for d in r.choices(w, a)]
            for a in range(1, 4)]


def prune(words):
    """For each split there has to be a whole orbit of attainable words."""
    while True:
        keep = {w for w in words if all(any(s <= words for s in row) for row in orbits(w))}
        if len(keep) == len(words):
            return words
        words = keep


def valid(bits, x, y, u, v):
    """Check the start and every possible other cut in Moment.Probe.Valid."""
    n = len(bits)
    i = (y - 1) % n
    assert bits[x] == bits[u] != bits[y] == bits[v] and bits[i] != bits[y]
    for j in range(n):
        if j != i and bits[j] != bits[(j + 1) % n]:
            def between(k):
                return min(i, j) < k <= max(i, j)
            assert between(x) != between(u) or between(y) != between(v)


def probes(bits, run, expanded):
    if not expanded:
        for h in range(1 if len(run) == 4 else len(run)):
            yield (run + run)[h:h + 4]
        return

    # In a cyclic list of at most eight runs, four alternating marks
    # include a pair consecutive in that list. Each gap is odd.
    for group in combinations(run, 4):
        x, y, u, v = group
        if bits[x] != bits[u] or bits[y] != bits[v] or bits[x] == bits[y]:
            continue
        for j in range(4):
            z = group[j:] + group[:j]
            if (run.index(z[0]) + 1) % len(run) == run.index(z[1]):
                yield z
                break
        else:
            raise AssertionError("no consecutive pair of turns")


def equations(words, expanded):
    # The four marks are at starts of alternating runs.
    # A global change of names permutes the three summands in pay.
    rows = {}
    for i, w in enumerate(words):
        for a in range(1, 4):
            bits = tuple(x in (0, a) for x in w)
            run = tuple(j for j in range(len(w)) if bits[j] != bits[j - 1])
            if not 4 <= len(run) <= 8:
                continue
            for group in probes(bits, run, expanded):
                x, y, u, v = group
                key = bits, group
                if key not in rows:
                    valid(bits, x, y, u, v)
                    rows[key] = Counter()
                rows[key][i] += 1 if (w[x] == w[u]) == (w[y] == w[v]) else -1
    return list(rows.values())


def reduce_row(row):
    divisor = gcd(*row.values())
    return {i: x // divisor for i, x in row.items() if x}


def kernel(words, expanded=False):
    """Return each coordinate as a form on the rational kernel.

    A row is a homogeneous equation on word counts. Eliminate a pivot
    from all other live equations, save its equation, and reconstruct
    each coordinate as a linear form in the remaining free variables.
    """
    names = sorted(words)
    rows = [reduce_row(q) for q in equations(names, expanded)]
    columns = [set() for _ in names]
    queue = []

    def store(j, row):
        rows[j] = row
        for i in row:
            columns[i].add(j)
        if row:
            i = min(row, key=lambda a: (abs(row[a]), len(columns[a]), a))
            heappush(queue, (len(row), j, i))

    for j, row in enumerate(rows):
        store(j, row)
    pivots = {}
    while queue:
        size, j, i = heappop(queue)
        p = rows[j]
        if len(p) != size or i not in p:
            continue
        pivots[i] = p
        for t in p:
            columns[t].remove(j)
        rows[j] = {}
        for k in sorted(columns[i]):
            q = rows[k]
            for t in q:
                columns[t].remove(k)
            residual = {t: p[i] * q.get(t, 0) - q[i] * p.get(t, 0)
                        for t in q.keys() | p.keys()}
            store(k, reduce_row(residual))

    forms = {i: {i: 1} for i in range(len(names)) if i not in pivots}
    for i, p in reversed(pivots.items()):
        coeff = Counter()
        for j, a in p.items():
            if j != i:
                for t, b in forms[j].items():
                    coeff[t] -= a * b
        forms[i] = {t: Fraction(x, p[i]) for t, x in coeff.items() if x}

    # Read the kernel back through every original row.
    for q in equations(names, expanded):
        coeff = Counter()
        for j, a in q.items():
            for t, b in forms[j].items():
                coeff[t] += a * b
        assert not any(coeff.values())
    return {w: forms[i] for i, w in enumerate(names)}, len(names) - len(pivots)


def potential(words):
    forms, dimension = kernel(words)
    return {w for w in words if forms[w]}, dimension


def bound(words, label):
    consistent = prune(words)
    live, dimension = potential(consistent)
    final = prune(live)
    print(label, len(words), len(consistent), dimension, len(live), len(final))
    return final


def invariant():
    r.readback()
    for name in ("5565", "55665"):
        assert not prune(unfilled(name))
    print("patch  input  switch  dimension  kernel-support  switch")
    first = bound(unfilled("55666"), "start")
    allowed = set().union(*project(r.START, first).values())

    def back(recipe):
        return {w for w, out in project(recipe, unfilled(recipe[0])).items() if out <= allowed}

    entry = back(r.BACK)
    step = bound(entry, "move ")
    output = set().union(*project(r.FORWARD, step).values())
    assert output == allowed
    end = back(r.END)
    assert not prune(end)
    print("end  ", len(end), 0)
    print(len(allowed), "words, unchanged after one step")

    raw = set().union(*project(r.FORWARD, prune(entry)).values())
    print(len(raw - allowed), "extra outputs if the step ignores counts")
    assert raw - allowed
    return first, step, allowed


if __name__ == "__main__":
    invariant()
