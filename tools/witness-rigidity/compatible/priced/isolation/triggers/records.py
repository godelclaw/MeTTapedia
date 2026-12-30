"""Independent finite tests for signed record layouts and physical lengths."""

from collections import Counter
from itertools import product


def physical(v, r):
    n = 100 * v * r
    return (5 + 7 * v + 7 * n) * ((n - 1).bit_length() + 2)


def lengths():
    cases = 0
    positive = 0
    for r in (1, 2, 7, 23, 128):
        for v in [*range(2, 512, 2), 10**4, 10**9, 2**400]:
            start, end = physical(v, r), physical(v + 2, r)
            # Include both sides of any power of two in this interval.
            power = 2 ** (start - 1).bit_length()
            for width in {start, start + 1, (start + end) // 2, end - 1, power, power - 1}:
                if not start <= width < end:
                    continue
                height = (width - 1).bit_length() + 2
                assert width < 800 * r * (v + 2) * height
                for c in (1, 2, 189, 190, 191, 379, 2**31):
                    divisor = 1600 * r * max((c + 1) // 2, 95)
                    allowance = width // (divisor * height)
                    assert allowance <= v // c and 2 * allowance <= v // 95
                    cases += 1
                    positive += allowance > 0
    assert positive
    print(cases, "lengths and divisors,", positive, "positive allowances")


# A node is a triple (address, zero successor, one successor).
# States 2 and 3 are terminals with different labels.
def run(nodes, x, start):
    h = []
    visited = 0
    q = start
    while q < 2:
        if visited & (1 << q):
            return None
        visited |= 1 << q
        i, left, right = nodes[q]
        h.append(i)
        q = right if x[i] else left
    return h, q


def compile_record(nodes, view):
    # Queries whose first component is None are fixed by their sign.
    result = []
    cycles = 0
    for start in range(2):
        q = start
        seen = set()
        while q < 2:
            if q in seen:
                result.append((0, start, start))
                cycles |= 1 << start
                break
            seen.add(q)
            j, left, right = nodes[q]
            source, sign = view[j]
            if source is not None:
                result.append((source, right, left) if sign else (source, left, right))
                break
            q = right if sign else left
        else:
            # This compiled state itself becomes a halt with label q.
            result.append(q)
    return result, cycles


def logical(compiled, x, start):
    moves = [entry if isinstance(entry, tuple) else (0, 0, 0) for entry in compiled]
    # Replace edges into an early halt by its label without querying it.
    def jump(q):
        return compiled[q] if q < 2 and isinstance(compiled[q], int) else q

    return run([(i, jump(a), jump(b)) for i, a, b in moves], x, jump(start))


def parity(view, words):
    for w in product(range(2), repeat=len(view)):
        bias = sum(b * sign for b, (_, sign) in zip(w, view)) % 2
        coeff = [sum(b for b, (j, _) in zip(w, view) if i == j) % 2 for i in range(2)]
        for x, y in words:
            assert sum(b * z for b, z in zip(y, w)) % 2 == (
                bias + sum(b * z for b, z in zip(x, coeff))) % 2


def records():
    counts = Counter()
    sites = list(product((None, 0, 1), range(2)))
    nodes = list(product(range(3), range(4), range(4)))
    for view in product(sites, repeat=3):
        words = [(x, tuple((0 if j is None else x[j]) ^ sign for j, sign in view))
                 for x in product(range(2), repeat=2)]
        parity(view, words)
        for machine in product(nodes, repeat=2):
            compiled, cycles = compile_record(machine, view)
            for x, y in words:
                for start in range(2):
                    raw = run(machine, y, start)
                    sim = logical(compiled, x, start)
                    counts["runs"] += 1
                    if raw is None:
                        assert sim is None
                        counts["loops"] += 1
                        counts["fixed loops from entry"] += (cycles >> start) & 1
                        continue
                    history, outcome = raw
                    trace = [view[j][0] for j in history if view[j][0] is not None]
                    assert sim == (trace, outcome)
                    if len(history) > len(trace):
                        counts["erased probes"] += 1
                    projected = {i for i in trace if trace.count(i) > 1}
                    repeated = {view[j][0] for j in history if history.count(j) > 1}
                    copied = {view[j][0] for j in history for k in history
                              if j != k and view[j][0] == view[k][0]}
                    assert projected == (repeated | copied) - {None}
                    if projected and not repeated:
                        counts["retest from distinct addresses"] += 1
    assert counts["runs"] == 3981312 and len(counts) == 5 and min(counts.values()) > 0
    print(dict(counts))


if __name__ == "__main__":
    lengths()
    records()
