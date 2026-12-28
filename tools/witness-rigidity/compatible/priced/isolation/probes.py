"""Exhaustive small controls for query substitution and history cost."""

from collections import Counter
from itertools import product


def wirings():
    return product(tuple(product((None, 0, 1), range(2))), repeat=2)


def evaluate(p, x):
    return tuple(b if i is None else x[i] ^ b for i, b in p)


def project(p, h):
    return tuple(p[j][0] for j in h if p[j][0] is not None)


def repeats(h):
    return len(h) - len(set(h))


def excess(p, h):
    used = [p[j][0] for j in set(h) if p[j][0] is not None]
    return len(used) - len(set(used))


def histories():
    tested = 0
    for p, q in product(wirings(), repeat=2):
        taps = [None if j is None else p[j][0] for j, _ in q]
        comp = tuple(zip(taps, evaluate(q, evaluate(p, (0, 0)))))
        for x in product(range(2), repeat=2):
            assert evaluate(comp, x) == evaluate(q, evaluate(p, x))
        observed = {}
        for length in range(7):
            for h in product(range(2), repeat=length):
                tested += 1
                active = [k for k in h if taps[k] is not None]
                fixed = [k for k in h if taps[k] is None]
                image = project(comp, h)
                assert image == project(p, project(q, h))
                assert repeats(image) + repeats(fixed) == repeats(h) + excess(comp, h)
                assert excess(comp, h) == excess(q, active) + excess(p, project(q, h))
                u = frozenset(h)
                observed[u] = max(observed.get(u, -10), repeats(image) - repeats(h))
        assert all(excess(comp, u) == v for u, v in observed.items())
    # Duplicating a fixed bit costs nothing. Duplicating a varying bit costs one.
    copy = ((0, 0), (0, 1))
    assert excess(copy, (0, 1)) == 1
    assert project(((None, 1), (1, 0)), project(copy, (0, 1))) == ()
    return tested


def raw(machine, s, x):
    seen, h = set(), []
    while s not in seen:
        seen.add(s)
        if machine[s] is None:
            return tuple(h), s
        j, a, b = machine[s]
        h.append(j)
        s = b if x[j] else a
    return None


def compile_machine(machine, p):
    compiled = []
    for s in range(len(machine)):
        for _ in machine:
            if machine[s] is None:
                compiled.append(s)
                break
            j, a, b = machine[s]
            i, flip = p[j]
            if i is not None:
                compiled.append((i, b, a) if flip else (i, a, b))
                break
            s = b if flip else a
        else:
            compiled.append(None)
    return compiled


def translated(compiled, s, x):
    h = []
    for _ in compiled:
        node = compiled[s]
        if node is None:
            return "silent cycle", None
        if isinstance(node, int):
            return "terminal", (tuple(h), node)
        i, a, b = node
        h.append(i)
        s = b if x[i] else a
    return "visible cycle", None


def machines():
    counts = Counter()
    for n in range(1, 4):
        states = range(n)
        nodes = [None, *product(range(2), states, states)]
        for machine in product(nodes, repeat=n):
            for p in wirings():
                compiled = compile_machine(machine, p)
                for x in product(range(2), repeat=2):
                    y = evaluate(p, x)
                    for s in states:
                        result = raw(machine, s, y)
                        tag, simulated = translated(compiled, s, x)
                        counts[tag] += 1
                        if result is None:
                            assert simulated is None
                        else:
                            h, z = result
                            assert simulated == (project(p, h), z)
    assert min(counts.values()) > 0 and len(counts) == 3
    return counts


if __name__ == "__main__":
    print(histories(), "composed histories")
    print(machines())
