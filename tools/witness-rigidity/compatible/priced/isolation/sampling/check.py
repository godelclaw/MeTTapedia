"""Direct selectors, explicit truth tables and physically addressed input bits."""
from itertools import product


def bits(n):
    return [1 << i for i in range(n)]


def graph_checks(n):
    edges = [a | b for a in bits(n) for b in bits(n) if a < b]
    inputs = range(1 << n)
    whole = (1 << n) - 1
    total = mistakes = checks = 0
    for g in range(1, 1 << len(edges)):
        graph = [e for j, e in enumerate(edges) if g >> j & 1]
        conflicts = [sum(e & x == e for e in graph) for x in inputs]
        allowed = {x for x in inputs if 8*conflicts[x] <= 3*n}
        positive = {0} | (set(inputs) - allowed)
        outcomes = []
        for x in inputs:
            # Evaluate the formula by its guards, independently of the threshold.
            solutions = {0} | {y for y in inputs if conflicts[y] and y & ~x == 0}
            ok = {e for e in graph if e in solutions}
            if len(positive & solutions) == 1:
                ok.add(0)
            outcomes.append(ok)
            assert ok and (0 in ok) == (x in allowed)
            assert all(e in ok for e in graph if e & x == e)
            errors = 0
            for pair in product(graph, repeat=2):
                out = next((e for e in pair if e in solutions), 0)
                errors += out not in ok
                total += 1
            assert errors == (0 if x in allowed else (len(graph) - conflicts[x])**2)
            assert errors * 400**2 <= 397**2 * len(graph)**2
            mistakes += errors
        for read in inputs:
            common = set.intersection(*(outcomes[x] for x in inputs if read & x == 0))
            assert bool(common) == (whole ^ read in allowed)
            checks += 1
    print(n, "vertices,", total, "two-draw trials,", mistakes, "errors,", checks, "certificates")


def wiring_checks():
    # Physical slots can be fixed, signed or duplicated. Some inputs disappear.
    n = 3
    inputs = range(1 << n)
    tests = 0
    for taps in product(range(2*n + 2), repeat=n):
        def read(x, t):
            return ((x >> (t//2)) & 1) ^ (t & 1)

        physical = [sum(read(x, t) << j for j, t in enumerate(taps)) for x in inputs]
        for table in range(1 << len(inputs)):
            answers = [table >> x & 1 for x in inputs]
            if len(set(zip(physical, answers))) != len(set(physical)):
                continue
            essential = sum(any(answers[x] != answers[x ^ bit] for x in inputs)
                            for bit in bits(n))
            optimum = min(s.bit_count() for s in inputs
                          if len({(a & s, b) for a, b in zip(physical, answers)})
                          == len({a & s for a in physical}))
            assert optimum == essential
            tests += 1
    print(tests, "wiring and function pairs")


def main():
    graph_checks(4)
    graph_checks(5)
    wiring_checks()
    assert 3 * 397**150 < 400**150
    # In a 100-regular balanced graph the two vertex bounds coincide.
    for m in range(100, 500):
        v = 2*m
        lower = (400*v - 3*v + 799)//800
        assert lower == m - (3*v)//800


if __name__ == "__main__":
    main()
