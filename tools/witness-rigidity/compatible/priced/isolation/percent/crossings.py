"""Direct checks of the edge charges, thinning and numerical relaxation."""
from fractions import Fraction
from itertools import product, combinations


def subsets(items):
    return [frozenset(s) for i in range(len(items) + 1) for s in combinations(items, i)]


def induced_matching(h, graph):
    vertices = frozenset().union(*h)
    return 2 * len(h) == len(vertices) and all(e in h or not e <= vertices for e in graph)


def masks():
    vertices = range(4)
    words = subsets(vertices)
    arcs = [frozenset(e) for e in product(range(2), range(2, 4))]
    graphs = tests = profiles = messages = exceptions = switches = 0
    for g in subsets(arcs):
        graphs += 1
        neighbors = {i: frozenset().union(*(p - {i} for p in g if i in p)) for i in vertices}
        matchings = [h for h in subsets(g) if h and induced_matching(h, g)]
        for x in words:
            if any(p <= x for p in g):
                continue
            live = {i for i in vertices if i not in x and not neighbors[i] & x}
            clean = {p for p in g if not (frozenset().union(*(neighbors[i] for i in p)) - p) & x}
            for h in matchings:
                tests += 1
                for a, b, others in product(words, repeat=3):
                    # Only words with a zero cover by probed coordinates can be accepted.
                    if any(not p & ((a | b | others) - x) for p in g):
                        continue
                    profiles += 1
                    shared = (a & b) - others
                    split = {p for p in h & clean if p & (a - b - others) and p & (b - a - others)}
                    active = {p for p in split if p & x}
                    zeros = split - active
                    free = {p for p in h & clean if not p & others}
                    occupied = {p for p in free if p & x}
                    compulsory = {p for p in occupied if p & shared}
                    budget = sum(len(p & live & shared) for p in h)
                    assert not active & compulsory and active <= occupied
                    assert all(p <= live for p in zeros)
                    for p in compulsory:
                        for i in (p & shared) - x:
                            assert len(neighbors[i] & x) == 1
                    if any((p & x) and (p & (shared - x)) and p not in clean for p in h):
                        exceptions += 1
                    for reveal in subsets(occupied):
                        if not compulsory <= reveal:
                            continue
                        messages += 1
                        switches += bool(reveal)
                        residual = free - reveal
                        endpoints = frozenset().union(*residual)
                        assert zeros <= residual
                        assert len(a & b & endpoints) <= budget
                        assert all(not (p & a & b) or not (p & x) for p in residual)
                        charged = {p for p in residual if p & x and
                                   any(i in a and j in b and i != j for i in p for j in p)}
                        assert charged == active - reveal
    print(graphs, tests, profiles, messages, switches, exceptions)
    assert min(messages, switches, exceptions) > 0


def coefficients():
    t = Fraction(1, 17901)
    # Use 1 - 1/u <= log u <= u - 1 for each factor.
    gain = t / (1 + t)
    assert 4 * t / (1 - t) / gain <= Fraction(41, 10)
    assert 2 * t / 50 / gain <= Fraction(1, 20)
    assert 3 * Fraction(1, 99) / gain <= 550
    assert 3 / gain == 53706


if __name__ == "__main__":
    coefficients()
    masks()
