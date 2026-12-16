"""Independent truth tables for copy codes and all their one-bit marginals."""
from collections import Counter
from fractions import Fraction
from itertools import product
from math import prod
from random import Random

from witness import Code


def models(code):
    """Test physical assignments, with no latent recursion or convolution."""
    for x in product((0, 1), repeat=len(code.wires)):
        z = {None: 0}
        for v, (j, b) in zip(x, code.wires):
            if z.setdefault(j, v ^ b) != v ^ b:
                break
        else:
            if sum(c*z[j] for j, c in enumerate(code.columns)) % code.modulus == code.target:
                yield x


def match(x, obs):
    return all(x[i] == b for i, b in obs.items())


def measure(solutions, n, weights):
    v = [prod(pair[b] for pair, b in zip(weights, x)) for x in solutions]
    total = sum(v)
    return total, tuple(tuple(sum(w for x, w in zip(solutions, v) if x[i] == b)
                              for b in (0, 1)) for i in range(n))


def require(p, data):
    if not p:
        raise AssertionError(data)


def random_wires(n, u, rng):
    labels = list(range(u)) + [rng.choice([None] + list(range(u))) for _ in range(n-u)]
    rng.shuffle(labels)
    return tuple((j, rng.randrange(2)) for j in labels)


def expand(wires, x):
    return tuple(b ^ (x[i] if i is not None else 0) for i, b in wires)


def test(code, rng, stats):
    n = len(code.wires)
    solutions = tuple(models(code))
    require(code.total() == len(solutions), code)
    weights = [(rng.randrange(-2, 6), rng.randrange(-2, 6)) for _ in range(n)]
    biases = [Fraction(rng.randrange(8), 7) for _ in range(n)]
    prior = [(1-p, p) for p in biases]
    alternate = [(rng.randrange(1, 5), rng.randrange(1, 5)) for _ in range(n)]

    evidence = {i: rng.randrange(2) for i in range(n) if rng.random() < 0.4}
    anchor = rng.choice(solutions) if solutions else [0]*n
    consistent = {i: anchor[i] for i in range(n) if rng.random() < 0.5}
    for obs in ({}, evidence, consistent):
        stats["events"] += 1
        hits = tuple(x for x in solutions if match(x, obs))
        residual = code.condition(obs)
        require((residual is None) == (not hits), (code, obs, hits))
        if residual is not None:
            require(tuple(models(residual)) == hits, (code, obs, residual))
        else:
            stats["infeasible"] += 1
        for w in (weights, alternate, prior):
            total, pairs = measure(hits, n, w)
            require(code.marginals(w, obs) == (total, pairs), (code, w, obs, total, pairs))
            require(code.total(w, obs) == total, (code, w, obs, total))
            if residual is not None:
                require(residual.marginals(w) == (total, pairs), (code, obs, residual))
            stats["weighted"] += 1
        answer = tuple(Fraction(y, total) for _, y in pairs) if total else None
        stats["feasible_null"] += int(bool(hits) and not total)
        require(code.posterior(biases, obs) == answer, (code, biases, obs, answer))

    wires = random_wires(n+rng.randrange(3), n, rng)
    expanded = code.compose(wires)
    require(set(models(expanded)) == {expand(wires, x) for x in solutions}, (code, wires))
    stats["compositions"] += 1


def main():
    rng = Random(92351)
    stats = Counter()
    for q in (1, 2, 3, 4, 5, 6, 9):
        for n in range(10):
            for _ in range(40):
                u = rng.randrange(n+1)
                code = Code(random_wires(n, u, rng), tuple(rng.randrange(q) for _ in range(u)),
                            rng.randrange(q), q)
                test(code, rng, stats)
    code = Code(((0, 0), (0, 1), (0, 1), (1, 1), (2, 0), (3, 0), (None, 1)),
                (1, 1, 1, 1), 0)
    require(code.condition({0: 0, 1: 0}) is None, code)
    require(code.total() == 5, code)
    require(code.posterior([0]*7) is None, code)
    require(code.posterior([Fraction(1, 2)]*7)[0] == Fraction(3, 5), code)
    print(dict(stats))


if __name__ == "__main__":
    main()
