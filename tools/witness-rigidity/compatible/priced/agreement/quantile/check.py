"""Finite tests of ordered gluing on unequal alphabets."""

from itertools import product, combinations_with_replacement

ALPHABETS = (range(3), range(2), range(2))
CELLS = [(i, a) for i, row in enumerate(ALPHABETS) for a in row]
SPACE = list(product(*ALPHABETS))


def subsets(xs):
    return [
        tuple(x for j, x in enumerate(xs) if mask >> j & 1)
        for mask in range(1 << len(xs))
    ]


def law(worlds):
    return tuple(tuple(sorted(row)) for row in zip(*worlds))


def tests(r):
    for i, a in CELLS:
        for j, b in CELLS:
            if all(z[j] > b or z[i] < a for z in r):
                yield (i, a, j, b)


def quantiles():
    rows = list(
        product(*(list(combinations_with_replacement(row, 3)) for row in ALPHABETS))
    )
    covers = subsets(CELLS)

    def cost(mu, c):
        return sum(mu[i].count(a) for i, a in c)

    costs = {mu: {c: cost(mu, c) for c in covers} for mu in rows}
    for mu in rows:
        t = list(zip(*mu))
        ends = {
            j + 1 for row in mu for j, x in enumerate(row) if j == 2 or row[j + 1] != x
        }
        assert len(set(t)) == len(ends) <= 1 + sum(len(set(row)) - 1 for row in mu)
    stable = valid = checks = 0
    for r in subsets(SPACE):
        lattice = True
        for x, y in product(r, repeat=2):
            if any(tuple(f(pair) for pair in zip(x, y)) not in r for f in (min, max)):
                lattice = False
                break
        two = all(
            set(zip(*law(z))) <= set(r) for z in combinations_with_replacement(r, 2)
        )
        assert two == lattice
        if not lattice:
            continue
        stable += 1
        cut = list(tests(r))
        hitting = [c for c in covers if all(any(z[i] == a for i, a in c) for z in r)]
        realized = {law(z) for z in combinations_with_replacement(r, 3)}
        for mu in rows:
            legal = all(x in r for x in zip(*mu))
            by_cut = bool(r) and all(
                sum(x <= b for x in mu[j]) <= sum(x < a for x in mu[i])
                for i, a, j, b in cut
            )
            by_price = min(costs[mu][c] for c in hitting) >= 3
            assert (mu in realized) == legal == by_cut == by_price
            checks += 1
            valid += legal
    print(
        len(rows),
        "marginal profiles,",
        stable,
        "sublattices among",
        2 ** len(SPACE),
        "relations,",
        checks,
        "checks,",
        valid,
        "positive",
    )


def overlap():
    # A ternary relation on three ordered bits and another with reversed
    # coordinate names. One scope repeats a request.
    scopes = ((0, 1, 2), (3, 2, 1), (3, 0, 3))
    laws = (
        lambda x: x[0] <= x[1] and x[2] <= x[1],
        lambda x: x[1] <= x[0] <= x[2],
        lambda x: x[1] <= x[0],
    )
    local = [
        {
            law(samples)
            for samples in combinations_with_replacement(
                [x for x in product(range(2), repeat=3) if p(x)], 4
            )
        }
        for p in laws
    ]
    joint = [
        x
        for x in product(range(2), repeat=4)
        if all(p(tuple(x[i] for i in s)) for p, s in zip(laws, scopes))
    ]
    actual = {law(xs) for xs in combinations_with_replacement(joint, 4)}
    possible = {
        mu
        for mu in product(combinations_with_replacement(range(2), 4), repeat=4)
        if all(tuple(mu[i] for i in s) in ls for s, ls in zip(scopes, local))
    }
    assert actual == possible
    print("Overlapping scopes,", len(actual), "feasible out of", 5**4)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions are needed.")
    quantiles()
    overlap()
