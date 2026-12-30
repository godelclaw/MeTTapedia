"""Cross-check the cycle dichotomy against exact finite optima."""
from itertools import permutations, product
from math import comb
from potentials import check


def shortest(q, price):
    for k in range(2, q+1):
        for v in permutations(range(q), k):
            if v[0] != min(v):
                continue
            arcs = list(zip(v, v[1:]+v[:1]))
            if all(e in price for e in arcs) and sum(price[e] for e in arcs) <= 0:
                return k


def check_cost(q, c, n, k):
    p, a, r, b = check(q, c, n)
    if k is None:
        types = comb(n+q-1, n)
        assert max(p, r) <= types
        assert min(a, b)*types >= q**n
    else:
        assert max(a, b) <= (q-1)**n
        assert min(p, r)*(k-1)**n >= k**n


def main():
    stats = {}
    for q, h in [(2, 4), (3, 2)]:
        arcs = [(a, b) for a, b in product(range(q), repeat=2) if a != b]
        for values in product([None, -1, 0, 1], repeat=len(arcs)):
            c = {(a, a): 0 for a in range(q)}
            c.update((e, v) for e, v in zip(arcs, values) if v is not None)
            k = shortest(q, c)
            stats[q, k] = stats.get((q, k), 0)+1
            for n in range(1, h+1):
                check_cost(q, c, n, k)
    print("Alphabet and shortest nonpositive cycle", stats)
    # A single long cycle can be invisible to all two-letter restrictions.
    # Budgets allow ties. Changing the final entry by one switches the case.
    q = 4
    for charges in product(range(-1, 2), repeat=q):
        c = {(a, a): 0 for a in range(q)}
        c.update(((a, (a+1) % q), charges[a]) for a in range(q))
        k = shortest(q, c)
        assert k == (q if sum(charges) <= 0 else None)
        check_cost(q, c, 2, k)
    print(3**q, "additional directed four-cycle tables")


if __name__ == "__main__":
    main()
