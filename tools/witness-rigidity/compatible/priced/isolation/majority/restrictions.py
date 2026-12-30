"""Exact controls for prices, extension costs, and dynamic sharing."""
from fractions import Fraction as Q
from itertools import product, combinations
from math import log


def signed(n):
    return [(u, v) for u, v in product(range(2**n), repeat=2) if not u & v]


def live(s, t):
    return not ((s[0] & t[1]) | (s[1] & t[0]))


def residual(s, t):
    return t[0] & ~s[0], t[1] & ~s[1]


def cost(s, t):
    a, b = residual(s, t)
    return (a | b).bit_count()


def join(s, t):
    assert live(s, t)
    return s[0] | t[0], s[1] | t[1]


def pricing(n):
    terms = signed(n)
    controls = 0
    exact = 0
    for alpha, beta in [(Q(1, 3), Q(1, 6)), (Q(2, 5), Q(1, 5)), (Q(1, 2), Q(1, 4))]:
        u = 1 - alpha - beta
        c = (1 - alpha) / u
        a = (1 - beta) / (u * c)
        weights = {(t, f): alpha**f.bit_count() * beta**t.bit_count()
                   * u**(n - t.bit_count() - f.bit_count()) for t, f in terms}
        assert sum(weights.values()) == 1
        for t in terms:
            total = 0
            for s in terms:
                controls += 1
                if live(s, t):
                    width = residual(s, t)[0].bit_count()
                    total += weights[s] * a**width * c**cost(s, t)
            assert total == 1
            exact += 1
    return controls, exact


def surviving(dnf, q, n):
    def false_on(x):
        return not any(x & a == a and not x & b for a, b in dnf)
    return any(false_on(x) for x in range(2**n) if live(q, (x, ~x)))


def long(dnf, q, w):
    return {t for t in dnf if live(q, t) and residual(q, t)[0].bit_count() > w}


def sharing():
    n = 6
    edges = [(1 << a | 1 << (a+1), 0) for a in range(0, n, 2)]
    dnfs = [set(pair) for pair in combinations(edges, 2)]
    assert all(surviving(d, (0, 0), n) for d in dnfs)
    # A surviving column can lose all its long terms when only ones are pinned.
    q = (0b010101, 0)
    for d in dnfs:
        assert long(d, (0, 0), 1) == d
        assert surviving(d, q, n) and not long(d, q, 1)
    # All columns are true on words with at most one zero.
    assert all(not surviving(d, (63 ^ (1 << i), 1 << i), n)
               for d in dnfs for i in range(n))
    # Add negative literal occurrences and permit loss of viability.
    terms = signed(n)
    dnfs += [{(7, 8), (48, 1), edges[0]}, {(10, 4), (40, 16), edges[0]}]

    def pool(s, w):
        return {k for k, d in enumerate(dnfs) if surviving(d, s, n) and long(d, s, w)}

    pairs = changed = multi = 0
    names = set.union(*dnfs)
    for w in range(3):
        lookup = {s: pool(s, w) for s in terms}
        for s in terms:
            r = lookup[s]
            for t in names:
                if not live(s, t):
                    continue
                new = join(s, t)
                carriers = {k for k in r if t in long(dnfs[k], s, w)}
                assert lookup[new] <= r - carriers
                assert cost(s, new) == cost(s, t)
                pairs += 1
                changed += len(lookup[new]) < len(r)
                multi += len(carriers) > 1
    return pairs, changed, multi


def scale_checks():
    # The finite bound and the asymptotic expression are evaluated in log units.
    # These are floating-point diagnostics. No numerical inequalities enter Lean.
    for p in (0.1, 0.25, 1/3, 0.4, 0.49):
        def ratio(x):
            return -log(1-x) / log((1-x)/x)
        target = 2 + ratio(p)
        estimates = []
        for l in (512, 2048, 8192, 32768, 131072, 524288):
            d = 1/l
            cap = (target+1)*l
            g = ratio(p-8*d)
            cost = log(8*cap/d**3) - log(1-p+8*d)
            estimates.append((2*l + g*(l-log(2*cap/d)) - cost)/l)
        assert estimates == sorted(estimates)
        assert estimates[-1] < target
        print("low fraction", round(p, 4), "lower", round(estimates[-1], 6),
              "target", round(target, 6))


if __name__ == "__main__":
    print("term-restriction pairs and exact moments", *pricing(5))
    print("extensions, losses, shared terms", *sharing())
    scale_checks()
