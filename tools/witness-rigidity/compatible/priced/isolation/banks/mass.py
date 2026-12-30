"""Direct checks of sharing, exposure and certificate compression."""

from itertools import combinations, product
from math import log


def signed(n):
    for p, q in product(range(1 << n), repeat=2):
        if not (p & q):
            yield p, q


def holds(t, x):
    return not t[1] & x and t[0] & x == t[0]


def check_wiring():
    # A query to the first bit determines which of two other sites to inspect.
    # A replay on the all-zero path can disagree off that path.
    n = 10
    tickets = [1, 3, 7, 4, 5, 1, 3, 1, 3, 2]

    def run(i, x):
        j = (i+1+(x >> i & 1)) % n
        return (x >> i & 1, x >> j & 1), (1 << i) | (1 << j)

    freq = [sum(w for j, w in enumerate(tickets) if run(j, 0)[1] >> i & 1)
            for i in range(n)]
    assert sum(freq) == sum(tickets)*2
    exact = 0
    for x in range(1 << n):
        change = sum(w for j, w in enumerate(tickets) if run(j, 0)[0] != run(j, x)[0])
        bound = sum(f for i, f in enumerate(freq) if x >> i & 1)
        assert change <= bound
        exact += change == bound
    assert 0 < exact < 1 << n
    print("path pairs, tight union bounds", 10*(1 << n), exact)


def check_mute():
    checks = 0
    for t in signed(5):
        for h in range(32):
            for x in range(32):
                assert holds(t, x & ~h) == (not t[0] & h and holds((t[0], t[1] & ~h), x))
                checks += 1
    print("signed fibers after muting", checks)


def check_certificates():
    n = 3
    total = shared = 0
    for pool in combinations(signed(n), 3):
        live = [sum(1 << i for i, t in enumerate(pool) if holds(t, x))
                for x in range(1 << n)]
        for k in (1, 2, 3):
            for layers in combinations(range(1, 8), k):
                accept = [all(c & h for c in layers) for h in live]
                if not accept[-1] or accept[0]:
                    continue
                low = min(x.bit_count() for x, a in enumerate(accept) if a)-1
                zeros = min(n-x.bit_count() for x, a in enumerate(accept) if not a)-1
                if not zeros:
                    continue
                for x in range(1 << n):
                    if n-x.bit_count() > zeros:
                        continue
                    chosen = {(c & live[x] & -(c & live[x])).bit_length()-1 for c in layers}
                    y = 0
                    for i in chosen:
                        y |= pool[i][0]
                    assert accept[y] and y.bit_count() > low and y | x == x
                    shared += len(chosen) < k
                eta = zeros/n
                alpha = 3*eta/4
                assert low*log(1/(1-alpha)) < k*log(1+4*len(pool)/k)
                total += 1
    assert shared and total
    print("circuits, repeated uses saved", total, shared)


def prices():
    for j in (1, 2, 4, 8, 16, 32, 64):
        t = 1024*4**j
        gap = log(1.5)/log(32*t)
        assert 0 < gap < 8/j
        print("j", j, "excess exponents", round(gap, 6), 8/j)


if __name__ == "__main__":
    check_wiring()
    check_mute()
    check_certificates()
    prices()
