"""Check every deletion choice on all set systems over three rows."""

from functools import lru_cache
from itertools import product


def positions(mask):
    return [i for i in range(mask.bit_length()) if mask >> i & 1]


def weight(w, t):
    return sum(w[i] for i in positions(t))


def verify(tests):
    edges = [i+1 for i in positions(tests)]

    def private(t):
        return all(any(t & e == 1 << i for e in edges) for i in positions(t))

    def cost(w):
        return max((min((weight(w, e) for e in edges if e >> i & 1),
                        default=100) for i, u in enumerate(w) if u), default=0)

    @lru_cache(None)
    def plans(w):
        if not any(w):
            return [()]
        active = [e for e in edges if weight(w, e)]
        result = []
        for t in range(1, 8):
            cols = positions(t)
            if not all(w[i] for i in cols) or not private(t) or not all(t & e for e in active):
                continue
            step = min(w[i] for i in cols)
            next_w = tuple(v - step*(t >> i & 1) for i, v in enumerate(w))
            assert cost(next_w) + step <= cost(w)
            result += [(t,)*step + q for q in plans(next_w)]
        return result

    checked = unbalanced = 0
    for w in product(range(4), repeat=3):
        b = cost(w)
        if b == 100 or not b:
            continue
        assert plans(w)
        for layers in plans(w):
            assert len(layers) <= b
            assert all(sum(t >> i & 1 for t in layers) == v for i, v in enumerate(w))
            for e in edges:
                visits = [(t & e).bit_count() for t in layers]
                active = [int(x > 0) for x in visits]
                assert active == sorted(active, reverse=True)
                excess = sum(max(0, x-1) for x in visits)
                assert weight(w, e) == sum(active)+excess
                unbalanced += weight(w, e) == b and excess > 0
            checked += 1
    return checked, unbalanced


def main():
    a, b = zip(*(verify(t) for t in range(128)))
    print(sum(a), "ordered decompositions,", sum(b), "unbalanced tight tests")

    # Three rows, each pair a test. Any pair is private, but the
    # barycenter of the three private indicators has load 4/3 everywhere.
    assert all(any(e & t == (1 << i) for e in (3, 5, 6))
               for t in (3, 5, 6) for i in positions(t))
    assert min(weight((2, 2, 2), e) for e in (3, 5, 6)) > 3


if __name__ == "__main__":
    main()
