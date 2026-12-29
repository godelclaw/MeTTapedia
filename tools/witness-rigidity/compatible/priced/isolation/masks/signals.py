"""Compare the contraction tests, marginal tests and local response span modulo 2."""
from itertools import product

from masks import masks, bad_pair, mix


def bit(n, c, z):
    return 1 << (c * n + z)


def response(n, a, b):
    return sum(bit(n, c, mix(c, a, b)) for c in range(n))


def marginal_tests(n):
    for i in range(n.bit_length()-1):
        m = 1 << i
        for c, z in product(range(n), repeat=2):
            if not (c | z) & m:
                yield sum(bit(n, x, y) for x in (c, c | m) for y in (z, z | m))


def contractions(n, policies):
    base = sum(bit(n, 0, z) for z in range(n))
    for policy in policies:
        if bad_pair(policy) is None:
            yield base ^ sum(bit(n, c, z) for z, c in enumerate(policy))


def span(vectors):
    basis = {}
    for v in vectors:
        while v:
            i = v.bit_length()
            if i not in basis:
                basis[i] = v
                break
            v ^= basis[i]
    return list(basis.values())


def test(n, policies):
    # The two-site case can start directly with all 4^4 functions.
    if n == 4:
        policies = (p for p in policies if all((i ^ j) & ~(p[i] ^ p[j])
                                               for i in range(n) for j in range(i)))
        tests = [sum(bit(n, c, z) for z, c in enumerate(p)) ^ 15 for p in policies]
    else:
        tests = list(contractions(n, policies))
    equations = list(marginal_tests(n))
    generators = [response(n, a, b) for a, b in product(range(n), repeat=2)]
    dims = list(map(lambda vs: len(span(vs)), (generators, equations, tests)))
    assert dims[1] == dims[2] == n*n-dims[0] == len(span(tests+equations))
    assert all((u & v).bit_count() % 2 == 0 for u in generators for v in tests+equations)
    print(n, "words,", len(tests), "policies, dimensions", dims)
    if n == 4:
        linear = {0}
        for v in generators:
            linear |= {x ^ v for x in linear}
        def passes(d, rows):
            return all((d & row).bit_count() % 2 == 0 for row in rows)
        for d in range(1 << (n*n)):
            assert (d in linear) == passes(d, tests) == passes(d, equations)
        assert len(linear) == 512
        # The transposed rule z=(c₂,c₁) has constant total 1 but changes on an adaptive mask.
        transpose = sum(bit(n, c, ((c>>1)|((c&1)<<1))) for c in range(n))
        assert not passes(transpose, tests)


if __name__ == "__main__":
    test(4, product(range(4), repeat=4))
    test(8, masks())
