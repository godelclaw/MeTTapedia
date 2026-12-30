"""Direct tests of the skew extraction and residual rewriting on small truth tables."""

from math import comb


def bits(mask):
    while mask:
        yield mask & -mask
        mask &= mask - 1


def split(terms, positive, a, b):
    frozen, pairs = [], []
    while True:
        for term in terms:
            covered = [t for t in positive if not t & term]
            if len(covered) >= 2:
                x, y = covered[:2]
                frozen.append(term)
                pairs.extend([(term | next(bits(y & ~x)), x), (term, y)])
                positive.difference_update(covered)
                break
        else:
            break

    owner = {t: next(e for e in terms if not t & e) for t in positive}
    pairs.extend((e, t) for t, e in owner.items())
    for i, (e, t) in enumerate(pairs):
        assert not e & t and e.bit_count() <= a + 1 and t.bit_count() == b
        assert all(e & other for _, other in pairs[i + 1:])
    assert len(pairs) == 2 * len(frozen) + len(owner) <= comb(a + b + 1, b)
    return frozen, owner


def compress(owner, a, b, c):
    v = min(a, 1 + c // b)
    rows = dict(owner)
    result = []
    imperfect = 0
    while rows:
        for x, e in rows.items():
            missing = sum((x ^ p ^ q) not in rows for p in bits(x) for q in bits(e))
            charge = a - e.bit_count() + missing
            if charge >= v:
                continue
            q = next(q for q in bits(e) if all((x ^ p ^ q) in rows for p in bits(x)))
            new = e
            for p in bits(x):
                new |= rows[x ^ p ^ q]
            new &= ~(x | q)
            assert new.bit_count() <= a + c
            result.append(new)
            imperfect += charge > 0
            del rows[x], rows[x ^ next(bits(x)) ^ q]
            break
        else:
            break
    assert 2 * len(result) + len(rows) == len(owner)
    return result + list(rows.values()), imperfect


def check(n, b, widths):
    a = n - b
    pool = [e for e in range(1 << n) if e.bit_count() in widths]
    tests = [t for t in range(1 << n) if t.bit_count() <= b]
    top = [t for t in tests if t.bit_count() == b]
    truth = [sum(1 << t for t in tests if not t & e) for e in range(1 << n)]

    def table(terms):
        value = 0
        for e in terms:
            value |= truth[e]
        return value

    mixed = imperfect = 0
    for word in range(1 << len(pool)):
        terms = [pool[i.bit_length() - 1] for i in bits(word)]
        old = table(terms)
        frozen, owner = split(terms, {t for t in top if old >> t & 1}, a, b)
        mixed += bool(frozen and owner)
        for c in range(0, b * a, b):
            result, count = compress(owner, a, b, c)
            assert table(frozen + result) == old
            imperfect += count
    print(n, b, widths, 1 << len(pool), "families", mixed, "mixed", imperfect, "imperfect")
    return mixed, imperfect


def main():
    stats = [check(*case) for case in [(4, 2, (1, 2)), (5, 2, (1, 3)),
                                        (5, 3, (1, 2)), (6, 2, (4,))]]
    assert all(map(sum, zip(*stats)))


if __name__ == "__main__":
    main()
