"""Direct cross counts, a failing relaxation, and an exact large-parameter comparison."""

from fractions import Fraction


def blocks(family, r):
    active = set(family)
    all_sets = range(16)
    while active:
        def score(t):
            return r**t.bit_count() * sum(x & t == t for x in active)
        t = max(all_sets, key=score)
        members = {x for x in active if x & t == t}
        residuals = [x & ~t for x in members]
        for s in all_sets:
            assert r**s.bit_count() * sum(x & s == s for x in residuals) <= len(members)
        yield t, members
        active -= members


def small():
    tested = fail = positive = 0
    for word in range(1, 1 << 15):
        family = [x for x in range(1, 16) if word >> (x-1) & 1]
        if not all(x & y for x in family for y in family):
            continue
        tested += 1
        for r in (1, 2, 4):
            clusters = list(blocks(family, r))
            mass = sum(len(a) for _, a in clusters)
            assert mass == len(family)
            overlaps = extra = misses = total = 0
            for b, a in clusters:
                for c, d in clusters:
                    free = sum(not x & c for x in a) * sum(not y & b for y in d)
                    hits = 0
                    for x in a:
                        for y in d:
                            overlaps += (x & y).bit_count()
                            extra += (x & y & ~(b | c)).bit_count()
                            hits += bool(x & y & (b | c))
                    assert hits + free == len(a)*len(d)
                    misses += free
                total += sum((x & ~b).bit_count() for x in a)
            assert overlaps == sum(sum(x >> i & 1 for x in family)**2 for i in range(4))
            assert 4*extra >= total**2
            assert overlaps >= mass**2 - misses + extra
            fail += 2*misses > mass**2
            positive += total > 0
    assert fail and positive
    print(tested, "intersecting families", positive, "positive residuals", fail, "failed relaxations")


def nonvacuous():
    # q = 2^e, n = q^q, u = n/q, m = 3q^2/2. Work only with coefficients.
    e, p = 2**22, 128
    t = 2*e + 1
    r = p * (2*(2*t+1)**2)**2
    # d = 128q and l = 15q/16. The sum of binomial coefficients below l
    # is at most q^l (1+1/q)^m <= q^l 2^(3q). Bound p by 2^(7q).
    gap = e - (7 + 128*r.bit_length() + 15*e//16 + 3)
    assert gap >= 7  # shortBudget/n <= 2^(-7q) <= 1/p
    retained = 1 - Fraction(3, 256) - Fraction(1, p)
    excess = (1-Fraction(1, p))*Fraction(3, 2)*retained**2 + (
        Fraction(15, 16)*(retained-Fraction(1, p)))**2 - Fraction(9, 4)
    assert excess > 0
    print("exponent slack per q", gap, "normalized contradiction", excess)


if __name__ == "__main__":
    small()
    nonvacuous()
