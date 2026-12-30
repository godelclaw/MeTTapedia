"""Verify the finite parameter choices and the two moments independently."""
from itertools import combinations


def budgets():
    tested = 0
    for b in (6, 12, 18):
        ell = b**2 + b
        d = ell**(b**3)
        unit = b**4 * d
        s = unit**2
        k = s * unit
        w = b**2 * d * s
        t = (b + 14) * b**3 * s
        assert k == b*b*w and k*k == s**3
        assert d*t == k + 14*b*w
        for h in (1, 2, 3):
            assert w * ell**h <= t*d*b**(2*(h - 1))
        for u in (b, b + 1, 2*b - 1, 100*b - 1):
            cap = u // b
            a = b*w*u
            assert u + cap <= w * cap
            assert 2*(u + s*cap) <= t*cap
            assert 4*d**3*k*u*b*u <= a*a
            assert (b+2)*b*w*u + a + d*t*cap <= d*t*u
            assert d*t + 8*b*w + 6*s + 1 <= (b+29)*b*w
            tested += 1
    print(f"{tested} exact parameter tests")


def moments(n):
    tested = missing = bad = 0
    for mask in range(1 << (1 << n)):
        rows = [r for r in range(1 << n) if (mask >> r) & 1]
        cols = [{r for r in rows if (r >> i) & 1} for i in range(n)]
        if any(x == y or not x & y for x, y in combinations(cols, 2)):
            continue
        tested += 1
        u = max(map(int.bit_count, rows))
        base = min(cols, key=len)
        z = [len(c) - len(base) for c in cols]
        supports = [base & c for c in cols]
        assert sum(len(s) - 1 for s in supports) + n <= u * len(base)
        assert sum(z) + n * len(base) <= len(rows) * u
        for i, x in enumerate(cols):
            for j, y in enumerate(cols):
                if x < y:
                    assert supports[i] <= supports[j] and z[i] < z[j]
                    missing += 1
        high = max(map(len, cols))
        bad += sum(max(0, len(c)-high) for c in cols) + n*high > len(rows)*u
    print(f"{tested} families on {n} objects, {missing} missing directions, "
          f"{bad} rank budget failures with a largest column")
    return bad


if __name__ == "__main__":
    budgets()
    assert sum(moments(n) for n in range(2, 5)) > 0
