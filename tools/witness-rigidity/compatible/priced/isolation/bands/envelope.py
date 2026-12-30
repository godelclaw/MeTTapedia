"""Exercise integer band prices, the discrete integral and the optimum."""
from decimal import Decimal, localcontext


def fee(x):
    return (Decimal(2).sqrt() - (1 + x).sqrt()) ** 2


def check():
    root = Decimal(2).sqrt()
    area = (8 * root - 11) / 6
    slope = (Decimal(1) / 4 + area).sqrt()
    assert 1 < 2 * slope < Decimal("1.1")
    tol = Decimal("1e-38")
    prices = grids = 0
    for b in (21, 22, 53, 101):
        for u in (b, b + 1, 2 * b - 1, 1000):
            z = b * b * u
            for i in range(101):
                x = Decimal(i) / 100
                f = fee(x)
                exact = z * (root / (1 + x).sqrt() - 1)
                j = int(exact)
                for n in {0, 1, z - 1, z, j, j + 1, z // 2, z * i // 100}:
                    p = (2 * n * b * b + z + n - 1) // (z + n)
                    assert (p - 1) * (z + n) < 2 * n * b * b <= p * (z + n)
                    assert p * u <= (1 + x) * n + f * z + u
                    prices += 1
                gap = (1 + x) * exact + f * z - 2 * exact * z / (exact + z)
                assert abs(gap) <= tol
    for w in range(1, 401):
        for shift in (0, 1, 6):
            den = 7 * w + shift
            delta = Decimal(7) / den
            left = delta * sum(fee(Decimal(j * 7) / den) for j in range(w + 1))
            assert area - tol <= left <= area + delta + tol
            grids += 1
    # Maximize the rescaled unrounded cost numerically without its derivative.
    def cost(a, x):
        return x + a * (1 - x * x) + area / a
    xs = [Decimal(j) / 10000 for j in range(10001)]
    peak = max((cost(slope, x), x) for x in xs)
    assert 0 < 2 * slope - peak[0] < Decimal("1e-8")
    assert abs(peak[1] - 1 / (2 * slope)) < Decimal("0.0001")
    for a in (slope - Decimal("0.001"), slope + Decimal("0.001")):
        assert max(cost(a, x) for x in xs) > 2 * slope
    print(f"{prices} rounded prices, {grids} grids, peak at {peak[1]}, "
          f"coefficient {2 * slope:.12f}")


if __name__ == "__main__":
    with localcontext() as ctx:
        ctx.prec = 60
        check()
