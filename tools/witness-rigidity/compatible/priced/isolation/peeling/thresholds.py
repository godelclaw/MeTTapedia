"""Direct threshold tests and exact normalized distances in larger dimensions."""
from fractions import Fraction
from math import comb
from peeling import subsets, close


def test(n):
    whole = range(2**n)
    s = len(whole)-1
    for k in range(n):
        f = {d for d in whole if not d or d.bit_count() > k}
        loss = len(whole)-sum(sum(not a & d for d in f)
                              for a in whole if all((e & a).bit_count() != 1 for e in f))
        reachable = {y for y in whole if close(s ^ y, f) == s}
        assert reachable == {y for y in whole if y.bit_count() <= n-k}
        assert loss == len(reachable)-len(f) == comb(n, k)-1
        costs = [len(f ^ set(subsets(r))) for r in whole]
        assert min(costs) == min(len(f)-1, len(whole)-len(f))
        if k == n//2 and n >= 2:
            assert min(costs) == (2**(n-1)-1 if n % 2 else (2**n-comb(n, k))//2)
    print("sites, thresholds, all distances", n, n, len(whole)*n)


def central(n):
    c = comb(n, n//2)
    d = 2**(n-1)-1 if n % 2 else (2**n-c)//2
    loss = c-1
    assert 2**n <= 2*d+c+2
    # Compare squares with an elementary rational lower bound on pi.
    assert Fraction(333*n, 848) <= (Fraction(d, loss)+2)**2
    return float(Fraction(d*d, loss*loss*n))**0.5


if __name__ == "__main__":
    for n in range(1, 10):
        test(n)
    for n in [*range(2, 1025), 4095, 4096, 16383, 16384, 65535, 65536]:
        ratio = central(n)
        if n in (3, 4, 1023, 1024) or n > 1024:
            print("sites, distance / (excess * sqrt(sites))", n, f"{ratio:.8f}")
