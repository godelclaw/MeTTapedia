"""Check both sides of the transition to the maximum possible pair count."""
from math import comb


def main():
    interior = saturated = overshoots = 0
    for t in range(2, 13):
        for d in range(2*t+1, 120):
            for k in range(2*d//t+6):
                p = t*(d+k+1)//(t+1)
                m = min(d, p)
                target = m+comb(m, t)*(d-m+k)
                assert target == max(r+comb(r, t)*(d-r+k) for r in range(t, d+1))
                if p >= d:
                    saturated += 1
                    assert target == d+k*comb(d, t)
                    j = (d-1)//t
                    assert j <= k and t*(d+j+1)//(t+1) == d
                    overshoots += p+comb(p, t)*(d-p+k) > target
                else:
                    interior += 1
    assert min(interior, saturated, overshoots) > 0
    print(interior, "interior cases,", saturated, "saturated,", overshoots,
          "strict overestimates if the optimizer is allowed to exceed the budget")


if __name__ == "__main__":
    main()
