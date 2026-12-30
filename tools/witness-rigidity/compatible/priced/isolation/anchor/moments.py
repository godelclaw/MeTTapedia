"""Exercise the incidence inequality and the choice of site types."""
from itertools import combinations, product


def slack(k, u, n, d):
    return 3 * k * k * u + 3 * d * n - 4 * k * n - 2 * k * d * u


def moments():
    count = tight = 0
    for k in range(1, 41):
        for u in range(1, 16):
            for n in range((k*u + 1)//2, k*u + 1):
                for d in range((n + u - 1)//u, k*k*u//n + 1):
                    gap = slack(k, u, n, d)
                    assert gap >= 0
                    if not gap:
                        assert (n == k*u and d == k) or (2*n == k*u and d == 2*k)
                        tight += 1
                    count += 1
    assert slack(3, 1, 1, 9) < 0
    print(f"{count} moment instances, {tight} equalities")


def typing():
    # Supports repeat, with some sites carrying much more weight than others.
    sites = range(5)
    supports = [s for h in range(1, 4) for s in combinations(sites, h)]
    supports += [(0, 1, 2)] * 27 + [(3, 4)] * 8
    for r in (3, 5, 9):
        lost = [sum(len({a[i] for i in s}) != len(s) for s in supports)
                for a in product(range(r), repeat=len(sites))]
        pair_sum = sum(len(s) * (len(s) - 1) // 2 for s in supports)
        assert r * sum(lost) <= pair_sum * len(lost)
        assert len(lost) * min(lost) <= sum(lost)
        print(f"{r} types, {len(lost)} assignments, "
              f"lost objects {min(lost)} to {max(lost)} of {len(supports)}")


if __name__ == "__main__":
    moments()
    typing()
