"""Reconstruct the numerical certificate from local coefficients over the rationals."""
from fractions import Fraction as F
from itertools import product


def certificate():
    # Coordinates are live, active, nonlive with at most one active neighbor,
    # at least two active neighbors,
    # split occupied arcs, error. active can be eliminated by 179r <= l+2e.
    edge = (F(41, 10)*200, 550*200, 550*2, 0, F(1, 20), 53706)
    star = (1500, 1400000, 0, 37500, 0, 2*388800)
    l, r, y, s, w, err = (1700*u + 100*v for u, v in zip(edge, star))
    l += F(r, 179)
    err += F(2*r, 179)
    assert l <= 3400000 and max(y, s) <= 3750200
    assert w*400 == 34000 and err <= 200000000
    # The internal edge count already charges live repeated sites.
    repeated = max(680000 + 2*l, 2*y, 2*s)
    assert repeated == 7500000
    # Check that separately bounding y and s by the same budget would fail.
    room = 3400*43 - 66768 - F(200000000, 10**6)
    assert room < 2*(s+y)/100
    assert room < repeated/F(94)
    assert room > F(7500400, 95)
    return room - F(7500400, 95), room - F(7500400, 100)


def scaling():
    checks = 0
    for b, c, z, factor in product([0, 1, 2, 120, 10**30], [0, 1, 19, 10**6],
                                 [1, F(9, 8), 3, 10**20], [1, F(11, 10), 123]):
        t = 10**6 * (b*b + 1)
        n = F(2*10**6 * t*t * (c+1)) * z * factor
        e, theta = n/t, F(1, 300000*t)
        assert e >= max(z, c*z) and 10**6*b*b*e <= n
        assert theta*179 <= F(1, 2)
        assert 128164*theta*theta*n + 2*z <= theta*e
        checks += 1
    return checks


if __name__ == "__main__":
    print("Margins per vertex (95, 100)", *certificate())
    print("Scale checks", scaling())
