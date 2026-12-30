"""Directly test the correction using modest prime labels."""

from math import factorial, isqrt

from spectrum import direct


def primes(k):
    for p in range(k+1, k*k+1):
        if all(p % q for q in range(2, isqrt(p)+1)):
            yield p


def small(k):
    # Solve one congruence at a time and keep the least positive lift.
    labels = primes(k)
    t, m = 0, 1
    for i in range(1, k):
        p = next(labels)
        t += m*((i-2*t)*pow(2*m, -1, p) % p)
        m *= p
    if t <= k:
        t += m
    b = factorial(k)*(2*t-k)
    h = b*pow(t*b, -1, m)
    assert k < t and 2 <= h and 2*t*h <= k**(8*k)
    assert direct(t, h, k) == (k, k, 1)
    return t, h


if __name__ == "__main__":
    for k in range(3, 257):
        t, h = small(k)
        if k in [3, 5, 64, 128, 256]:
            print("correction and combined bit length", k, (2*t*h).bit_length())
