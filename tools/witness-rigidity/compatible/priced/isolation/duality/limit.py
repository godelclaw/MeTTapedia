"""Exact first appearances and integer checks for the two sampling bounds."""

from math import gcd, isqrt

from odd import prediction


def defect(t, h):
    # Evaluate independent tests against the two factors of the sum.
    # A row can stop as soon as its product cannot improve the answer.
    best = t
    l = 1
    while l < best:
        z = 1
        while z < h and l*z < best:
            if gcd(h, z) == gcd(2*t-l, t*h-z) == 1:
                best = l*z
                break
            z += 1
        l += 1
    return best


def records(limit):
    starts = {}
    count = 0
    for t in range(2, limit//4+1):
        for h in range(2, limit//(2*t)+1):
            d = defect(t, h)
            if t <= 50 and h <= 50:
                assert prediction(t, h)[0] == d
            value = 2*t*h, t, h
            starts[d] = min(starts.get(d, value), value)
            count += 1
    print("pairs", count)
    high = 0
    for value, d in sorted((v, k) for k, v in starts.items()):
        if d > high:
            print("record", d, "at (2tH, t, H)", value)
            high = d


def check_bounds():
    # Work with integer exponents without constructing 2^(2^m).
    limit = 16*(65536+22)
    prime = bytearray([1])*(limit+1)
    prime[:2] = bytes(2)
    for p in range(2, isqrt(limit)+1):
        if prime[p]:
            prime[p*p::p] = bytes((limit-p*p)//p+1)
    tests = 0
    for m in list(range(6, 4097)) + [8192, 16384, 32768, 65536]:
        pad = (m-1).bit_length()+6
        hi = m+pad
        lo = max(m-pad, 0)
        assert 8*hi*((1 << m)+1) <= 1 << hi
        if lo >= 7:
            assert 8*lo*(1 << lo) <= 1 << m
            tests += 1
        if m in [18, 256, 4096, 65536]:
            r = 16*hi
            w = (2*r**3) << prime[:r+1].count(1)
            print("m, lower, upper exponents", m, lo, hi+(w-1).bit_length())
    print("paired samples", tests)


if __name__ == "__main__":
    records(2**19)
    check_bounds()
