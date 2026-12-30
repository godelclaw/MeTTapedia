"""Integer comparisons for the doubled-site construction."""


def check(b):
    k = b.bit_length()
    q = 2**k
    d = k + 2 * q
    n = b + k + 500 * d
    states = n * (8 * q * q) + b + 2
    assert b < q <= 2 * b
    assert n + b <= 2503 * b
    assert states <= 80200 * b**3
    # Cancel 2^b before doing arithmetic.
    assert 2 * states <= 321 * (25 * d + 1) * q**2
    return 2 * states > 320 * (25 * d + 1) * q**2


def main():
    cases = set(range(1, 10001))
    cases.update(2**j + k for j in range(1, 1025) for k in (-1, 0, 1))
    failed = sum(check(b) for b in cases)
    assert 0 < failed < len(cases)
    print(len(cases), "verified,", failed, "without enough margin for 320")


if __name__ == "__main__":
    main()
