"""Compare exact integer totals and all one-bit marginals. Run with Python 3.10+."""
from math import prod
from platform import python_version
from statistics import median
from time import perf_counter_ns

from witness import Code


def direct(w):
    # All labels are distinct and in the sum. No work for copies or pins.
    n = len(w)
    total = 0
    ones = [0]*n
    for z in range(1 << n):
        if z.bit_count() % 3:
            continue
        v = prod(pair[(z >> i) & 1] for i, pair in enumerate(w))
        total += v
        while z:
            i = (z & -z).bit_length()-1
            ones[i] += v
            z &= z-1
    return total, tuple((total-v, v) for v in ones)


def repeated(code, w):
    total = code.total(w)
    ones = [code.total(w, {i: 1}) for i in range(len(w))]
    return total, tuple((total-v, v) for v in ones)


def measure(fn):
    runs = 1

    def batch():
        begin = perf_counter_ns()
        for _ in range(runs):
            fn()
        return perf_counter_ns()-begin

    while batch() < 12_000_000:
        runs *= 2
    return median(batch() for _ in range(5))/(runs*1000)


def main():
    print("Python", python_version(), "median microseconds")
    print("labels total_bits two_pass direct direct_ratio repeat repeat_ratio")
    for n in (0, 1, 2, 4, 8, 12, 16, 32, 64, 128, 256, 512):
        code = Code(tuple((j, 0) for j in range(n)), (1,)*n)
        weights = tuple((1+j % 3, 1+j % 5) for j in range(n))
        fast = code.marginals(weights)
        if repeated(code, weights) != fast or (n <= 16 and direct(weights) != fast):
            raise AssertionError(n)
        shared = measure(lambda: code.marginals(weights))
        rerun = measure(lambda: repeated(code, weights))
        if n <= 16:
            slow = measure(lambda: direct(weights))
            reference = f"{slow:.2f} {slow/shared:.2f}"
        else:
            reference = "- -"
        print(n, fast[0].bit_length(), f"{shared:.2f}", reference, f"{rerun:.2f} {rerun/shared:.2f}")


if __name__ == "__main__":
    main()
