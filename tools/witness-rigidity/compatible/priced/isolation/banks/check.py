"""Check the bank and the exact error by enumerating a small deterministic design."""

from itertools import product


def design():
    # A perfect matching for each nonzero displacement in the three-cube.
    return [[(i, i ^ j) for i in range(8) if i < (i ^ j)] for j in range(1, 8)]


def subsets(n):
    for w in range(1 << n):
        yield {j for j in range(n) if (w >> j) & 1}


def small():
    bank = design()
    covers = 0
    count = trials = wrong = 0
    for active in subsets(8):
        rejected = [any(i in active and j in active for i, j in pairs) for pairs in bank]
        if len(active) > 4:
            assert all(rejected)
        if len(active) <= 2:
            assert 4 * sum(rejected) < len(bank)
        if len(active) == 4 and not all(rejected):
            covers += 1
        # Witness 0 is common. Individual and pair names have separate addresses.
        witnesses = {0} | {1 + i for i in active}
        positive = []
        for c, pairs in enumerate(bank):
            col = {0}
            for p, pair in enumerate(pairs):
                w = 9 + 4 * c + p
                col.add(w)
                if set(pair) <= active:
                    witnesses.add(w)
            positive.append(col)
        assert [len(witnesses & col) != 1 for col in positive] == rejected
        err = 0
        for seq in product(range(8), repeat=3):
            i = next((i for i in seq if i in active), None)
            for fallback in positive:
                col = fallback if i is None else {1 + i}
                err += len(col & witnesses) != 1
        assert err == sum(rejected) * (8 - len(active)) ** 3
        assert 4 * err <= len(bank) * 8 ** 3
        count += 1
        trials += len(bank) * 8 ** 3
        wrong += err
    assert covers > 0
    return count, trials, wrong, covers


def parameters():
    checks = 0
    for m in range(14, 201):
        n = 2 ** m
        g = 8 * n // m
        k = 4 * g
        assert 7 * n <= g * m <= 8 * n
        assert 3 * n <= (m - 3) * g - k
        assert 2 * n + 1 < 3 * n and k.bit_length() + 3 * n <= 8 * n
        for j in range(1, 81):
            h = m // j + 1
            slots = (256 ** h) * 8 * n
            bits = 9 + 2 * m + 8 * h
            assert k * slots + 1 + 200 * n <= 2 ** bits
            assert j * bits <= 17 * j + (2 * j + 8) * m
            assert slots * 2 ** (m - 3) <= (256 * 2 ** (2 * j)) ** h
            checks += 1
    return checks


if __name__ == "__main__":
    print("active sets, trials, errors, boundary escapes", *small())
    print("parameter combinations", parameters())
