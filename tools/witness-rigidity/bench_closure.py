"""End-to-end minimum degree comparisons. Run in a fresh process."""

from math import prod
from time import perf_counter

from check_closures import direct, get
from layer_closure import separators, slots


def trial(n, p, raw):
    layers = {k for k in range(n+1) if k % 5 in (0, 2)}
    peak = max(prod(a+1 for a, _ in slots(t, p)) for t in range(n, -1, -2))
    t0 = perf_counter()
    answers = separators(n, p, layers)
    t1 = perf_counter()
    nontrivial = [a for a in answers if a]
    assert len(nontrivial) == n + 1 - len(layers)
    assert all(a.evaluate(a.example) for a in nontrivial)
    print(f"n={n} p={p} max box={peak} cube={1 << n} "
          f"terms={sum(len(a.terms) for a in nontrivial)} "
          f"grid seconds={t1-t0:.6f}", end="")
    if raw:
        get.cache_clear()
        t2 = perf_counter()
        expected = direct(n, p, sum(1 << k for k in layers))
        t3 = perf_counter()
        assert tuple(a.degree if a else n+1 for a in answers) == expected
        print(f" full seconds={t3-t2:.6f} ratio={(t3-t2)/(t1-t0):.2f}")
    else:
        print()


if __name__ == "__main__":
    for n, p in ((2, 3), (6, 2), (8, 3), (10, 2), (10, 3), (11, 5)):
        trial(n, p, True)
    for n, p in ((31, 2), (53, 3), (80, 3)):
        trial(n, p, False)
