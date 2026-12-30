"""Exhaustive coupling, exact gains and the sharp support loss."""
from itertools import product


def tests(n):
    for p in range(1 << (1 << n)):
        if all(not p >> u & 1 or p >> (u & v) & 1
               for u in range(1 << n) for v in range(1 << n)):
            yield p


def check(n):
    masks = range(1 << n)
    cube = [(a, d) for a, d in product(masks, repeat=2) if not a & d]
    points = [1 << i for i in range(n)]
    families = list(tests(n))
    sees = {(u, p): sum(1 << j for j, (a, d) in enumerate(cube)
                        if p >> ((a & u) | (d & ~u)) & 1)
            for u in masks for p in families}
    pivots = {(p, i): [x | i for x in masks if p >> x & 1 and not (p >> (x | i) & 1)]
              for p in families for i in points}
    # Each line is represented by its word with a neutral at i.
    pivot_bits = {(p, i, u): sum(1 << j for j, (a, d) in enumerate(cube)
                                  if not (a | d) & i
                                  and ((a & u) | (d & ~u) | i) in pivots[p, i])
                  for p in families for i in points for u in masks}
    full = (1 << n) - 1
    eq = changes = sharp = checks = 0
    for p, q in product(families, repeat=2):
        score = [(sees[full, p] & sees[u, q]).bit_count() for u in masks]
        for i in points:
            for u in masks:
                if not i & u:
                    delta = (pivot_bits[p, i, full] & pivot_bits[q, i, u]).bit_count()
                    assert score[u | i] == score[u] + delta
                    changes += 1
        loss = score[full] - score[0]
        common = False
        for i in points:
            for e, f in product(pivots[p, i], pivots[q, i]):
                common = True
                lower = 1 << (n - (e | f).bit_count())
                assert loss >= lower
                sharp += loss == lower
                checks += 1
        assert (loss > 0) == common
        eq += loss == 0
    examples = 0
    for e, f in product(masks, repeat=2):
        if e & f:
            p = sum(1 << a for a in masks if not a & ~(e | f) and a & e != e)
            q = sum(1 << a for a in masks if a & f != f)
            same = (sees[full, p] & sees[full, q]).bit_count()
            opposite = (sees[full, p] & sees[0, q]).bit_count()
            assert same - opposite == 1 << (n - (e | f).bit_count())
            examples += 1
    print("sites, pairs, equal, switches, losses, sharp, examples",
          n, len(families)**2, eq, changes, checks, sharp, examples)


if __name__ == "__main__":
    for n in range(5):
        check(n)
