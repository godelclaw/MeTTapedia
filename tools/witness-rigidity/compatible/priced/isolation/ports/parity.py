"""Induced pairs, neighbor parity and the failure of ordinary matchings."""

from itertools import product


def subsets(s):
    t = s
    while t:
        yield t
        t = (t-1) & s
    yield 0


def marked(x, i):
    return x >> i & 1


def scan(word, slots):
    value = 0
    for j in slots:
        value ^= 1 if j is None else marked(word, j)
    return value


def allowed(d, y, x, nb):
    return all(not marked(y ^ d, i) or
               (marked(x, i) and scan(y, slots) != scan(d, slots))
               for i, slots in enumerate(nb))


def main():
    all_edges = list(product(range(3), range(3, 6)))
    tried = fails = induced = menus = 0
    for g in range(512):
        edges = [e for k, e in enumerate(all_edges) if marked(g, k)]
        nb = [[j if i == k else k for j, k in edges if i in (j, k)] for i in range(6)]
        masks = [sum(1 << j for j in row) for row in nb]
        slots = [row + [None]*(3-len(row)) for row in nb]
        odd = {w for w in range(64)
               if all((w & mask).bit_count() % 2 for i, mask in enumerate(masks) if marked(w, i))}
        for x in range(64):
            d = (11*x+g) % 64
            legal = not any(marked(x, i) and marked(x, j) for i, j in edges)
            solutions = {y ^ d for y in range(64) if allowed(d, y, x, slots)}
            assert solutions == {w for w in odd if not w & ~x}
            assert legal == (solutions == {0})
            menus += 1
        for t in subsets(g):
            support = sum((1 << i) | (1 << j)
                          for k, (i, j) in enumerate(all_edges) if marked(t, k))
            if support.bit_count() != 2*t.bit_count():
                continue
            pts = [((1 << i) | (1 << j)) for k, (i, j) in enumerate(all_edges) if marked(t, k)]
            subcube = {sum(p for i, p in enumerate(pts) if marked(z, i))
                       for z in range(1 << len(pts))}
            assert len(subcube) == 1 << len(pts)
            is_induced = all((support & mask).bit_count() == 1
                             for i, mask in enumerate(masks) if marked(support, i))
            assert is_induced == (subcube <= odd)
            induced += is_induced
            fails += not is_induced
            tried += 1

    assert not allowed(0, 3, 3, [[1, 1], [0, 0]])
    assert not allowed(0, 15, 15, [[2, 3], [2, 3], [0, 1], [0, 1]])
    assert 40401*1536 < (512*3//4-3*100)*768000
    print(menus, "graph inputs,", tried, "matchings,", induced, "induced,", fails, "failures")


if __name__ == "__main__":
    main()
