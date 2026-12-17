"""Audit the parity code, its obstructions and its affine outputs."""
from collections import Counter
from itertools import product

from check_filtration import signed_four
from check_petals import blocks, words, order, indicator_order
from sign_code import Extension, Obstruction, read, readings, synthesise


def direct(n, points):
    """Enumerate all 3^(n+1) affine rows, independently of the library builder."""
    legal = set()
    for a in product(range(3), repeat=n+1):
        col = tuple((a[0]+sum(c*((x >> j) & 1) for j, c in enumerate(a[1:]))) % 3
                    for x in points)
        if 2 not in col:
            legal.add(col)
    return legal


def connected(n, points):
    """Connectivity inside the domain on which all legal affine outputs are Boolean."""
    ext = set(range(1 << n))
    for a in product(range(3), repeat=n+1):
        if all(read(a, x) != 2 for x in points):
            ext = {x for x in ext if read(a, x) != 2}
    seen = {points[0]}
    todo = list(seen)
    while todo:
        x = todo.pop()
        for i in range(n):
            y = x ^ (1 << i)
            if y in ext and y not in seen:
                todo.append(y)
                seen.add(y)
    return set(points) <= seen


def check(n, table, legal):
    ans = synthesise(n, table)
    if isinstance(ans, Extension):
        assert len(ans.rows) <= len(table)
        out = {x: ans.word(n, x) for x in table}
        for x, y in out.items():
            assert y & ((1 << n)-1) == x
            assert ((-1)**y.bit_count()-table[x]) % 3 == 0
        assert order(table.items(), 3) == indicator_order(out.values(), 3)
        return True
    subset = set(ans.points)
    assert subset <= table.keys()
    assert sum(table[x] % 3 == 2 for x in subset) % 2 == 1
    idx = [j for j, x in enumerate(sorted(table)) if x in subset]
    assert all(sum(a[j] for j in idx) % 2 == 0 for a in legal)
    return False


def exhaustive():
    stats = Counter()
    for n in range(4):
        for mask in range(1, 1 << (1 << n)):
            points = [x for x in range(1 << n) if mask >> x & 1]
            legal = direct(n, points)
            rows = readings(n, points)
            assert len(rows) == len(legal)
            assert legal == {tuple(read(row, x) for x in points) for row in rows}
            conn = connected(n, points)
            stats["supports"] += 1
            stats["connected"] += conn
            for values in product((1, -1), repeat=len(points)):
                table = dict(zip(points, values))
                spare = isinstance(synthesise(n, table, copies_only=True), Extension)
                ok = check(n, table, legal)
                assert not spare or ok
                assert not conn or spare == ok
                stats["copy" if spare else "extra" if ok else "impossible"] += 1
    return stats


def quadratics():
    stats = Counter()
    cache = {}
    for table in signed_four():
        if len(table) >= 8:
            continue
        points = tuple(sorted(table))
        if points not in cache:
            cache[points] = direct(4, points)
        spare = isinstance(synthesise(4, table, copies_only=True), Extension)
        ok = check(4, table, cache[points])
        stats[len(table), "copy" if spare else "extra" if ok else "impossible"] += 1
    return stats


def difference(r):
    a, b = blocks([r, r])
    table = {x: (-1)**x.bit_count()*(1 if x & a else -1) for x in words([a, b])}
    assert order(table.items(), 3) == r
    cert = synthesise(2*r, table)
    assert isinstance(synthesise(2*r, table, copies_only=True), Obstruction)
    if r == 2:
        assert check(4, table, direct(4, sorted(table)))
    else:
        assert isinstance(cert, Obstruction)
        assert sum(table[x] == -1 for x in cert.points) % 2 == 1
        assert all(sum(read(c, x) for x in cert.points) % 2 == 0
                   for c in readings(2*r, sorted(table)))
    return cert


if __name__ == "__main__":
    print("All supports and signs", dict(exhaustive()))
    print("Four-bit quadratics below eight, up to scale", dict(quadratics()))
    for r in range(2, 6):
        print(r, difference(r))
