"""Independent finite tests for parity errors and certificate search."""

from itertools import product


def cylinders(n):
    for assignment in product((0, 1, None), repeat=n):
        free = sum(1 << i for i, b in enumerate(assignment) if b is None)
        base = sum(1 << i for i, b in enumerate(assignment) if b == 1)
        yield free, sum(1 << (base | x) for x in range(1 << n) if x & free == x)


def swap(table, step, low):
    return ((table & low) << step) | ((table >> step) & low)


def exhaustive(n):
    xs = range(1 << n)
    cube = (1 << len(xs)) - 1
    parity = sum(1 << x for x in xs if x.bit_count() % 2 == 0)
    cells = list(cylinders(n))
    steps = [1 << i for i in range(n)]
    low = [sum(1 << x for x in xs if x & b == 0) for b in steps]
    exact, transfers = 0, 0
    for f in range(cube + 1):
        shifted = [swap(f, b, m) for b, m in zip(steps, low)]
        safe = [cube ^ f ^ g for g in shifted]
        square = not any(s & swap(s, b, m) & (f ^ g) for s in safe
                         for b, m, g in zip(steps, low, shifted))
        transfer = all(not (a & f and a & ~f) or all(a & ~s for s in safe)
                       for _, a in cells)
        assert square == transfer
        transfers += transfer
        e = f ^ parity
        # The number of safe directions can exceed the dimension of a face.
        d = min(sum((s >> x) & 1 for s in safe) for x in xs)
        assert len(xs) * d <= e.bit_count() * (n + d)
        if d == 0 or len(xs) * d != e.bit_count() * (n + d):
            continue
        assert transfer
        masks = [[u for u, a in cells if u.bit_count() == d and a >> x & 1
                  and not (a & f and a & ~f)] for x in xs]
        if all(masks):
            exact += 1
            q, r = divmod(n, d)
            assert not r and not (q & (q + 1))
            for x in xs:
                if e >> x & 1:
                    assert len(masks[x]) == q
                    assert all(sum(bool(m & b) for m in masks[x]) == 1 for b in steps)
                else:
                    assert len(masks[x]) == 1
            for _, a in cells:
                joint = set.intersection(*(set(masks[x]) for x in xs if a >> x & 1))
                assert bool(joint) == (not (a & f and a & ~f))
    print(f"n={n} tables={cube+1} square={transfers} exact positive d={exact}")


def example(m, d):
    labels = [i for i in range(1, 1 << m) for _ in range(d)]
    n = len(labels)
    xs = range(1 << n)
    f = []
    errors = set()
    for x in xs:
        color = 0
        for i, c in enumerate(labels):
            if x >> i & 1:
                color ^= c
        if not color:
            errors.add(x)
        f.append((x.bit_count() % 2 == 0) ^ (color == 0))
    assert len(errors) * (n + d) == len(xs) * d
    saved = 0
    for x in xs:
        safe = [i for i in range(n) if f[x] == f[x ^ (1 << i)]]
        assert len(safe) == (n if x in errors else d)
        # Decide whether to leave the first d bits unread by trying all fills.
        start = (x >> d) << d
        if len(set(f[start:start + (1 << d)])) == 1:
            saved += d
        else:
            assert x not in errors
    assert saved == 2 * len(errors) * d
    print(f"m={m} d={d} n={n} errors={len(errors)} average={n-saved/len(xs)}")


if __name__ == "__main__":
    for length in range(1, 5):
        exhaustive(length)
    for parameters in [(2, 1), (2, 3), (3, 1), (3, 2), (4, 1)]:
        example(*parameters)
