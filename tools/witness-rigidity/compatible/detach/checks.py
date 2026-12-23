"""Direct letter tests and independent controls for exact deletion."""
from itertools import product

T = range(3)
LETTERS = list(product(T, repeat=2))


def allowed(z):
    t, y = z
    return bool(t or not y)


def arc(s, z):
    t, y = z
    return (((y - s*t)**2 - t*t) % 3,)


def fan(s, z):
    t, y = z
    return ((1 + s*t)*t % 3, (1 + s*t)*y % 3)


def plus(a, b):
    return tuple((x+y) % 3 for x, y in zip(a, b))


def minus(a, b):
    return tuple((x-y) % 3 for x, y in zip(a, b))


def square(a):
    t, y = a
    return (t*t % 3, y*y % 3, t*y % 3)


def aggregate(a, b):
    return plus(square(a), square(b))


def check_models():
    for model, signs, expected in [(arc, T, 2), (fan, [1, 2], 4)]:
        for s in signs:
            a = {model(s, z) for z in LETTERS if allowed(z)}
            b = {model(s, z) for z in LETTERS if not allowed(z)}
            assert a.isdisjoint(b) and len(a) == expected
            diff = {minus(x, y) for x in a for y in a}
            cross = {minus(x, y) for x in a for y in b} | {minus(y, x) for x in a for y in b}
            assert diff == set(product(T, repeat=len(next(iter(a)))))
            assert cross == diff - {(0,) * len(next(iter(a)))}


def check_products():
    seen = set()
    bad = set()
    for a, b in product(LETTERS, repeat=2):
        (seen if allowed(a) and allowed(b) else bad).add(aggregate(a, b))
    assert seen.isdisjoint(bad) and len(seen) == 10
    assert len({square(a) for a in LETTERS if allowed(a)}) == 4
    # Block additivity alone does not give the product 4 * 4.
    # Now apply an invertible linear mixing of all six outputs.
    masks = [(), (0,), (1,), (0, 1)]
    images = {s: set() for s in masks}
    bad = set()
    for x, y, a, b in product(LETTERS, repeat=4):
        v = arc(1, x) + fan(2, y) + aggregate(a, b)
        mixed = tuple((w + sum(v)) % 3 for w in v)
        # 6 = 0 modulo 3, so subtracting the new sum inverts the mixing.
        assert tuple((w - sum(mixed)) % 3 for w in mixed) == v
        if not all(map(allowed, [x, y, a, b])):
            bad.add(mixed)
            continue
        for s in masks:
            if all((x, y)[i] == (0, 0) for i in s):
                images[s].add(mixed)
    assert images[()].isdisjoint(bad)
    assert [len(images[s]) for s in masks] == [80, 40, 20, 10]
    for s in masks:
        assert len(images[()]) == 2**(len(s) + (1 in s)) * len(images[s])
    print("Legal counts after freezing", [(s, len(images[s])) for s in masks])


if __name__ == "__main__":
    check_models()
    check_products()
