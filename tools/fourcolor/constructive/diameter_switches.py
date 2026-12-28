"""Crossing paths and all three reversible diameter switches at one field.

Run with ordinary Python 3 and assertions enabled. Check the same sphere
and the same initial field throughout. No search for a repair is needed.
"""

from phase_contacts import START, exterior
from triangle_contacts import component, fills, proper, switch


WORDS = ("012012", "312012", "212013", "012013", "021013", "021012")
# Each difference is XOR. Give the first site in one run, a site in
# the other run, then two sites in the complementary colour pair.
STEPS = ((3, 0, 3, 1, 4), (1, 0, 2, 1, 3), (2, 0, 2, 1, 4),
         (3, 1, 4, 0, 3), (1, 5, 1, 0, 2), (3, 1, 4, 0, 3))
AXES = (0, 2, 4)


def through(g, p, s):
    return (s + 3) % 6 in component(g, p, s, 3)


def bits(g, p):
    return tuple(int(through(g, p, s)) for s in AXES)


def circuit(g, p, s):
    def position(i):
        return (i + s) % 6

    def colour(x):
        return (x - s // 2) % 3 if x != 3 else 3

    def read(w, f):
        assert all(f[position(i)] == colour(int(x)) for i, x in enumerate(w))

    read(WORDS[0], p)
    back = through(g, p, s)
    fields = [p]
    for r in (reversed(range(6)) if back else range(6)):
        a, i, k, j, l = STEPS[r]
        d = colour(a) ^ colour(0)
        if back or r:
            x = position(j)
            assert position(l) in component(g, p, x, p[x] ^ d)
        v = position(i)
        p, part = switch(g, p, v, p[v] ^ d)
        assert position(k) not in part
        read(WORDS[r if back else (r+1) % 6], p)
        fields.append(p)
    assert through(g, p, s) != back
    return fields


def replay():
    layers = START + (("11111", "32032"), ("11111", "10320"),
                      ("10110", "321"), ("111", "213"))
    full, g, _ = exterior(layers, "0", {5: 27, 6: 48, 7: 12, 9: 1})
    p = tuple(map(int, "012012312320312132301023103203021012310232031210230103"
                       "1013103023123203232121031010302"))
    assert len(p) == len(g) and proper(g, p) and not fills(p)
    assert bits(g, p) == (0, 1, 1)
    common = component(g, p, 2, 3) & component(g, p, 4, 3)
    assert common and all(v >= 6 and p[v] == 3 for v in common)
    for s, expected in zip(AXES, ((1, 0, 0), (0, 0, 0), (0, 0, 0))):
        path = circuit(g, p, s)
        assert bits(g, path[-1]) == expected
        assert circuit(g, path[-1], s) == path[::-1]
        print("diameter", s, bits(g, p), "->", expected, "and back")
    q, _ = switch(g, p, 0, 1)
    r, _ = switch(g, q, 0, 3)
    patch = (1, 3, 0)
    assert r[:6] == (3, 0, 2, 0, 1, 2)
    assert patch in fills(r) and proper(full, r + patch)
    print(len(full), "vertices, two switches and a complete colouring")


if __name__ == "__main__":
    replay()
