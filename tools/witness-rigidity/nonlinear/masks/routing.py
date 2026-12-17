"""Independent finite tests for quadratic sparse-mask reconstruction."""
from itertools import combinations, product
from math import comb
from random import Random


def mark(x, y):
    return (x*x - (y-x)**2) % 3


def audit_table(table, n):
    masks = [sum(1 << slot for slot in set(row)) for row in table]
    total = 0
    for t in range(1, n+1):
        for rows in combinations(masks, t):
            union = 0
            for row in rows:
                union |= row
            assert union.bit_count() > t
            total += 1
    return total


def assignment(table, active):
    occupants = {}

    def add(group, seen):
        for slot in table[group]:
            if slot in seen:
                continue
            seen.add(slot)
            if slot not in occupants or add(occupants[slot], seen):
                occupants[slot] = group
                return True
        return False

    for group in active:
        assert add(group, set())
    return occupants


def encode(table, slots, b, x, y):
    data = [mark(a, u) for a, u in zip(x, y, strict=True)]
    assert set(data) <= {0, 1}
    selected = [[0]*len(row) for row in table]
    payload = [[0]*b for _ in range(slots)]
    active = sorted({i//b for i, t in enumerate(data) if t})
    for slot, group in assignment(table, active).items():
        selected[group][table[group].index(slot)] = 1
        payload[slot] = data[group*b:(group+1)*b]
    return selected, payload


def verify(table, x, y, selected, payload):
    if any(v*(v-1) % 3 for row in selected + payload for v in row):
        return False
    if any(a*b % 3 for row in selected for a, b in combinations(row, 2)):
        return False
    b = len(payload[0])
    for i, (a, u) in enumerate(zip(x, y, strict=True)):
        g, j = divmod(i, b)
        value = sum(c*payload[slot][j] for c, slot in
                    zip(selected[g], table[g], strict=True))
        if (value-mark(a, u)) % 3:
            return False
    return True


def exhaustive():
    # Two groups, one choice, one shared slot with a two-bit payload.
    # This includes inputs where the slot is deliberately shared.
    table = [[0], [0]]
    vectors = list(product(range(3), repeat=4))
    total = 0
    for x, y in product(vectors, repeat=2):
        data = tuple(mark(a, u) for a, u in zip(x, y, strict=True))
        expected = 2 not in data and len({data[:2], data[2:]} - {(0, 0)}) <= 1
        found = False
        for a, b, c, d in vectors:
            ok = verify(table, x, y, [[a], [b]], [[c, d]])
            if ok:
                assert all(t or not u for t, u in zip(x, y, strict=True))
            total += 1
            found |= ok
        assert found == expected
    # Without the uniqueness constraint, doubling a true bit fakes -1.
    assert mark(0, 1) == 2
    assert not verify([[0, 1]], [0], [1], [[1, 1]], [[1], [1]])
    assert not verify([[0]], [0], [1], [[1]], [[2]])
    print("trit assignments", total)


def finite(n):
    rng = Random(n)
    groups, slots, d, b = 12*n, 3*n, 6, 24
    count = slots**(d*groups)
    bound = sum(comb(groups, t)*comb(slots, t)*t**(d*t)*slots**(d*(groups-t))
                for t in range(1, n+1))
    assert bound < count
    table = [[rng.randrange(slots) for _ in range(d)] for _ in range(groups)]
    total = audit_table(table, n)
    m = b*groups
    assert groups*d + slots*b == m//2
    for _ in range(60):
        x = [rng.randrange(3) for _ in range(m)]
        y = [0]*m
        for i in rng.sample(range(m), rng.randint(0, n)):
            x[i], y[i] = rng.randrange(1, 3), rng.randrange(1, 3)
        choice, payload = encode(table, slots, b, x, y)
        assert verify(table, x, y, choice, payload)
        # One invalid letter defeats the same witness, even if it is outside
        # the small matching chosen by the encoder.
        i = rng.randrange(m)
        x[i], y[i] = 0, 1
        assert not verify(table, x, y, choice, payload)
    # Dense obstruction at x=1. More distinct nonzero group patterns
    # than slots would have to be stored simultaneously.
    assert slots + 1 < 2**b
    patterns = [tuple((a >> j) & 1 for j in range(b)) for a in range(1, slots+2)]
    y = [v for word in patterns for v in word] + [0]*(m-b*len(patterns))
    assert len({tuple(mark(1, y[b*g+j]) for j in range(b)) for g in range(groups)}
               - {(0,)*b}) > slots
    print(m, "sites", m//2, "trits", total, "nonempty neighborhoods checked")


if __name__ == "__main__":
    exhaustive()
    for radius in range(1, 6):
        finite(radius)
