"""Cross-check essential coordinates on all partial words of a small test."""

from itertools import product

from views import answer


def main():
    # The six second-word columns with parity attached form a basis.
    # This small test checks support recovery, without the erasure promise.
    columns = (0, 1, 2, 4, 8, 16)
    accepted = []
    for bits in range(512):
        total = 0
        for j, v in enumerate(columns, start=3):
            if bits & (1 << j):
                total ^= 32 | v
        if answer(bits & 7, total):
            accepted.append(bits)
    assert all(bits.bit_count() % 2 == 0 for bits in accepted)
    live = {}
    dead = set()
    count = 0
    for pattern in product((-1, 0, 1), repeat=9):
        known = sum(1 << i for i, t in enumerate(pattern) if t != -1)
        value = sum(1 << i for i, t in enumerate(pattern) if t == 1)
        completions = [bits for bits in accepted if bits & known == value]
        if not completions:
            dead.add(known)
            continue
        count += 1
        table = {bits & ~known for bits in completions}
        for i in range(9):
            if known & (1 << i):
                table |= {v ^ (1 << i) for v in table}
        key = frozenset(table)
        assert live.setdefault(key, known) == known
        witness = min(key)
        for i in range(9):
            assert ((witness ^ (1 << i)) in key) == bool(known & (1 << i))
    assert len(dead) > 1
    print(len(accepted), "accepting words,", count, "extendible histories,",
          len(live), "nonempty residuals,", len(dead), "masks with a dead history")


if __name__ == "__main__":
    main()
