"""Exhaust small cyclic programs on a path of three sites with one free parity bit."""
from functools import cache
from itertools import product

legal = {0, 1, 2, 4, 5}
words = range(8)


def trace(machine, x):
    q, seen, twice, states = 0, 0, 0, 0
    marks, reads = [0], []
    mask = 0
    while q < 3:
        if states >> q & 1:
            return -1
        states |= 1 << q
        i, zero, one = machine[q]
        q = one if x >> i & 1 else zero
        bit = 1 << i
        mask |= bit
        if seen & bit:
            twice |= bit
        else:
            seen |= bit
            marks.append(q)
            reads.append(mask)
            mask = 0
    if q == 4:
        return None
    marks += [q]*(5-len(marks))
    reads += [mask]+[0]*(3-len(reads))
    return tuple(marks), tuple(reads), seen, twice


def agree(x, y, mask):
    return not (x ^ y) & mask


@cache
def inspect(histories):
    total = off = loops = retest = assigned = changed = 0
    yes = {x for x in words if isinstance(histories[x], tuple)}
    for mask, a in product(range(1, 8), range(2)):
        cell = {x for x in words if (x & mask).bit_count() % 2 == a}
        selected = yes & cell
        if not selected or not selected <= legal:
            continue
        total += 1
        off += not yes <= legal
        loops += any(histories[x] == -1 for x in cell)
        retest += any(histories[x][3] for x in selected)
        groups = {}
        for x in selected:
            sig, reads, visited, twice = histories[x]
            # Pick the lowest skipped site contributing to parity, if any.
            spare = mask & ~visited
            reserve = spare & -spare
            border = (reserve | reserve << 1 | reserve >> 1) & 7
            padded = tuple(t | border for t in reads)
            count = [sum(t >> i & 1 for t in padded) for i in range(3)]
            shared = sum(1 << i for i in range(3) if count[i] >= 2)
            assert not (shared & ~(twice | border))
            assert all((t & ~shared).bit_count() <= 1 for t in padded)
            assert all(z in legal for z in words if agree(x, z, visited | border))
            groups.setdefault((sig, reserve), {})[x] = padded
        for group in groups.values():
            for x, p, q in product(group, repeat=3):
                if x == p or x == q or p == q:
                    continue
                for i, j in product(range(4), repeat=2):
                    if i == j or any(k != i and not agree(x, p, t) or
                                     k != j and not agree(x, q, t)
                                     for k, t in enumerate(group[x])):
                        continue
                    mixed = [(p, group[p][i]), (q, group[q][j])]
                    mixed += [(x, t) for k, t in enumerate(group[x]) if k not in (i, j)]
                    both = group[x][i] & group[x][j]
                    for z in words:
                        if all(agree(w, z, t) for w, t in mixed):
                            assert z & ~both in legal
                            assigned += 1
                            changed += not agree(x, p, group[x][i]) and not agree(x, q, group[x][j])
    return total, off, loops, retest, assigned, changed


if __name__ == "__main__":
    counts = [0]*6
    for m in product(tuple(product(range(3), range(5), range(5))), repeat=3):
        data = inspect(tuple(trace(m, x) for x in words))
        for i, n in enumerate(data):
            counts[i] += n
    print("history tables", inspect.cache_info().currsize)
    print("useful cells, erroneous outside, loops inside, retested, mixed completions, two changes", *counts)
    assert min(counts) > 0
