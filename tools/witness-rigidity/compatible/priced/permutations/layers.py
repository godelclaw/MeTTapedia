"""An exact search over paired transversals, with binary edge observations."""

from collections import Counter
from itertools import permutations, product

ALL = (1 << 16) - 1
P = list(permutations(range(4)))


def parity(p):
    return sum(x > y for i, x in enumerate(p) for y in p[i + 1 :]) % 2


def bits(p):
    return sum(1 << (4 * i + j) for i, j in enumerate(p))


EVEN, ODD = [[bits(p) for p in P if parity(p) == b] for b in (0, 1)]
GROUP = [
    tuple(i + 4 * j if tr else 4 * i + j for i in p for j in q)
    for p, q, tr in product(P, P, range(2))
]


def transform(s, g):
    return sum(((s >> k) & 1) << j for j, k in enumerate(g))


def det(s):
    """Bit 4i+j is 1 exactly when the corresponding sign is negative."""
    return sum((-1) ** ((s & e).bit_count()) for e in EVEN) - sum(
        (-1) ** ((s & o).bit_count()) for o in ODD
    )


def normalized(s):
    return sum(
        ((s ^ (s >> (4 * (k // 4))) ^ (s >> (k % 4)) ^ (s >> k)) & 1) << k
        for k in range(16)
    )


def templates():
    """Only for the rectangle tests. These switches need not preserve realizability."""
    return [s for s in range(ALL + 1) if not (s & 0x111F) and det(s)]


def bases():
    unseen = set(templates())
    while unseen:
        s = min(unseen)
        orbit = {normalized(transform(s, g)) for g in GROUP}
        assert orbit <= unseen
        yield s, len(orbit)
        unseen -= orbit


def agreement(reps):
    """Return bit sets of representatives on which two transversal sums agree."""
    universe = (1 << len(reps)) - 1
    cell = [
        int("".join(str((r >> j) & 1) for r in reversed(reps)), 2) for j in range(16)
    ]

    def sums(t):
        # Entry k describes layers with exactly k ones so far along t.
        counts = [universe]
        for j in range(16):
            if t >> j & 1:
                yes = cell[j]
                counts = [
                    (a & ~yes) | (b & yes) for a, b in zip(counts + [0], [0] + counts)
                ]
        return counts

    values = {t: sums(t) for t in EVEN + ODD}
    return {
        (e, o): sum(a & b for a, b in zip(values[e], values[o]))
        for e in EVEN
        for o in ODD
    }


def layers(raw):
    """Group masks by signed mixed differences. Keep every member for expansion."""
    if raw:
        return [[j] for j in range(ALL + 1)]
    groups = {}
    for j in range(ALL + 1):
        m = [(j >> i) & 1 for i in range(16)]
        t = tuple(
            m[k] - m[k % 4] - m[k // 4 * 4] + m[0]
            for k in range(16)
            if k % 4 and k // 4
        )
        groups.setdefault(min(t, tuple(-x for x in t)), []).append(j)
    return list(groups.values())


def maximal(signs, groups, equal, raw):
    universe = (1 << len(groups)) - 1
    # Distinct signs on opposite rectangle products imply different edge sums.
    required = sorted(
        {
            universe ^ eq
            for (e, o), eq in equal.items()
            if (e ^ o).bit_count() == 4 and ((e ^ o) & signs).bit_count() % 2
        }
    )
    leaves = set()

    def visit(allowed, pos, neg):
        if not pos:
            leaves.add(allowed)
            return
        if not raw:
            # All remaining layers force the two weights to coincide.
            for e in pos:
                for o in neg:
                    if allowed & equal[e, o] == allowed:
                        visit(allowed, pos - {e}, neg - {o})
                        return
        best = None
        for e in pos:
            choices = []
            for o in neg:
                w = allowed & equal[e, o]
                if all(w & r for r in required):
                    choices.append((o, w))
                    if best and len(choices) >= len(best[1]):
                        break
            if not choices:
                return
            if not best or len(choices) < len(best[1]):
                best = (e, choices)
                if len(choices) == 1:
                    break
        e, choices = best
        for o, w in choices:
            visit(w, pos - {e}, neg - {o})

    visit(universe, set(ODD if raw else EVEN), set(EVEN if raw else ODD))
    maxima = []
    for m in sorted(leaves, key=int.bit_count, reverse=True):
        if all(m & other != m for other in maxima):
            maxima.append(m)

    def expand(m):
        masks = []
        while m:
            bit = m & -m
            masks += groups[bit.bit_length() - 1]
            m -= bit
        return tuple(sorted(masks))

    return sorted(map(expand, maxima))


def search(raw=False):
    groups = layers(raw)
    equal = agreement([group[0] for group in groups])
    if raw:
        equal = {(o, e): v for (e, o), v in equal.items()}
    result = {}
    for s, n in bases():
        families = maximal(s, groups, equal, raw)
        print(
            f"{s:04x} {n} templates, maximal families by size",
            sorted(Counter(map(len, families)).items()),
            flush=True,
        )
        result[s] = families
    return result
