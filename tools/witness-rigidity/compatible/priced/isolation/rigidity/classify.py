"""Enumerate maximum families without imposing any product or sign structure."""
from functools import cache
from itertools import product, combinations


def maxima(conflicts):
    # All maximum independent sets. A vertex that is isolated in the current
    # subgraph belongs to every maximum extension.
    @cache
    def visit(s):
        if not s:
            return 0, (0,)
        force = 0
        degree = 0
        for j, mask in enumerate(conflicts):
            if s >> j & 1:
                d = (s & mask).bit_count()
                if not d:
                    force |= 1 << j
                elif d > degree:
                    best, degree = j, d
        if force:
            size, words = visit(s ^ force)
            return size + force.bit_count(), tuple(force | w for w in words)
        w = 1 << best
        a, ha = visit(s ^ w)
        b, hb = visit((s ^ w) & ~conflicts[best])
        size = max(a, b+1)
        return size, ((ha if size == a else ()) +
                      (tuple(w | h for h in hb) if size == b+1 else ()))

    result = visit((1 << len(conflicts))-1)
    visit.cache_clear()
    return result


def orientations(words, bad):
    edges = [e for e in bad if not any(f != e and f & e == f for f in bad)]
    # Connected components by the transitive closure of overlaps.
    parts = []
    for edge in edges:
        part = [edge]
        for old in parts.copy():
            if any(edge & e for e in old):
                parts.remove(old)
                part.extend(old)
        parts.append(part)
    families = set()
    for signs in product(range(2), repeat=len(parts)):
        constraints = [(side, e) for side, part in zip(signs, parts) for e in part]
        families.add(sum(1 << j for j, w in enumerate(words)
                         if all(w[side] & e != e for side, e in constraints)))
    assert len(families) == 1 << len(parts)
    return families


def check(n, patterns):
    words = [(u, v) for u, v in product(range(1 << n), repeat=2) if not u & v]
    arcs = [(i, j, a & y) for i, (a, d) in enumerate(words)
            for j, (x, y) in enumerate(words) if a & y and not x & d]
    maxima_count = nonminimal = 0
    for bad in patterns:
        conflicts = [0]*len(words)
        for i, j, edge in arcs:
            if edge in bad:
                conflicts[i] |= 1 << j
                conflicts[j] |= 1 << i
        size, found = maxima(conflicts)
        assert size == sum(1 << (n-u.bit_count()) for u in range(1 << n)
                           if all(u & e != e for e in bad))
        assert set(found) == orientations(words, bad)
        # Even with no reverse restriction, no forbidden subset occurs.
        # This checks all intermediate families with the same minimal edges.
        for row in found:
            family = [w for j, w in enumerate(words) if row >> j & 1]
            assert all(a & y & e != e for a, _ in family for _, y in family for e in bad)
        maxima_count += len(found)
        nonminimal += any(e != f and e & f == f for e in bad for f in bad)
    print("sites, pattern families, with redundant patterns, maximizers",
          n, len(patterns), nonminimal, maxima_count)


if __name__ == "__main__":
    for n in range(4):
        check(n, [{e for e in range(1, 1 << n) if m >> (e-1) & 1}
                  for m in range(1 << ((1 << n)-1))])
    antichains = [set(p) for k in range(16) for p in combinations(range(1, 16), k)
                  if not any(x != y and x & y == x for x in p for y in p)]
    check(4, antichains)
