"""Independent truth-table check of complete diagrams and residual products."""

from functools import cache


def verify(n):
    rows = range(1 << n)
    sites = frozenset(range(n))
    mask = (1 << len(rows))-1

    @cache
    def fix(f, i, d):
        return sum(((f >> ((x & ~(1 << i)) | (d << i))) & 1) << x for x in rows)

    @cache
    def scope(f):
        return frozenset(i for i in sites if fix(f, i, 0) != fix(f, i, 1))

    @cache
    def sections(g, u):
        if u == sites:
            return {g}
        i = min(sites-u)
        return {fix(h, i, d) for h in sections(g, u | {i}) for d in (0, 1)}

    def diagram(f):
        # A local rule suffices. No minimization is required.
        todo = [(f, sites)]
        seen = {}
        while todo:
            p, u = todo.pop()
            if (p, u) in seen:
                continue
            assert scope(p) <= u
            if not u:
                seen[p, u] = None
                continue
            i = min(u-scope(p) or u)
            seen[p, u] = i
            todo.extend((fix(p, i, d), u-{i}) for d in (0, 1))
        assert len(seen) <= n+1+len({p for p, _ in seen})*(2*n+1)
        return seen

    @cache
    def splits(f):
        return [(fix(f, i, 0), fix(f, i, 1)) for i in scope(f)]

    count = skips = lost = 0
    ops = [int.__and__, int.__xor__]
    for f in range(mask+1):
        chart = diagram(f)
        for g in range(mask+1):
            pairs = [(p, h, i) for (p, u), i in chart.items() for h in sections(g, u)]
            for op in ops:
                states = {op(p, h) for p, h, i in pairs}
                assert op(f, g) in states
                for w in states-{0, mask}:
                    assert any(a in states and b in states for a, b in splits(w))
                for p, h, i in pairs:
                    if i is not None:
                        w = op(p, h)
                        skips += i not in scope(p)
                        lost += i in scope(p) and i not in scope(w) and w not in (0, mask)
                count += 1
    print("sites, products, padding probes, essential probes lost", n, count, skips, lost)


if __name__ == "__main__":
    for n in range(4):
        verify(n)
