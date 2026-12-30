"""Independent counts for arbitrary target families and all uniform levels."""
from math import comb


def check(n):
    points = range(1 << n)
    columns = range(1 << len(points))
    levels = [sum(1 << t for t in points if t.bit_count() == k) for k in range(n+1)]
    events = columns if n <= 3 else levels
    active = lambda mask: [x for x in points if mask >> x & 1]
    sub = [sum(1 << d for d in points if not d & ~x) for x in points]
    separated = []
    opt = []
    power = []
    seen = [set() for _ in events]
    tied = 0
    noncubes = 0
    for v in events:
        ts = active(v)
        support = sum(1 << d for d in points if any(not t & d for t in ts))
        traces = {l for l in points if len({l & t for t in ts}) == len(ts)}
        separated.append((support, {sub[l] & support for l in traces}))
        opt.append(min((sub[l] & support).bit_count() for l in traces))
        power.append(sum(1 << (n - t.bit_count()) for t in ts))
    zero = {}
    capacity = [1 << (n - t.bit_count()) for t in points]
    weights = [3*t - 4 for t in points]
    rows = []
    for f in columns:
        ds = active(f)
        row = []
        for a in points:
            count = sum(not d & a for d in ds)
            hits = 0
            for d in ds:
                if (a & d).bit_count() == 1:
                    hits |= a & d
            options = sum(1 << t for t in points if not hits & ~t and not t & ~a)
            row.append((count, options))
        rows.append(row)
        zero[f] = sum(count for count, options in row if options & 1)
    for f, row in enumerate(rows):
        loads = [sum(count for count, options in row if options >> t & 1) for t in points]
        assert all(u <= v for u, v in zip(loads, capacity))
        for t in points:
            mask = len(points)-1-t
            # Reinsert t's deleted sites. These unused sites multiply the
            # zero-hit count by 2 per site, since the center must avoid them.
            sliced = f & sub[mask]
            assert loads[t] * (1 << t.bit_count()) == zero[sliced]
            assert (loads[t] == capacity[t]) == (sliced in sub)
        assert sum(u*w for u, w in zip(loads, weights)) == sum(
            count*sum(weights[t] for t in active(options)) for count, options in row)
        for j, v in enumerate(events):
            score = sum(count for count, options in row if options & v)
            extra = sum(count*max(0, (options & v).bit_count()-1) for count, options in row)
            assert score + extra == sum(loads[t] for t in active(v))
            support, allowed = separated[j]
            assert (score == power[j]) == (f & support in allowed)
            if score == power[j]:
                seen[j].add(f.bit_count())
                tied += 1
                noncubes += f not in sub
    for j, v in enumerate(events):
        assert min(seen[j]) == opt[j] >= v.bit_count()
    spectrum = []
    for k in range(1, n):
        minimum = opt[events.index(levels[k])]
        assert minimum == sum(comb(n-1, r) for r in range(n-k+1))
        spectrum.append(minimum)
    print("sites, pairs, tight, noncubical, interior level minima",
          n, len(columns)*len(events), tied, noncubes, spectrum)


if __name__ == "__main__":
    for n in range(5):
        check(n)
