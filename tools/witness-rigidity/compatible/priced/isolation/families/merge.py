"""Direct truth tables for swapping one site, merging terms and losing observations."""


def sites(word):
    while word:
        x = word & -word
        yield x
        word ^= x


def controls(n, b):
    universe = (1 << n) - 1
    tests = [t for t in range(1 << n) if t.bit_count() <= b]
    edges = [t for t in tests if t.bit_count() == b]
    truth = [sum(1 << z for z in tests if not z & mask) for mask in range(1 << n)]
    families = fans = perfect = lossy = 0
    for word in range(1 << len(edges)):
        graph = {t for i, t in enumerate(edges) if word >> i & 1}
        options = {t: [mask for mask in range(1 << n)
                       if not mask & t and all(mask & z for z in graph - {t})] for t in graph}
        low = {t: min(v, key=int.bit_count) for t, v in options.items()}
        for blockers in [low, {t: universe ^ t for t in graph}]:
            a = max([0] + [e.bit_count() for e in blockers.values()])
            families += 1
            old = 0
            for row in blockers.values():
                old |= truth[row]
            for t in graph:
                center = blockers[t]
                missing = sum((t ^ x ^ y) not in graph for x in sites(t) for y in sites(center))
                slack = a - center.bit_count()
                for y in sites(center):
                    neighbors = {t ^ x ^ y for x in sites(t)}
                    if not neighbors <= graph:
                        continue
                    fans += 1
                    target = neighbors | {t}
                    merged = 0
                    for z in target:
                        merged |= blockers[z]
                    merged &= ~(t | y)
                    assert merged.bit_count() + 1 <= center.bit_count() + b * slack + missing
                    assert not truth[merged] & ~old
                    assert all(not merged & z for z in target)
                    new = truth[merged]
                    for z in graph - target:
                        new |= truth[blockers[z]]
                    if slack + missing == 0:
                        perfect += 1
                        assert new == old and all(merged & ~blockers[z] == 0 for z in target)
                    lossy += new != old
    print(n, b, families, "families", fans, "merges", perfect, "perfect", lossy, "lossy")
    return lossy


def main():
    losses = sum(controls(n, b) for n, b in [(5, 2), (5, 3), (6, 2)])
    assert losses


if __name__ == "__main__":
    main()
