"""Cross-check state labels, live bits and residuals under signed substitutions."""

from itertools import product


def trace(bits, address, edges):
    state = 0
    cut = []
    while state < 2:
        if state in cut:
            return []
        cut.append(state)
        j = address[state]
        state = edges[2*state + bits[j]]
    return cut + [state] if state == 3 else []


def words(taps):
    for x in range(4):
        yield tuple(int(j == 3) if j in (0, 3)
                    else (x >> (abs(j)-1) & 1) ^ (j < 0) for j in taps)


def contract(path, address, keep):
    cuts = [0]
    for i, state in enumerate(path[:-1]):
        if keep[address[state]]:
            cuts.append(i+1)
    return [(i, path[i]) for i in cuts]


def questions(f, x, mask):
    return tuple(f[(x & mask) | (y & ~mask)] for y in range(4))


def check(paths, address, keep, aliases):
    f = [bool(t) for t in paths]
    raw = {}
    pulled = {}
    for x, path in enumerate(paths):
        if not path:
            continue
        physical = [address[s] for s in path[:-1]]
        contracted = contract(path, address, keep)
        for out, cuts in ((raw, enumerate(path)), (pulled, contracted)):
            for i, state in cuts:
                before, later, bank = out.setdefault(state, (set(), set(), set()))
                first = set(physical[:i])
                last = set(physical[i:])
                if out is raw:
                    before.update(j for j in first if keep[j])
                    later.update(j for j in last if keep[j])
                else:
                    before.update(keep[j] for j in first if keep[j])
                    later.update(keep[j] for j in last if keep[j])
                mask = sum({keep[j] for j in first})
                bank.add(questions(f, x, mask))
    needed = 0
    for q, (past, future, bank) in pulled.items():
        first, last, actual = raw[q]
        live = past & future
        projected = {keep[j] for j in first & last}
        assert live <= projected | aliases
        assert bank <= actual
        assert len(bank) <= 3**len(live)
        needed += bool(live - projected)
    return needed


def main():
    n = essential = 0
    for taps in product(range(-2, 4), repeat=3):
        data = list(words(taps))
        keep = [abs(j) if abs(j) <= 2 else 0 for j in taps]
        aliases = {i for i in (1, 2) if keep.count(i) > 1}
        for address in product(range(3), repeat=2):
            for edges in product(range(4), repeat=4):
                paths = [trace(bits, address, edges) for bits in data]
                essential += check(paths, address, keep, aliases)
                n += 1
    assert essential
    print(n, "machines with wirings,", essential, "state comparisons requiring aliases")


if __name__ == "__main__":
    main()
