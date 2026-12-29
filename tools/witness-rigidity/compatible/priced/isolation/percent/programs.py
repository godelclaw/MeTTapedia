"""Cross-check accepting times, stuttering, repeated sites and branch boundaries."""
from itertools import product


def follow(machine, x):
    s, visited, reads = 0, set(), []
    while s < len(machine) and s not in visited:
        visited.add(s)
        i, zero, one = machine[s]
        reads.append(i)
        s = one if x >> i & 1 else zero
    return s, reads


def segment(machine, x, s, k):
    mask = 0
    for _ in range(k):
        if s < len(machine):
            i, zero, one = machine[s]
            mask |= 1 << i
            s = (zero, one)[(x >> i) & 1]
    return s, mask


def budget(machine, x, r):
    # The first terminal occurs before a repeated state, if it occurs at all.
    return any(s == len(machine) and t <= r + mask.bit_count()
               for t in range(len(machine) + 1)
               for s, mask in [segment(machine, x, 0, t)])


def controls():
    checked = deciders = looping = skipped = triple = splices = 0
    for machine in product(tuple(product(range(2), range(5), range(5))), repeat=3):
        execution = [follow(machine, x) for x in range(4)]
        for x, (s, reads) in enumerate(execution):
            checked += 1
            r = sum(i in reads[:j] for j, i in enumerate(reads))
            assert budget(machine, x, 1) == (s == 3 and r <= 1)
            if s != 3:
                continue
            triple += r == 2
            assert segment(machine, x, 0, 7)[0] == 3
            for k in (1, 2):
                counts = [0, 0]
                u = 0
                for _ in range(4):
                    u, mask = segment(machine, x, u, k)
                    for i in range(2):
                        counts[i] += (mask >> i) & 1
                assert u == 3 and sum(d >= 2 for d in counts) <= r
        if [s == 3 for s, _ in execution] != [True, True, True, False]:
            continue
        deciders += 1
        looping += execution[3][0] < 3
        skipped += any(len(set(reads)) == 1 for s, reads in execution[:3])
        # Every accepting boundary tuple gives a sound cover member.
        for x in range(3):
            mid, _ = segment(machine, x, 0, 2)
            for y in range(4):
                first, _ = segment(machine, y, 0, 2)
                last, _ = segment(machine, y, mid, 2)
                passed = first == mid and last == 3
                if passed:
                    splices += 1
                    assert y != 3
                if y == x:
                    assert passed
    assert min(deciders, looping, skipped, triple, splices) > 0
    print("Runs, deciders, looping on rejection, skipping on acceptance,",
          "third probes on acceptance, passing splices")
    print(checked, deciders, looping, skipped, triple, splices)


def roundings():
    for d in range(1, 121):
        for n in range(d, 13*d):
            assert n <= (n//d)*(2*d)
            assert n//100 <= n//95
    # The distinction between rereads and the number of repeated variables.
    machine = ((0, 3, 1), (0, 4, 2), (0, 4, 3))
    assert not budget(machine, 1, 199//100)
    assert budget(machine, 1, 200//100)
    assert budget(machine, 1, 190//95)


if __name__ == "__main__":
    roundings()
    controls()
