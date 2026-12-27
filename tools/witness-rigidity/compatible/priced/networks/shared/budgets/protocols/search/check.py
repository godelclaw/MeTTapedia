"""Direct signed score checks for odd Tseitin search on the complete graph of order four."""

from collections import Counter
from itertools import combinations

E = list(combinations(range(4), 2))
stars = [sum(1 << i for i, e in enumerate(E) if v in e) for v in range(4)]
triangles = {63 ^ s: 15 ^ (1 << v) for v, s in enumerate(stars)}


def boundary(z):
    return sum(((z & s).bit_count() % 2) << v for v, s in enumerate(stars))


def parts(s):
    return [i for i in range(64) if i & s == i]


def score(t, T):
    if t == 63:
        return 2 if T.bit_count() == 1 else -1
    if t in triangles and triangles[t] & T == T:
        return 1 if T.bit_count() == 1 else -1
    return 0


def best(columns):
    # For every subset of rows maximize over the columns independently.
    weights = Counter(columns)
    val = [0] * 256
    for col, n in weights.items():
        sums = [0]
        for x in col:
            sums += [w + x for w in sums]
        for i, a in enumerate(sums):
            val[i] += n * max(0, a)
    return max(val)


def clause():
    charges = {1 ^ boundary(z): z for z in range(64)}
    assert len(charges) == 8
    for q, z in charges.items():
        # Flipping both Bob bits by z transports the charge and each local output.
        for b in range(64):
            assert q ^ boundary(b ^ z) == 1 ^ boundary(b)
    mass = sum(
        score(t, 1 ^ boundary(b ^ (x & t)))
        for x in range(64)
        for t in range(64)
        for b in range(64)
    )
    assert mass == 6144
    caps = []
    for v, s in enumerate(stars):
        rem = parts(63 ^ s)
        for a in parts(s):
            for b in parts(s):
                if not (1 ^ boundary(b)) >> v & 1:
                    continue
                cols = (
                    tuple(
                        score(t, 1 ^ boundary((b ^ (a & t)) ^ w ^ ((a | x) & t)))
                        for x in rem
                    )
                    for t in range(64)
                    for w in rem
                )
                caps.append(best(cols))
    assert caps == [12] * 128
    print(
        "Clause outputs",
        len(caps),
        "total",
        mass,
        "leaf maximum",
        max(caps),
        "minimum",
        mass // max(caps),
    )


def analytic():
    # Opposite corners are x and 7 xor x.
    maxima = [0] * 9
    for A in range(256):
        occ = [0] * 4
        bias = [0] * 3
        for x in range(8):
            if A >> x & 1:
                occ[min(x, 7 ^ x)] += 1
                for j in range(3):
                    bias[j] += (-1) ** (x >> j & 1)
        n = A.bit_count()
        maxima[n] = max(
            maxima[n], sum(map(abs, bias)) + sum(max(3 * q - n, 0) for q in occ)
        )
    assert maxima == [0, 5, 6, 6, 6, 6, 4, 3, 0]
    print("Half-cap by row count", maxima)


def protocol():
    # Directly enumerate the original (first,second) Bob inputs.
    left = stars[0] ^ stars[1]
    used = {}
    allowed = Counter()
    for x in range(64):
        msg = x & left
        for y in range(4096):
            b, c = y & 63, y >> 6
            z = (x & c) | (~x & b)
            side = (
                0
                if (1 ^ (msg & c).bit_count() ^ (left & ~msg & b).bit_count()) & 1
                else 2
            )
            edge = stars[side] & stars[side + 1]
            selectors = msg | (x & edge)
            local = (selectors & c) | (~selectors & b & (edge | left))
            v = side if (1 ^ boundary(local)) >> side & 1 else side + 1
            s = stars[v]
            message = (msg, side, selectors & edge, v, local & s & left)
            label = (v, selectors & s, local & s)
            assert label == (v, x & s, z & s) and (1 ^ boundary(z)) >> v & 1
            assert used.setdefault(message, label) == label
            allowed[label] += 1
    assert len(used) == 512 and len(allowed) == 128
    # The 128 unrestricted label rectangles cover all inputs. They overlap on triples.
    assert sum(1 for x in range(64) if (1 ^ boundary(x)).bit_count() == 3) == 32
    print("Transcripts", len(used), "distinct labels", len(allowed), "overlap up to 3")


if __name__ == "__main__":
    clause()
    analytic()
    protocol()
