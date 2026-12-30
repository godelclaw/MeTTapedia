"""Direct checks of the fragment invariant and of the importance of joint frequencies."""

from itertools import product


def advance(original, current, previous, mask, k):
    new = {}
    choices = {}
    for i, fragment in current.items():
        union = fragment | mask
        if union not in choices:
            choices[union] = min(w for w in current.values() if not w & ~union)
        chosen = choices[union]
        small = chosen & ~mask
        assert not small & ~fragment
        assert not fragment & ~original[i]
        if small.bit_count() <= k // 2:
            new[i] = small
            assert any(not x & ~(previous | mask | small) for x in original)
        else:
            assert (chosen & original[i]).bit_count() > k // 2
    return new


def histories():
    # Two masks of density 1/4, grouped by their sets of zero positions.
    saved = lost = second = 0
    for family in range(1, 256):
        original = [word for word in range(8) if family >> word & 1]
        for x, y in product(range(8), repeat=2):
            first = advance(original, dict(enumerate(original)), 0, x, 3)
            last = advance(original, first, x, y, 1)
            second += len(first) - len(last)
            if last:
                assert all(not w for w in last.values())
                assert any(not w & ~(x | y) for w in original)
                saved += 1
            else:
                lost += 1
    print(saved, "survive", lost, "empty", second, "indices lost in round two")
    assert saved and lost and second


def words():
    for t in range(1, 6):
        alphabet = range(2*t)
        hit, avoid = [], []
        for word in product(alphabet, repeat=t):
            (hit if 0 in word else avoid).append(word)
        assert len(hit) <= len(avoid)
        pairing = dict(zip(hit, avoid))
        pairing.update(zip(avoid, hit))
        assert all(pairing[v] == u and not (0 in v and 0 in u) for u, v in pairing.items())


def large_family():
    # Two blocks of r sites. A uniform column picks one point in each block.
    # Joint frequencies are 1/r or 1/r^2 for consistent nonempty specifications.
    t, b, q = 2, 4, 5
    r = (2*b*q)**2
    assert 2 < 2**t and 2*t < q
    total = b**(t*r)
    covered = total - (b-1)**(t*r)
    assert 2*covered**2 > total**2
    print(r*r, "columns, strict majority by exact count")

    # The seven translates of a difference set all meet, even though no point
    # occurs in half the sets. Thus the singleton constraints do not suffice.
    lines = [{i, (i+1) % 7, (i+3) % 7} for i in range(7)]
    assert all(x & y for x in lines for y in lines)
    assert max(sum(i in x for x in lines) for i in range(7)) == 3
    assert 2**3 > len(lines)


if __name__ == "__main__":
    histories()
    words()
    large_family()
