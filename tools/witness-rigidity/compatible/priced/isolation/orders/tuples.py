"""Direct tuple counts, including a test with nonempty exceptional columns."""
from itertools import product, permutations


def verify(words, alphabet, good, t, price):
    n = len(words[0])
    size = len(words)
    assert all(len(x) == n for x in words)
    for a, b in product(alphabet, repeat=2):
        assert price(a, b) + price(b, a) <= 4 - 4*t**3*(not good(a, b))
    for x, y in permutations(words, 2):
        assert sum(price(a, b) for a, b in zip(x, y)) > 0
    ok = {z for z in product(alphabet, repeat=t)
          if all(good(a, b) for a, b in product(z, repeat=2))}
    charged = 0
    worst = 0
    seen = set()
    for rows in product(words, repeat=t):
        cols = tuple(zip(*rows))
        bad = tuple(i for i, z in enumerate(cols) if z not in ok)
        assert t*len(bad) <= n
        worst = max(worst, len(bad))
        charged += bool(bad)
        seen.add((bad, tuple(cols[i] for i in bad), tuple(z for z in cols if z in ok)))
    assert len(seen) == size**t <= (2*len(alphabet)*len(ok))**n
    return len(ok), len(seen), charged, worst


def main():
    for t in (2, 3, 4):
        # The final column costs more than all but one of the repeated gains.
        good = lambda a, b: a == b or a < 2 and b < 2
        price = lambda a, b: 0 if a == b else 2 if good(a, b) else -2*t**3
        n = t**3 + 1
        word = (0,)*n
        other = (1,)*n
        words = [word+(0,), other+(2,)]
        print(t, verify(words, range(3), good, t, price))
        # One fewer good site permits a tie and breaks strict positivity.
        assert sum(price(a, b) for a, b in zip(words[0][1:], words[1][1:])) == 0
    good = lambda a, b: (a-b) % 5 in (0, 1, 4)
    for t in range(2, 6):
        # A nonzero skew cancels on equal-composition binary words.
        price = lambda a, b: (0 if a == b else 2 if good(a, b) else -2*t**3) + 99*(b-a)
        words = [w for w in product(range(2), repeat=4) if sum(w) == 2]
        data = verify(words, range(5), good, t, price)
        assert data[0] == 5*(2**t-1)
        print(t, data)


if __name__ == "__main__":
    main()
