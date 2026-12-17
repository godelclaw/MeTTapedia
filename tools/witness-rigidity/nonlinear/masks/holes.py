"""Audit optimal sound projections at two ternary sites with one witness."""
from itertools import combinations, product
from math import comb
from pathlib import Path
import subprocess
import sys

TRITS = range(3)
WORDS = [(a, b, u, v) for u, v, a, b in product(TRITS, repeat=4)]
GOOD = [(a, b, u, v) for a, b, u, v in WORDS if (a or not u) and (b or not v)]


def code(w):
    a, b, u, v = w
    return a + 3*b + 9*u + 27*v


def group():
    """Swap sites, negate x independently and use y -> s*y + h*x."""
    for flip in range(2):
        for c, d, s, t in product((1, 2), repeat=4):
            for h, k in product(TRITS, repeat=2):
                def to(a, b, u, v):
                    w = (a*c % 3, b*d % 3, (u*s+h*a) % 3, (v*t+k*b) % 3)
                    return (w[1], w[0], w[3], w[2]) if flip else w

                assert {to(*w) for w in WORDS} == set(WORDS)
                assert {to(*w) for w in GOOD} == set(GOOD)
                yield {code(w): code(to(*w)) for w in GOOD}


def orbit(c, perms):
    return {tuple(sorted(g[i] for i in c)) for g in perms}


def representatives(size, perms):
    seen = set()
    for c in combinations([code(w) for w in GOOD], size):
        if tuple(sorted(c)) in seen:
            continue
        members = orbit(c, perms)
        assert not members.intersection(seen)
        seen.update(members)
        yield c, members
    assert len(seen) == comb(49, size)


def discriminant(a, b, u, v, z):
    return all((x*x + z*x + y*z + z*z - 1) % 3 == 0
               for x, y in ((a, u), (b, v)))


def paired(a, b, u, v, z):
    x, y = a*a-u*u, b*b-v*v
    return (z-x+y) % 3 == (z*z-x-y) % 3 == 0


def example(eq):
    accepted = {w for w in WORDS if any(eq(*w, z) for z in TRITS)}
    assert len(accepted) == 45 and accepted <= set(GOOD)
    return tuple(sorted(code(w) for w in set(GOOD) - accepted))


def shifted_pair():
    for a, b, u, v in WORDS:
        roots = [z for z in TRITS if paired(a, b, u-a, v-b, z)]
        misses = a and b and a == u and b == v
        assert bool(roots) == ((a, b, u, v) in GOOD and not misses)
        if u == v == 0:
            assert roots == [0]
        if (u, v) == (1, 0) and a:
            assert roots == [int(a == 1)]
        if (u, v) == (0, 1) and b:
            assert roots == [2*int(b == 1)]


def run(exe, cases):
    data = "".join(f"{len(c)} {sign} " + " ".join(map(str, c)) + "\n"
                   for c, sign in cases)
    r = subprocess.run([exe], input=data, text=True, capture_output=True, check=True)
    results = [tuple(map(int, row.split())) for row in r.stdout.splitlines()]
    assert len(results) == len(cases)
    return results


def main():
    exe = Path(sys.argv[1]).resolve()
    perms = list(group())
    assert len({tuple(g.values()) for g in perms}) == 288
    success = orbit(example(discriminant), perms) | orbit(example(paired), perms)
    assert len(success) == 18
    shifted_pair()
    for size in (3, 4):
        reps = list(representatives(size, perms))
        results = run(exe, [(rep, 1) for rep, _ in reps])
        feasible = set()
        for (c, members), (ok, _) in zip(reps, results, strict=True):
            if ok:
                feasible.update(members)
                print("possible omissions", c, "orbit size", len(members))
        assert feasible == (set() if size == 3 else success)
        print(size, "holes", comb(49, size), "sets", len(reps), "orbits",
              len(feasible), "feasible sets", sum(n for _, n in results), "nodes")
        # Undo the witness sign reduction on a sample and all successes.
        sample = [(c, ok) for i, ((c, _), (ok, _)) in
                  enumerate(zip(reps, results, strict=True)) if ok or i % 53 == 0]
        again = run(exe, [(c, 0) for c, _ in sample])
        assert [ok for ok, _ in again] == [ok for _, ok in sample]


if __name__ == "__main__":
    main()
