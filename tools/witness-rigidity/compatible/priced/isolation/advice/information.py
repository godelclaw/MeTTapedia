"""Finite mutual information tests including zero atoms and overlapping covers."""
from itertools import product
from math import isclose, log


def log_mass(x):
    return log(x) if x else 0.0


def entropy(row):
    return -sum(x*log_mass(x) for x in row)


def verify():
    laws = events = forced = invalid = 0
    for table in product(range(3), repeat=6):
        if not sum(table):
            continue
        joint = [x/sum(table) for x in table]
        rows = [sum(joint[a:a+3]) for a in (0, 3)]
        cols = [joint[x]+joint[x+3] for x in range(3)]
        info = entropy(rows) + entropy(cols) - entropy(joint)
        assert -1e-12 <= info <= log(2)+1e-12
        laws += 1
        for e in product((False, True), repeat=6):
            prior = [sum(v for v, ok in zip(cols, e[j:j+3]) if ok) for j in (0, 3)]
            selected = [sum(v for v, ok in zip(joint[j:j+3], e[j:j+3]) if ok)
                        for j in (0, 3)]
            rate = -sum(w*log_mass(p) for w, p in zip(selected, prior))
            alpha = sum(selected)
            assert all(p or not w for p, w in zip(prior, selected))
            h = entropy([min(1.0, alpha), max(0.0, 1-alpha)])
            assert rate <= info+h+1e-12
            events += 1
            invalid += rate > info+1e-12
            if isclose(alpha, 1):
                forced += 1
                assert rate <= info+1e-12
    assert invalid and forced
    print("Joint laws, choices of events, sure successes, violations without entropy")
    print(laws, events, forced, invalid)


def sharp():
    # A uniform random cyclic interval of length k among n sites.
    # Given that interval, sample the site uniformly on it.
    checked = 0
    for n in range(1, 21):
        for k in range(1, n+1):
            joint = [1/(n*k) if (x-i) % n < k else 0.0
                     for i in range(n) for x in range(n)]
            cols = [sum(joint[x::n]) for x in range(n)]
            assert all(isclose(v, 1/n) for v in cols)
            info = 2*entropy(cols)-entropy(joint)
            assert isclose(info, log(n/k), abs_tol=1e-10)
            checked += 1
    print("Cyclic equality cases", checked)


if __name__ == "__main__":
    verify()
    sharp()
