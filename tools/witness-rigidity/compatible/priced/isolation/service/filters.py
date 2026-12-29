"""Direct product isolation counts and tests of the extension hypothesis."""
from itertools import product

from curve import subsets


def hit(row, col):
    return len(row & col) == 1


def box(factors):
    return frozenset(product(*factors))


def check_products():
    universe = tuple(frozenset(s) for s in subsets((0, 1, 2)))
    tested = lost = gains = 0
    for a, b, x, y in product(universe, repeat=4):
        assert hit(box((x, y)), box((a, b))) == (hit(x, a) and hit(y, b))
        tested += 1
        if a <= b and x == y:
            lost += hit(x, a) and not hit(x, b)
            gains += not hit(x, a) and hit(x, b)
    assert hit(box(()), box(()))
    print(tested, "product tests,", lost, "lost successes,", gains, "new successes")
    assert lost and gains


def coverage(rows, cols):
    return [frozenset(j for j, c in enumerate(cols) if hit(x, c)) for x in rows]


def deficiency(rel, k):
    return max(len(u)-k*len(frozenset().union(*(rel[i] for i in u)))
               for u in subsets(tuple(range(len(rel)))))


def check_changes():
    rows = ({0, 1}, {2})
    a = coverage(rows, ({0, 2}, {1}))
    b = coverage(rows, ({0, 2}, {0, 1}))
    assert all(a+b)
    assert (deficiency(a, 1), deficiency(b, 1)) == (0, 1)

    rows = tuple({i} for i in range(6))
    old = ({0, 1, 2, 3}, {4, 5})
    new = ({0, 1, 4}, {2, 3, 5})
    assert (deficiency(coverage(rows, old), 3), deficiency(coverage(rows, new), 3)) == (1, 0)
    for n in (2, 3):
        words = tuple(product(range(2), repeat=n))
        all_rows = tuple(product(range(6), repeat=n))
        k = 2*4**(n-1)
        full = (1 << len(all_rows))-1

        def mask(factors):
            return sum(1 << i for i, x in enumerate(all_rows)
                       if all(y in col for y, col in zip(x, factors)))

        def option(z, axis):
            return mask([(new if i == axis else old)[j] for i, j in enumerate(z)])

        variants = [[option(z, axis) for axis in range(-1, n)] for z in words]
        assert all(mask([new[i] for i in z]).bit_count() == 3**n for z in words)
        assert 6**n-min(k, 3**n)*2**n < k
        valid = improved = 0
        for plan in product(range(-1, n), repeat=len(words)):
            union = 0
            load = 0
            for cols, axis in zip(variants, plan):
                col = cols[axis+1]
                union |= col
                load += min(k, col.bit_count())
            if union != full:
                continue
            valid += 1
            assert load <= len(all_rows)-k
            improved += load > len(all_rows)-k
            for z, i in zip(words, plan):
                if i != -1:
                    neighbor = z[:i] + (1-z[i],) + z[i+1:]
                    assert plan[words.index(neighbor)] == i
        print(n, "copies,", (n+1)**len(words), "policies,", valid, "valid,", improved, "improved")
        assert valid and not improved


if __name__ == "__main__":
    check_products()
    check_changes()
