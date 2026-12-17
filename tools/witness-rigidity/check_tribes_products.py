"""Cross-check exact product costs using physical and symbolic cubes."""
from itertools import product
from math import prod

from check_tribes import check_partition, dual, masks, measure
from tribes import cost, lift
from tribes_products import joint, product_cost


def compositions(n):
    if n == 0:
        yield ()
    for k in range(1, n+1):
        for rest in compositions(n-k):
            yield (k,) + rest


def accepted(sizes, group_hits):
    for k in sizes:
        if not group_hits & ((1 << k)-1):
            return False
        group_hits >>= k
    return True


def symbolic():
    count = 0
    for s in range(1, 11):
        f = masks(s)
        for sizes in compositions(s):
            words = joint(sizes)
            target = sum(1 << v for v in range(1 << s) if accepted(sizes, v))
            check_partition(lambda w: f(w.replace('+', '1').replace('-', '0')), words, target)
            odd = sum(1 for n in sizes if n % 2 == 0) % 2
            assert all(abs(word.count('*')-word.count('-')) == odd for word in words)
            for m in (2, 3, 10, 15, 23):
                assert sum(m**w.count('-') for w in words) == product_cost(m, sizes)
            count += 1
    print(f"{count} ordered compositions checked through ten groups.")


def all_scores(table):
    """Replace each consecutive pair by its two entries and their sum."""
    if len(table) == 1:
        return table
    a = all_scores(table[::2])
    b = all_scores(table[1::2])
    return a + b + [x+y for x, y in zip(a, b)]


def physical():
    cubes = instances = 0
    for m in (2, 3, 4):
        for s in range(2, 1 + 12//m):
            n = m*s
            f = masks(n)
            block = (1 << m)-1
            by_bits = [sum(1 << i for i in range(s) if (v >> (i*m)) & block == block)
                       for v in range(1 << n)]
            for sizes in compositions(s):
                if len(sizes) == 1:
                    continue
                target = sum(1 << i for i, t in enumerate(by_bits) if accepted(sizes, t))
                # The dual depends only on the total number of groups.
                # The two parity offsets coincide on products with odd factor count.
                if len(sizes) % 2:
                    weights, _ = dual(m, s)
                else:
                    # Add a new group at its winning point to change the offset.
                    longer, _ = dual(m, s+1)
                    weights = longer[-(1 << n):]
                size = product_cost(m, sizes)
                assert measure(weights, target) == size
                assert check_partition(f, lift(m, joint(sizes)), target, weights) == size
                instances += 1
            # Verify every physical subcube once for each parity.
            for k in (s, s+1):
                weights, _ = dual(m, k)
                scores = all_scores(weights[-(1 << n):])
                assert len(scores) == 3**n and max(scores) == 1
                cubes += len(scores)
    print(f"{instances} physical products and {cubes} signed dual inequalities checked.")


def savings():
    for m in (2, 3, 15, 32, 100):
        for sizes in ((2, 2), (2, 3, 4), (2,)*8):
            separate = prod(cost(m, n) for n in sizes)
            both = product_cost(m, sizes)
            assert separate >= both
            print(f"{m=} {sizes=} {separate=} joint={both} ratio={separate/both:.3f}")


if __name__ == '__main__':
    symbolic()
    physical()
    savings()
