"""Direct checks of the column obstruction and the list budget."""
from itertools import product


def edge_rows():
    # A two-edge path. A formula word is coded by nonempty conjunctions.
    edges = (3, 6)
    for terms in product(range(1, 8), repeat=3):
        def active(x):
            return {i for i, t in enumerate(terms) if x & t == t}
        if any(bool(active(x)) != any(x & t == t for t in edges) for x in range(8)):
            continue
        yield [active(x) for x in range(8)]


def verify():
    templates = collisions = sharp = budgets = 0
    universe = tuple(range(4))
    partition = ({0, 1}, {2, 3})
    for rows in edge_rows():
        for g, d in product(product(range(3), repeat=4), universe):
            models = [{d} | {i for i in universe if g[i] in row} for row in rows]
            assert models[0] == {d}
            assert models[3] & models[6] == {d}
            templates += 1
            for col in partition:
                if d in col:
                    assert len(models[0] & col) == 1
                    assert any(len(models[x] & col) == 1 for x in (3, 6))
                    collisions += 1
            for absent in universe:
                col = set(universe) - {absent}
                if d in col and all(len(models[x] & col) >= 2 for x in (3, 6)):
                    assert all((len(row & col) == 1) == (not enabled)
                               for row, enabled in zip(models, rows))
                    sharp += 1
    assert collisions == templates and sharp
    for v, d in product(range(1, 257), range(2, 12)):
        n = (v**(d+1)).bit_length()-1
        size = max(v, 32*(n+2))
        k = size**d//2
        assert 2**n <= k*49*v
        assert k+(n+2)*8*(size+1) <= size**d
        budgets += 1
    return templates, collisions, sharp, budgets


if __name__ == "__main__":
    print(verify())
