"""Finite controls for contingent construction. No proof assistant dependencies."""

from functools import cache
from itertools import product


def partitions(size, prefix=()):
    if len(prefix) == size:
        yield prefix
        return
    for color in range(max(prefix, default=-1) + 2):
        yield from partitions(size, prefix + (color,))


def countdown(size):
    """Fixed transition relation. The goal is state -1."""
    return {(x, a): ({x, a} if x < a else set(range(-1, a)) if x == a else {x})
            for x in range(size) for a in range(size)}


def backup(levels, moves):
    """One synchronous step. Every reported branch has to succeed."""
    return {s for s, menu in moves.items()
            if s not in levels and any(all(child in levels for child in options)
                                       for options in menu)}


def covers(size):
    """Enumerate all antichains of nonempty subsets covering the states."""
    full = (1 << size) - 1

    def extend(family, choices, union):
        if union == full:
            yield family
        while choices:
            mask, *choices = choices
            yield from extend([*family, mask], [x for x in choices if x & mask != mask],
                              union | mask)

    for masks in extend([], list(range(1, full + 1)), 0):
        yield [{i for i in range(size) if mask >> i & 1} for mask in masks]


def check_countdown(overlap=False):
    total, beliefs = 0, 0
    for size in range(1, 6 if overlap else 8):
        graph = countdown(size)
        families = covers(size) if overlap else (
            [{i for i in range(size) if obs[i] == c} for c in set(obs)]
            for obs in partitions(size))
        for buckets in families:
            total += 1
            populations = [frozenset(i for i in range(size) if bits >> i & 1)
                           for bits in range(1, 1 << size)]
            populations = [s for s in populations if any(s <= b for b in buckets)]
            moves = {}
            for s in populations:
                moves[s] = []
                for action in range(size):
                    reach = set.union(*(graph[x, action] for x in s))
                    moves[s].append([frozenset(reach & b) for b in [*buckets, {-1}]
                                     if reach & b])
            levels = {frozenset({-1}): 0}
            k = 0
            while fresh := backup(levels, moves):
                k += 1
                levels.update(dict.fromkeys(fresh, k))
            if not overlap:
                assert k == sum(2 ** len(b) - 1 for b in buckets)
            assert [levels[s] for s in populations] == list(range(1, k + 1))
            beliefs += len(populations)
    source = "antichain covers" if overlap else "partitions"
    print(f"Countdown checked {total} {source} and {beliefs} unfinished populations")


def script_test(family, labels, words, answers, depth, visible):
    """Solve actual response trees, rereading the sensor after transitions.

    A blocked script consists of a word and a terminal answer. None is
    the safe state after a mismatch. In the visible test, only words of
    length depth occur, and matching a whole word precludes success.
    """
    lookup = dict(zip(words, labels))

    def sense(world):
        # A fixed extension of the input labelling to shorter scripts.
        if world is None:
            return labels[0]
        if world in lookup:
            return lookup[world]
        word, ans = world
        return labels[(len(word) + sum(word) + ans) % len(labels)]

    @cache
    def before(states, left):
        cells = {}
        for world in states:
            for c, report in enumerate(family):
                if sense(world) in report:
                    public = visible and world is None
                    cells.setdefault((public, c), set()).add(world)
        return all(after(frozenset(cell), left) for cell in cells.values())

    @cache
    def after(states, left):
        if visible:
            if all(x is None for x in states):
                return True
        elif any(((), w) not in states for w in answers):
            return True
        if not left:
            return False
        for action in (0, 1):
            reach = set()
            for world in states:
                if world is None:
                    reach.add(None)
                    continue
                seq, answer = world
                if seq and seq[0] == action:
                    reach.add((seq[1:], answer))
                else:
                    reach.add(None)
            if before(frozenset(reach), left - 1):
                return True
        return False

    return before(frozenset(words), depth)


def compare(size, depth, visible):
    answers = range(1 if visible else 2)
    lengths = [depth] if visible else range(depth + 1)
    words = [(seq, w) for n in lengths for seq in product((0, 1), repeat=n) for w in answers]
    cases = list(product(range(size), repeat=len(words)))
    groups = [set(j for j in range(size) if mask >> j & 1)
              for mask in range(1, 1 << size) if mask.bit_count() <= len(words)]
    data = []
    for family in covers(size):
        signature = sum(1 << i for i, labels in enumerate(cases)
                        if script_test(family, labels, words, answers, depth, visible))
        small = {i for i, group in enumerate(groups) if any(group <= b for b in family)}
        times = tuple(sum(groups[i] <= g for i in small) for g in groups)
        data.append((signature, small, times))
    for (good1, small1, times1), (good2, small2, times2) in product(data, repeat=2):
        assert (good1 & good2 == good2) == (small1 <= small2)
        assert all(x <= y for x, y in zip(times1, times2)) == (small1 <= small2)
    print(f"visible={visible} depth={depth} arity={len(words)} "
          f"tested {len(cases) * len(data)} sensor labellings, {len(data)**2} ordered pairs")


if __name__ == "__main__":
    check_countdown()
    check_countdown(overlap=True)
    compare(4, 1, True)
    compare(4, 2, True)
    compare(4, 0, False)
    compare(3, 1, False)
