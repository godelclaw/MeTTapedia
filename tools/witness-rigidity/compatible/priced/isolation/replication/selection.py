"""Run a concrete selector on a complete hard-family template at a small size."""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import formulas
import probes
from observations import above


def physical(word):
    return tuple(tag >> bit & 1 for tag in word for bit in range(4))


def wiring(d, seed):
    base = physical(formulas.code(0, d, seed))
    p = [(None, bit) for bit in base]
    positions = []
    for i in range(4):
        other = physical(formulas.code(1 << i, d, seed))
        j, = (j for j, v in enumerate(other) if v != base[j])
        assert j % 4 == 0 and not base[j] and p[j][0] is None
        p[j] = i, 0
        positions.append(j)
    return p, positions


def reader(positions, count, reverse):
    # Three terminals, followed by short-circuit evaluation of both edges.
    a, b, c, e = positions
    machine = [None, None, None, (a, 5, 4), (b, 5, 1), (c, 0, 6), (e, 0, 2)]
    if reverse:
        machine[3:] = [(c, 5, 4), (e, 5, 2), (a, 0, 6), (b, 0, 1)]
    start = 3
    for _ in range(count):
        for j in (1, a):
            machine.append((j, start, start))
            start = len(machine) - 1
    return machine, start


def run():
    tested = strict = skipped = multiple = 0
    for d in range(8):
        # The full set and all singletons other than d cover any nonempty row.
        columns = [255] + [1 << i for i in range(8) if i != d]
        for row in range(1, 256):
            assert any((row & col).bit_count() == 1 for col in columns)
        for seed in range(2, 16):
            p, positions = wiring(d, seed)
            label = lambda y: (seed & 1) ^ ((seed >> 1 & y).bit_count() & 1)
            terminal = [0] + [columns.index(1 << next(y for y in range(8)
                             if y != d and label(y) == bit)) for bit in (0, 1)]
            for count in (0, 1, 2, 9):
                for reverse in (False, True):
                    machine, start = reader(positions, count, reverse)
                    compiled = probes.compile_machine(machine, p)
                    assert len(compiled) == len(machine)
                    for x in range(16):
                        word = formulas.code(x, d, seed)
                        inputs = tuple((x >> i) & 1 for i in range(4))
                        assert physical(word) == probes.evaluate(p, inputs)
                        trace, z = probes.raw(machine, start, physical(word))
                        tag, result = probes.translated(compiled, start, inputs)
                        assert tag == "terminal" and result == (probes.project(p, trace), z)
                        short, _ = result
                        assert len(above(short)) <= len(above(trace))
                        assert len(above(short)) <= 1
                        strict += len(above(short)) < len(above(trace))
                        skipped += len(set(short)) < 4
                        multiple += probes.repeats(short) > 1
                        row = sum(formulas.evaluate(word, y) << y for y in range(8))
                        filter_mask = columns[terminal[z]]
                        assert (row & filter_mask).bit_count() == 1
                        assert bool(filter_mask >> d & 1) == formulas.legal(x)
                        tested += 1
    assert min(strict, skipped, multiple) > 0
    print("Selector runs, strict drops, skipped coordinates, multiple excess probes")
    print(tested, strict, skipped, multiple)


if __name__ == "__main__":
    run()
