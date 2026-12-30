"""Direct comparison with a register scan on arbitrary pairs of word copies."""

from itertools import product
from operator import xor
from functools import reduce

from views import value


def reference(bits, aux, y, columns, second, q):
    key = aux ^ reduce(xor, (i for i in range(len(bits)) if bits[i]), 0)
    batch = reduce(xor, (col for i, col in enumerate(columns) if y >> i & 1), 0)
    data = sum(bit << i for i, bit in enumerate(second))
    low = batch % q
    high = batch // q >> (2 * key) & 3
    return ((sum(bits) + aux.bit_count() + y.bit_count()) % 2 == 0
            and value(q, data, high * q + low))


def scan(bits, aux, y, columns, second, q):
    parity = key = address = 0
    for i, bit in enumerate(bits):
        if bit:
            key ^= i
            parity ^= 1
    for i in range(q.bit_length() - 1):
        if aux >> i & 1:
            key ^= 1 << i
            parity ^= 1
    for i, col in enumerate(columns):
        if y >> i & 1:
            parity ^= 1
            address ^= (col % q) | (q * ((col // q >> (2 * key)) & 3))
    if parity:
        return 0, []
    high, low = divmod(address, q)
    if high:
        return (low == 0, 0, 1)[high - 1], []
    if low >= len(bits):
        return 0, []
    return second[low], [low]


def main():
    checks = count = 0
    for b in (1, 2, 3):
        q = 1 << b.bit_length()
        rows = q.bit_length() - 1 + 2 * q
        columns = [0] + [1 << i for i in range(rows)]
        words = list(product((0, 1), repeat=b))
        reached = set()
        for bits, aux, y in product(words, range(q), range(1 << len(columns))):
            for second in words:
                out, extra = scan(bits, aux, y, columns, second, q)
                assert out == reference(bits, aux, y, columns, second, q)
                assert len(extra) <= 1
                checks += 1
                if bits == second and extra:
                    count += 1
                    reached.update(extra)
        assert reached == set(range(b))
    print(checks, "physical inputs,", count, "consistent inputs using the last query")


if __name__ == "__main__":
    main()
