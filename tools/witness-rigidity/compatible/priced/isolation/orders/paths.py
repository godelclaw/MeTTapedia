"""Color all words by deleting one vertex in each cycle and summing distances."""
from itertools import product


def check(q, n):
    words = list(product(range(q), repeat=n))
    masks = []
    for z in words:
        masks.append(sum(1 << i for i, x in enumerate(words)
                         if all(a != b for a, b in zip(x, z))))
    assert all(mask.bit_count() == (q-1)**n for mask in masks)
    left = (1 << len(words))-1
    colors = {}
    boxes = 0
    while left:
        j = max(range(len(masks)), key=lambda i: (left & masks[i]).bit_count())
        z = words[j]
        selected = left & masks[j]
        # Averaging bound for the deterministic choice.
        assert selected.bit_count()*len(words) >= left.bit_count()*(q-1)**n
        left ^= selected
        while selected:
            bit = selected & -selected
            x = words[bit.bit_length()-1]
            rank = sum((b-a) % q for a, b in zip(x, z))
            colors[x] = boxes, rank
            selected ^= bit
        boxes += 1
    for x in words:
        for delta in product([0, 1], repeat=n):
            y = tuple((a+b) % q for a, b in zip(x, delta))
            if x != y and colors[x][0] == colors[y][0]:
                assert colors[y][1] == colors[x][1]-sum(delta)
    assert boxes <= (len(words)//(q-1)**n+1)*(n*q+1)
    assert len(set(colors.values())) <= boxes*(n*(q-2)+1)
    assert len(words) <= len(set(colors.values()))*(q-1)**n
    return len(words), boxes, len(set(colors.values()))


def main():
    data = [check(q, n) for q in range(2, 7) for n in range(5)]
    print(len(data), "cases, total words, boxes and colors",
          tuple(map(sum, zip(*data))), "last case", data[-1])


if __name__ == "__main__":
    main()
