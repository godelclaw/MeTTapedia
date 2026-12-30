"""Direct tests of erasure thresholds, including the parity coordinate."""

from itertools import combinations


def span(columns):
    values = {0}
    for v in columns:
        values |= {w ^ v for w in values}
    return values


def main():
    assert 4 * 5**500 < 6**280 * 4**220
    cube = range(8)
    for f in range(1, 8):
        assert sum((f & v).bit_count() % 2 for v in cube) == 4
    projections = fills = 0
    for size in range(3, 9):
        for subset in combinations(cube, size):
            # For any coordinate projection, every nonempty fiber of this
            # binary linear map has size 2^8 divided by its image size.
            for mask in cube:
                image = span(v & mask for v in subset)
                assert 2 * len(image) >= 1 << mask.bit_count()
                projections += 1
            if size >= 5:
                assert len(span(v | 8 for v in subset)) == 16
                fills += 1
    assert len(span([0, 1])) == 2
    assert len(span([0, 1, 2])) == 4
    assert len(span(v | 8 for v in (4, 5, 6, 7))) == 8
    print(projections, "projection checks,", fills, "joint recovery checks")


if __name__ == "__main__":
    main()
