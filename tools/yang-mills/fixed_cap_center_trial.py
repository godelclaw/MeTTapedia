"""Exact one-root Maxwell center in the width-four, two-kernel rooted chart."""

from collections import defaultdict
from fractions import Fraction
from itertools import product

from matched_collar_reverse_trial import CORNERS, is_tree, plaquette_slots, step


def half_link(edge):
    site, direction = edge
    return tuple(x // 2 for x in site), direction


def add_older_link(row, edge, coefficient):
    """Linearized older link in the two nested relative root charts."""
    if not is_tree(*edge):
        row[1, edge] += coefficient
    site, direction = edge
    current = half_link(edge)
    if site[direction] % 2 and not is_tree(*current):
        row[0, current] += coefficient


def selected_hessian_row(retained_side):
    current_side = 2 * retained_side
    older_side = 2 * current_side
    edge = ((1, 0, 0, 0), 0)
    selected = (1, edge)
    assert not is_tree(*edge)

    # The older Wilson curl rows through the one free direction-zero root.
    rows = []
    for transverse in (1, 2, 3):
        before = tuple((x - (i == transverse)) % older_side
                       for i, x in enumerate(edge[0]))
        for site in (edge[0], before):
            row = defaultdict(Fraction)
            for slot, sign in plaquette_slots(site, 0, transverse, older_side):
                add_older_link(row, slot, sign)
            assert abs(row[selected]) == 1
            rows.append((1, row))

    # Only the direction-zero incoming mismatches can read this root.
    # The outgoing mismatch only reads the current field.
    incoming_count = 0
    for coarse_site in product(range(current_side), repeat=4):
        row = defaultdict(Fraction)
        current = (coarse_site, 0)
        if not is_tree(*current):
            row[0, current] += 1
        for corner in CORNERS:
            base = tuple(2 * x + b for x, b in zip(coarse_site, corner))
            for site in (base, step(base, 0, older_side)):
                add_older_link(row, (site, 0), Fraction(-1, 16))
        if row[selected]:
            assert row[selected] == Fraction(-1, 8)
            assert all(value == 0 for (layer, _), value in row.items() if layer == 0)
            rows.append((4, row))
            incoming_count += 1
    assert incoming_count == 1

    hessian = defaultdict(Fraction)
    for weight, row in rows:
        for index, coefficient in row.items():
            hessian[index] += weight * row[selected] * coefficient
    return selected, hessian


def check(retained_side):
    selected, row = selected_hessian_row(retained_side)
    diagonal = row[selected]
    assert diagonal == Fraction(97, 16)
    off_diagonal = sum(abs(value) for index, value in row.items() if index != selected)
    amplification = off_diagonal / diagonal
    assert amplification > 1
    # Normalize the cap radius to one. The pinned signs maximize the
    # linear forcing at the selected root, with a strict pin margin.
    pin_radius = (1 + 1 / amplification) / 2
    pins = {index: -pin_radius * ((value > 0) - (value < 0))
            for index, value in row.items() if index != selected and value != 0}
    forcing = sum(row[index] * value for index, value in pins.items())
    center = -forcing / diagonal
    assert max(map(abs, pins.values())) == pin_radius < 1 < center
    assert diagonal * center + forcing == 0
    print(f"L={retained_side}: diagonal={diagonal}, off-diagonal mass={off_diagonal}, "
          f"pin radius={pin_radius}, stationary root={center}, residual=0")


if __name__ == "__main__":
    for side in (3, 4, 6):
        check(side)
