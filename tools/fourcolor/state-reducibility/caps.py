"""Independent cap enumeration for Baldridge--McCarty, arXiv:2412.18558v1.

Caps retain a joint endpoint matching and a set of arc interactions. No
colouring possibility is replaced by an independent marginal. The notebook
mode reproduces its precise six-spoke filter, including one permissive typo.
"""
from __future__ import annotations

from dataclasses import dataclass
from itertools import combinations, permutations, product


@dataclass(frozen=True)
class CapShape:
    arcs: tuple[tuple[int, int], ...]
    spoke_interactions: int
    mandatory_interactions: int
    caps: tuple[int, ...]


def unoriented_cover(perm: tuple[int, ...]):
    """Cycles of a derangement, independently of orientation within a cycle."""
    seen, cycles = set(), []
    for start in range(len(perm)):
        if start in seen:
            continue
        cycle, vertex = [], start
        while vertex not in seen:
            seen.add(vertex)
            cycle.append(vertex)
            vertex = perm[vertex]
        if len(cycle) == 1:
            return None
        if len(cycle) > 2 and cycle[1] > cycle[-1]:
            cycle = [cycle[0]] + cycle[:0:-1]
        cycles.append(tuple(cycle))
    return tuple(cycles)


def basic_matchings(spokes: int):
    """Choose one endpoint matching per unoriented spoke-cycle cover.

    Moving twists at the spokes into the patch state allows this choice of
    representative. All positions are retained; rotations are not quotiented.
    """
    covers = {cover for perm in permutations(range(spokes))
              if (cover := unoriented_cover(perm)) is not None}
    matchings = set()
    for cover in covers:
        arcs = []
        for cycle in cover:
            arcs.extend(tuple(sorted((2*a + 1, 2*b)))
                        for a, b in zip(cycle, cycle[1:] + cycle[:1]))
        matchings.add(tuple(sorted(arcs)))
    return tuple(sorted(matchings))


def separating_clauses(arcs, pair_index, notebook_v1: bool):
    """Necessary separation: a contact cannot bypass a noncontacting arc.

    The first notebook misses one endpoint alternative in its second pattern,
    fourth case: f==7||f==10 instead of f==9||f==10 (one-based labels).
    Omitting that exact clause reproduces its larger cap list. It omits no cap
    accepted by the geometric filter; the extra 162 are unused by the reducer.
    """
    clauses = set()
    for middle, (a, b) in enumerate(arcs):
        inner, outer = [], []
        for i, (c, d) in enumerate(arcs):
            if i == middle:
                continue
            if a < c < d < b:
                inner.append(i)
            elif d < a or b < c or (c < a and b < d):
                outer.append(i)
        for i in inner:
            for j in outer:
                # The omitted literal notebook condition, in zero-based labels.
                if (notebook_v1 and arcs[i] == (7, 8)
                        and arcs[j][0] == 0 and arcs[j][1] in (2, 3)
                        and arcs[middle][0] == 5 and arcs[middle][1] in (10, 11)):
                    continue
                contact = 1 << pair_index[tuple(sorted((i, j)))]
                sides = ((1 << pair_index[tuple(sorted((middle, i)))]) |
                         (1 << pair_index[tuple(sorted((middle, j)))]))
                clauses.add((contact, sides))
    return tuple(sorted(clauses))


def enumerate_caps(spokes=6, *, notebook_v1=False):
    """Enumerate matching/interaction signatures, not external graph colourings.

    For more spokes, separating clauses are only necessary conditions; no
    claim of geometric realizability of every returned signature is made.
    Overapproximations are safe for a successful universal extension check,
    but a failed signature still requires a realizability audit.
    """
    if notebook_v1 and spokes != 6:
        raise ValueError('The pinned notebook filter has six spokes.')
    pair_index = {pair: i for i, pair in
                  enumerate(combinations(range(spokes), 2))}
    shapes, candidates = [], 0
    for arcs in basic_matchings(spokes):
        owner = {p: i for i, arc in enumerate(arcs) for p in arc}
        at_spokes = {tuple(sorted((owner[p], owner[p+1])))
                     for p in range(0, 2*spokes, 2)}
        assert all(i != j for i, j in at_spokes)
        implicit = sum(1 << pair_index[pair] for pair in at_spokes)
        mandatory = available = 0
        for (i, j), bit in pair_index.items():
            if (i, j) in at_spokes:
                continue
            available |= 1 << bit
            a, b = arcs[i]
            c, d = arcs[j]
            if a < c < b < d:
                mandatory |= 1 << bit
        clauses = separating_clauses(arcs, pair_index, notebook_v1)
        optional = available ^ mandatory
        accepted, sub = [], optional
        while True:
            mask = sub | mandatory
            candidates += 1
            if all(not mask & contact or (mask | implicit) & sides
                   for contact, sides in clauses):
                accepted.append(mask)
            if sub == 0:
                break
            sub = (sub - 1) & optional
        shapes.append(CapShape(arcs, implicit, mandatory,
                               tuple(sorted(accepted))))
    return tuple(shapes), {
        'basic_caps': len(shapes),
        'candidate_caps': candidates,
        'filtered_caps': sum(len(s.caps) for s in shapes),
    }


def colour_cap(shape: CapShape, colours=3):
    """Joint colourings normalized at the two sides of the first spoke."""
    pairs = tuple(combinations(range(len(shape.arcs)), 2))
    assert 0 in shape.arcs[0] and 1 in shape.arcs[1]
    for tail in product(range(colours), repeat=len(shape.arcs)-2):
        word = (0, 1) + tail
        different = sum(1 << i for i, (a, b) in enumerate(pairs)
                        if word[a] != word[b])
        if not shape.spoke_interactions & ~different:
            yield word, different
