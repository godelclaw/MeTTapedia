"""Cut ranks for physical wires with a cyclic check and an optimal ternary order.

Rank counts live states. A dead state for infeasible prefixes is omitted.
The input is witness.Code. A cut mask uses a one for each wire on the left.
"""
from collections import defaultdict


def hist(columns, q):
    v = [1] + [0]*(q-1)
    for c in columns:
        v = [x + v[i-c] for i, x in enumerate(v)]
    return v


def cut_rank(code, mask):
    """Count attainable (shared assignment, partial sum) pairs."""
    if not isinstance(mask, int) or not 0 <= mask < 1 << len(code.wires):
        raise ValueError("Invalid physical cut")
    sides = [0]*len(code.columns)
    for i, (j, _) in enumerate(code.wires):
        if j is not None:
            sides[j] |= 1 if mask & (1 << i) else 2
    q = code.modulus
    left, right, shared = (hist((c for c, s in zip(code.columns, sides) if s == b), q)
                           for b in (1, 2, 3))
    return sum(count*sum(1 for u, m in enumerate(left)
                         if m and right[(code.target-u-t) % q])
               for t, count in enumerate(shared) if count)


def best(code):
    """Return exact optimum and one physical order attaining it.

    A nonzero ternary column is a signed unit. Negating the label changes
    the target by a constant and preserves all cut ranks.
    """
    if code.modulus != 3:
        raise ValueError("Expected a ternary check")
    groups = defaultdict(list)
    for i, (j, _) in enumerate(code.wires):
        groups[j].append(i)
    free, single, repeated = [], [], []
    for j, block in groups.items():
        if j is None or not code.columns[j]:
            free.append(block)
        elif len(block) == 1:
            single.append(block)
        else:
            repeated.append(block)
    k = len(single) + len(repeated)
    s = len(repeated)
    if not k:
        width = 0 if code.target else 1 + any(
            len(block) > 1 for j, block in groups.items() if j is not None)
    elif k < 4:
        raise ValueError("Expected a full cube or a check on at least four labels")
    else:
        width = 3 if s <= 2 else 4 if s <= 4 else 6
    blocks = free + repeated[:s//2] + single + repeated[s//2:]
    return width, tuple(i for block in blocks for i in block)


def profile(code, order):
    """Evaluate every prefix, including the empty and complete prefixes."""
    if sorted(order) != list(range(len(code.wires))):
        raise ValueError("Use a permutation of the wires")
    mask = 0
    bounds = [cut_rank(code, mask)]
    for i in order:
        mask |= 1 << i
        bounds.append(cut_rank(code, mask))
    return tuple(bounds)
