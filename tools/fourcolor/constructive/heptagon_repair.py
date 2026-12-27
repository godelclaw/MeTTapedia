"""Replay the seven-petal proof with sets of anchored boundary words."""

from ast import literal_eval
from pathlib import Path


def words(prefix=(0,)):
    if len(prefix) == 11:
        if prefix[-1] != 1:
            yield prefix + (1,)
        return
    for x in range(4):
        if prefix[-1] != x:
            yield from words(prefix + (x,))


def fills(w):
    # Interested in the first colour and the allowed next colour.
    palette = set(range(4))
    sectors = [w[:2], w[1:3]] + [(w + w[:1])[j:j+3] for j in range(2, 12, 2)]
    avoid = [set(row) for row in sectors]
    for hub in palette:
        for first in palette - {hub} - avoid[0]:
            allowed = {first}
            for row in avoid:
                choices = allowed - row
                if not choices:
                    break
                allowed = palette - {hub}
                if len(choices) == 1:
                    allowed -= choices
            else:
                if first in allowed:
                    return True
    return False


def successors(w, i, j, d):
    lo, hi = sorted((i, j))
    # If the last position would move, switch its entire pair on the
    # complementary side. Positions 0 and 11 keep their names.
    for pair in ({0, d}, set(range(4)) - {0, d}, set(range(4))):
        yield tuple(x ^ d if x in pair and
                    ((lo < k <= hi) != (hi == 11 and x in (1, 1 ^ d)))
                    else x for k, x in enumerate(w))


def answers(w, blocked, axis, gap):
    def turn(i):
        return w[i] ^ w[(i+1) % 12] != axis

    return turn(gap) and all(any(t not in blocked for t in successors(w, gap, j, axis))
                             for j in range(12) if j != gap and turn(j))


def replay():
    root = Path(__file__).resolve().parents[3]
    source = root / "lean/fourcolor-classical/MettapediaFourColor/LocalPortFixedSeven.lean"
    text = source.read_text().split("def schedule : List ℕ :=", 1)[1]
    requests = literal_eval(text.split("]", 1)[0].strip() + "]")
    proper = set(words())
    blocked = {w for w in proper if not fills(w)}
    print(len(proper), "anchored words,", len(blocked), "initially unfilled")
    if (len(proper), len(blocked)) != (44287, 37667):
        raise ValueError("initial filling")
    for step, code in enumerate(requests, 1):
        axis, gap = divmod(code, 12)
        if axis not in range(3):
            raise ValueError(code)
        blocked = {w for w in blocked if not answers(w, blocked, axis + 1, gap)}
        if step % 10 == 0 or step == len(requests):
            print(step, "requests,", len(blocked), "unresolved")
    if blocked:
        raise ValueError(min(blocked))


if __name__ == "__main__":
    replay()
