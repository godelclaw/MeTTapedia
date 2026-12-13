"""Construct a pentagonal strip witness from two labelled end rings."""

import argparse
from functools import lru_cache


def parse(word):
    if (len(word) != 5 or not set(word) <= set("0123") or
            any(x == word[i-1] for i, x in enumerate(word))):
        raise ValueError(f"{word!r} is not a proper five-ring over 0123")
    for start in range(5):
        x, y, repeat, z, w = word[start:] + word[:start]
        if x != repeat or w == y:
            continue
        if z == y:
            return start, x + y + w + (set("0123") - set(word)).pop(), True
        return start, x + y + z + w, False
    raise AssertionError("a five-ring must have a repeated colour at distance two")


def pairing(word):
    _, frame, _ = parse(word)
    pairs = sorted("".join(sorted(p)) for p in (frame[:2], frame[2:]))
    return "|".join(pairs)


def moves(word):
    """Only four-colour exits are needed, even for a three-colour input."""
    i, (x, y, z, w), long = parse(word)
    frames = [(0, (z, w, x, y)), (0, (w, z, x, y))] if long else [
        (0, (w, z, x, y)), (2, (y, x, z, w)), (2, (y, x, w, z)), (4, (z, w, y, x))]
    for offset, (a, b, c, d) in frames:
        j = (i + offset) % 5
        row = a + b + a + c + d
        yield row[-j:] + row[:-j]


@lru_cache(maxsize=240)
def first_six(left):
    paths = {left: (left,)}
    for _ in range(6):
        paths = {new: path + (new,) for old, path in paths.items() for new in moves(old)}
    if len(paths) != 40:
        raise AssertionError("incomplete six-band reachability")
    return paths


def band(a, b):
    return all(x != b[i] and x != b[i-1] for i, x in enumerate(a))


def route(left, right, bands):
    if bands < 7:
        raise ValueError("the exact pairing criterion starts at seven bands")
    if pairing(left) != pairing(right):
        return None
    tail = [right]
    for _ in range(bands - 6):
        forward = next(moves(tail[-1]))
        tail.append(forward[-1:] + forward[:-1])
    path = first_six(left)[tail.pop()] + tuple(reversed(tail))
    if len(path) != bands + 1 or path[0] != left or path[-1] != right:
        raise AssertionError("wrong length or changed endpoint")
    for j, word in enumerate(path):
        parse(word)
        if j and not band(path[j-1], word):
            raise AssertionError(f"contact failed at band {j}")
    return path


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("left")
    cli.add_argument("right")
    cli.add_argument("bands", type=int)
    args = cli.parse_args()
    try:
        witness = route(args.left, args.right, args.bands)
    except ValueError as err:
        cli.error(str(err))
    print("Pairings", pairing(args.left), pairing(args.right))
    if witness is None:
        print("Different pairings prevent a joint colouring at every length.")
    else:
        print(*witness, sep="\n")
