"""Generate compact Lean inputs from the stored rotations. No vertex colours."""

import json
from pathlib import Path
from string import digits, ascii_uppercase, ascii_lowercase

from layers import check, distances, validate

ALPHABET = digits + ascii_uppercase + ascii_lowercase


def mate_paths(rows, h):
    todo = {i for i, r in enumerate(rows) if len(r) % 2}
    paths = [[] for _ in rows]
    while todo:
        a = min(todo)
        todo.remove(a)
        queue, seen = [[a]], {a}
        for path in queue:
            b = path[-1]
            if b in todo:
                todo.remove(b)
                paths[a] = path[1:]
                paths[b] = path[-2::-1]
                break
            for v in rows[b]:
                if h[v] == h[a] and v not in seen:
                    seen.add(v)
                    queue.append(path + [v])
        else:
            raise ValueError("unpaired odd vertex")
    return paths


def emit(name, rows, seed):
    validate(rows)
    h = distances(rows, seed)
    paths = mate_paths(rows, h)
    encoded = []
    for i, around in enumerate(rows):
        path = paths[i]
        codes = [h[i], len(around), *around, path[-1] if path else i, *path]
        check(max(codes) < len(ALPHABET))
        encoded.append('"' + ''.join(ALPHABET[x] for x in codes) + '"')
    print(f"def {name} := decode #[")
    print(",\n".join("  " + ", ".join(encoded[i:i+5]) for i in range(0, len(rows), 5)) + "]")
    print(f"theorem {name}_checked : {name}.check = true := by decide +kernel\n")


if __name__ == "__main__":
    data = json.loads(Path(__file__).with_name("hinge_packings.json").read_text())
    for name, seed in (("turn19", (14, 15)), ("centre19", (2,)),
                       ("left20_22222222", (1, 5)), ("left20_33333333", (4, 12)),
                       ("oneEar", (3, 17, 18, 9, 22)), ("refine42", (12, 38))):
        emit(name, data["turn19" if name == "centre19" else name]["rows"], seed)
