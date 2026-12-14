"""Two presentations of the five-spoke link obstruction and its open control."""

from itertools import combinations


def labelled(closed):
    """Inject five labels into six cyclic slots, respecting consecutive edges."""
    def place(label, slot):
        return 1 + 6 * label + slot

    clauses = []
    for label in range(5):
        row = [place(label, j) for j in range(6)]
        clauses.append(row)
        clauses.extend([-a, -b] for a, b in combinations(row, 2))
    for j in range(6):
        clauses.extend([-place(a, j), -place(b, j)] for a, b in combinations(range(5), 2))
    for i in range(5 if closed else 4):
        for j in range(6):
            clauses.append([-place(i, j), place((i + 1) % 5, (j + 1) % 6),
                            place((i + 1) % 5, (j - 1) % 6)])
    return 30, clauses, {place(i, i) for i in range(5)}


def occupied(closed):
    """Some slot is marked, some slot is missing, marks propagate clockwise."""
    slots = list(range(1, 7))
    clauses = [slots, [-v for v in slots]]
    for j in range(6):
        if closed or j != 4:
            clauses.append([-slots[j], slots[(j + 1) % 6]])
    return 6, clauses, set(slots[:5])


def challenge(folder, name):
    closed = not name.endswith("_open")
    encode = labelled if name.startswith("link_labels") else occupied
    count, clauses, model = encode(closed)
    if name.endswith("_rooted"):
        # Choose the first labelled spoke as slot zero in both presentations.
        clauses.insert(0, [1])
    signed = [i if i in model else -i for i in range(1, count + 1)]
    if all(set(row).intersection(signed) for row in clauses) == closed:
        raise ValueError(f"{name} did not distinguish the cut from the cycle")
    (folder / "input.cnf").write_text(
        f"p cnf {count} {len(clauses)}\n" +
        "".join(" ".join(map(str, row)) + " 0\n" for row in clauses))
    if not closed:
        (folder / "words.model").write_text(
            "s SATISFIABLE\nv " + " ".join(map(str, signed)) + " 0\n")


def instructions(data):
    """Count MiPROOF v1 opcodes before END. The two checkers verify semantics."""
    if data[:8] != b"MiPROOF\x01":
        raise ValueError("unexpected proof version")
    pos = 8
    steps = 0
    arity = (0, 1, 5, 3, 3, 2, 5, 5)
    while pos < len(data) and data[pos] in range(1, len(arity)):
        op = data[pos]
        pos += 1
        for _ in range(arity[op]):
            while pos < len(data) and data[pos] >= 128:
                pos += 1
            pos += 1
        steps += 1
    if data[pos:] != b"\x00":
        raise ValueError("invalid opcode or missing END")
    return steps
