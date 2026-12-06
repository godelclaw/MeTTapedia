"""Measure the dependency closure after one ordered Lean import is dropped or replaced."""

from functools import cache


def ordered_import_headers(rows):
    """Validate the occurrence positions exported by lean_import_graph.lean."""
    if isinstance(rows, dict):
        rows = rows["modules"]
    graph = {}
    for row in rows:
        name = row["name"]
        if name in graph:
            raise ValueError(f"duplicate module in supplied graph: {name}")
        edges = row.get("importEdges")
        if not isinstance(edges, list) or not all(
            isinstance(e, dict) and type(e.get("order")) is int and e["order"] == i
            and isinstance(e.get("module"), str)
            and all(type(e.get(k)) is bool for k in ("isExported", "isMeta", "importAll"))
            for i, e in enumerate(edges)
        ) or [e["module"] for e in edges] != row.get("imports"):
            raise ValueError(f"{name} has no consistent ordered import header")
        graph[name] = row
    return graph


def import_impact(header, root, owner, position, replacement=None, limit=20):
    """The common graph omits only (owner, position). See reachable_after_replace."""
    if position < 0 or limit < 0:
        raise ValueError("import position and result limit must be nonnegative")
    unavailable = {}
    header = cache(header)

    def edges(name):
        entries, state = header(name)
        if entries is None:
            unavailable[name] = state
            return ()
        return entries

    def retained(start):
        seen = set()
        pending = [start]
        while pending:
            name = pending.pop()
            if name in seen:
                continue
            seen.add(name)
            for entry in edges(name):
                if (name, entry["order"]) != (owner, position):
                    pending.append(entry["module"])
        return seen

    original_edge = next((e for e in edges(owner) if e["order"] == position), None)
    if original_edge is None and owner not in unavailable:
        raise ValueError(f"{owner} has no import at position {position}")
    common = retained(root)
    reachable = owner in common
    old_arm = retained(original_edge["module"]) if reachable and original_edge else set()
    new_arm = retained(replacement) if replacement is not None and reachable else set()
    answer = dict(root=root, owner=owner, position=position, original=original_edge,
                  replacement=replacement, complete=not unavailable, missing_headers=unavailable)
    if unavailable:
        return answer
    before, after = common | old_arm, common | new_arm
    lost, gained = before - after, after - before
    return dict(answer, owner_reachable=reachable, original_modules=len(before),
                proposed_modules=len(after), removed_count=len(lost), added_count=len(gained),
                removed_sample=sorted(lost)[:limit], added_sample=sorted(gained)[:limit],
                reachable_cycle_via_replacement=owner in new_arm)
