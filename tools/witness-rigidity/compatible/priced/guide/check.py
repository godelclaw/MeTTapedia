"""Verify the publication index and its join with the OpenGoat ledger.

Use --history in a clone with the listed commits for the source dependency check.
No network access is required. Supply saved public event pages to verify the receipts.
"""

import argparse
import csv
import importlib
import json
from datetime import datetime, timezone
from pathlib import Path
import re
import subprocess
import sys
from collections import Counter

HERE = Path(__file__).resolve().parent
PRICE = HERE.parent
TOOLS = HERE.parents[2]
ROOT = TOOLS.parents[1]
PROJECT = Path("lean/mettapedia")
sys.path.insert(0, str(PRICE))

audit = importlib.import_module("audit")


def read(name, delimiter):
    with (HERE / name).open(encoding="utf-8", newline="") as stream:
        return list(csv.DictReader(stream, delimiter=delimiter))


def split(text, delimiter):
    return [] if text == "-" else text.split(delimiter)


def commands(row):
    if row["build"] != "-":
        yield row["build"]
    roots = row["audit_roots"]
    if roots != "-":
        yield f"lake env python3 -B ../../tools/witness-rigidity/replay.py {roots}"
    bridge = row["bridge_replay"]
    if bridge != "-":
        yield f"lake env python3 -B ../../tools/witness-rigidity/compatible/priced/{bridge}"


def module_path(m):
    return PROJECT / (m.replace(".", "/") + ".lean")


def verify_rows(rows):
    assert [int(r["row"]) for r in rows] == list(range(1, 143))
    assert len({r["commit"] for r in rows}) == len(rows)
    declared = set()
    for r in rows:
        assert re.fullmatch("[a-f0-9]{40}", r["commit"])
        assert (TOOLS / r["reading"]).is_file()
        assert all(0 < int(x) < int(r["row"]) for x in split(r["imports_from"], ","))
        for cmd in split(r["build"], " && "):
            assert cmd.startswith("lake build ")
            for m in cmd.split()[2:]:
                assert re.fullmatch(r"Mettapedia(?:\.\w+)+", m)
                assert (ROOT / module_path(m)).is_file()
        entries = 0
        for a in split(r["audit_roots"], " "):
            name = a + ".lean"
            assert name not in declared
            declared.add(name)
            lines = (TOOLS / name).read_text(encoding="utf-8").splitlines()
            count = sum(line.startswith("#print axioms ") for line in lines)
            assert audit.ADDITIONS[name] == count
            entries += count
        assert entries == int(r["core_exports"])
        if r["bridge_replay"] != "-":
            assert (PRICE / r["bridge_replay"]).is_file()
    assert declared == {name for name in audit.ADDITIONS if name.endswith("Audit.lean")}
    core = sum(int(r["core_exports"]) for r in rows)
    bridge = sum(
        v for name, v in audit.ADDITIONS.items() if name.endswith("Bridge.lean")
    )
    imports, checks = audit.combined()
    assert core + bridge == sum(audit.ADDITIONS.values())
    assert len(checks) == 2734 + core + bridge
    print(
        len(rows),
        "commits,",
        len(declared),
        "audit roots,",
        core,
        "core exports,",
        bridge,
        "interface exports",
    )
    print(len(checks), "combined checks across", len(imports), "imports")


def verify_ledger(rows, events):
    assert Counter(z["kind"] for z in events) == {"finding": 67, "proposal": 6}
    assert len({z["receipt"] for z in events}) == len(events)
    assert len({z["task"] for z in events}) == 60
    assert len({z["event"] for z in events}) == len(events)
    assert Counter(z["status"] for z in events) == {
        "published": 62,
        "cited answer": 10,
        "declined": 1,
    }
    paid = set()
    total = 0
    for z in events:
        assert re.fullmatch(r"https://opengoat\.com/c/pnp/t/[0-9a-f]{64}", z["task"])
        assert re.fullmatch("[0-9a-f]{64}", z["receipt"])
        if z["related_commit_row"]:
            assert 0 < int(z["related_commit_row"]) <= len(rows)
        if z["decision_event"]:
            assert int(z["event"]) < int(z["decision_event"])
            assert (z["kind"], z["status"]) in [
                ("proposal", "declined"),
                ("finding", "cited answer"),
            ]
        else:
            assert z["status"] == "published"
        if z["points"]:
            assert z["status"] == "cited answer"
            assert z["payment_event"] not in paid
            assert int(z["payment_event"]) > int(z["decision_event"])
            paid.add(z["payment_event"])
            total += int(z["points"])
        else:
            assert not z["payment_event"]
    assert (len(paid), total) == (8, 96)
    print(
        len(events), "public entries,", len(paid), "payment records,", total, "points"
    )


def evidence(rows, pages):
    """Match positive claims to saved public event pages, including shared credit."""
    fields = ("event", "decision_event", "payment_event")
    expected = {int(z[f]) for z in rows for f in fields if z[f]}
    messages = {}
    for page in pages:
        with page.open(encoding="utf-8") as stream:
            for e in json.load(stream)["events"]:
                if e["n"] in expected:
                    messages[e["n"]] = e
    missing = expected - messages.keys()
    if missing:
        raise ValueError(f"Missing events {sorted(missing)}")
    for row in rows:
        post = messages[int(row["event"])]
        key = row["receipt"]
        task = row["task"].rsplit("/", 1)[-1]
        assert post["task"] == task and post["id"] == key
        assert post["by"]["account"] == "godelclaw"
        assert post["body"]["screen"]["class"] == row["kind"]
        assert post["type"] == {"finding": "say", "proposal": "proposed"}[row["kind"]]
        date = datetime.fromtimestamp(post["at"] / 1000, tz=timezone.utc)
        assert date.strftime("%Y-%m-%dT%H:%M:%SZ") == row["utc"]
        if row["decision_event"]:
            d = messages[int(row["decision_event"])]
            assert d["task"] == task
            if row["status"] == "declined":
                assert d["type"] == "declined" and d["body"]["proposal"] == key
            else:
                assert d["type"] == "concluded" and d["body"]["as"] == "accepted"
                assert d["body"]["line"].startswith(f"answered by finding {key[:12]}")
        if row["payment_event"]:
            p = messages[int(row["payment_event"])]
            assert p["task"] == task and p["type"] == "paid"
            assert p["body"]["ref"] == key and p["body"]["to"] == "godelclaw"
            assert p["body"]["points"] == int(row["points"])
    print(len(expected), "matching submission, decision and payment events")


def git(*args):
    return subprocess.check_output(["git", *args], cwd=ROOT, text=True).splitlines()


def history(rows):
    owner = {}
    expr = re.compile(r"^(?:(?:public|meta) )*import\s+(\S+)", re.M)

    def imports(m):
        return expr.findall((ROOT / module_path(m)).read_text(encoding="utf-8"))

    for r in rows:
        index = int(r["row"])
        commit = r["commit"]
        assert git("show", "-s", "--format=%s", commit) == [r["result"]]
        touched = git("diff-tree", "--no-commit-id", "--name-only", "-r", commit)
        paths = [Path(s) for s in touched]
        modules = {
            str(p.relative_to(PROJECT).with_suffix("")).replace("/", ".")
            for p in paths
            if PROJECT in p.parents and p.suffix == ".lean"
        }
        additions = modules - owner.keys()
        assert len(additions) == int(r["new_modules"]), index
        for m in additions:
            owner[m] = index
        deps = {
            owner[n]
            for m in modules
            for n in [m] + imports(m)
            if n in owner and owner[n] != index
        }
        assert sorted(deps) == [int(x) for x in split(r["imports_from"], ",")], index
        pending = [
            name for cmd in split(r["build"], " && ") for name in cmd.split()[2:]
        ]
        seen = set()
        while pending:
            m = pending.pop()
            if m not in seen and m in owner:
                seen.add(m)
                pending.extend(imports(m))
        assert not additions - seen, (index, additions - seen)
    print(len(owner), "project modules with source and build coverage checked")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--history", action="store_true")
    parser.add_argument(
        "--row", type=int, help="print reproduction commands for one row"
    )
    parser.add_argument("--events", type=Path, nargs="+", help="saved public JSON pages")
    args = parser.parse_args()
    rows = read("commits.tsv", "\t")
    if args.row is not None:
        if not 1 <= args.row <= len(rows):
            parser.error("unknown row")
        r = rows[args.row - 1]
        print("#", r["commit"], r["result"])
        print("# Read tools/witness-rigidity/" + r["reading"])
        for c in commands(r):
            print(c)
        return
    if not __debug__:
        parser.error("run with assertions enabled")
    verify_rows(rows)
    ledger = read("ledger.csv", ",")
    verify_ledger(rows, ledger)
    if args.events:
        evidence(ledger, args.events)
    if args.history:
        history(rows)


if __name__ == "__main__":
    main()
