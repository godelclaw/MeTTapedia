"""Condense the two full CSV files into lossless Heawood orbit data
and the joint histogram of cubic cut size and Smith factors.
"""

import csv
from collections import Counter
import sys


def read(name):
    with open(name) as f:
        return list(csv.DictReader(f))


def emit(header, data):
    out = csv.writer(sys.stdout, lineterminator="\n")
    out.writerow(header.split())
    out.writerows(data)


def heawood():
    rows = read("other_cuts.csv")
    h = [r for r in rows if r["graph"] == "Heawood"]
    g = [r for r in rows if r["graph"] == "Groetzsch"]
    assert [int(r["side_mask"]) for r in g] == list(range(1024))
    assert all(r["rank_F2"] == r["rank_Q"] == "0" for r in g)
    assert [int(r["side_mask"]) for r in h] == list(range(8192))
    sizes = Counter(int(r["representative_mask"]) for r in h)
    for r in h:
        m = int(r["representative_mask"])
        assert sizes[m] == int(r["orbit_size"])
        assert list(r.values())[2:] == list(h[m].values())[2:]
    assert len(sizes) == 80
    assert Counter(
        int(r["smaller_side_size"]) for r in h if r["rank_F2"] != r["rank_Q"]
    ) == {6: 28, 7: 351}
    balanced = [r for r in h if r["smaller_side_size"] == "7"]
    assert len(balanced) == 1716
    for key, lo, hi in [("rank_F2", 96, 336), ("rank_Q", 105, 339)]:
        values = [int(r[key]) for r in balanced]
        assert (min(values), max(values)) == (lo, hi)
        assert values.count(lo) == 84 and values.count(hi) == 1
        assert int(h[127][key]) == hi
    emit(
        "mask smaller_side orbit_size rank_F2 rank_Q",
        (
            (m, h[m]["smaller_side_size"], sizes[m], h[m]["rank_F2"], h[m]["rank_Q"])
            for m in sorted(sizes)
        ),
    )


def cubic():
    rows = read("cuts.csv")
    hist = Counter(
        (
            r["graph"],
            int(r["cut_size"]),
            int(r["units"]),
            r["nonunit_invariant_factors"],
        )
        for r in rows
    )
    assert len(hist) == 43 and sum(hist.values()) == 1050
    emit(
        "graph cut_size units nonunit_invariant_factors multiplicity",
        ((*t, hist[t]) for t in sorted(hist)),
    )


if __name__ == "__main__":
    {"heawood": heawood, "cubic": cubic}[sys.argv[1]]()
