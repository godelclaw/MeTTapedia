# Compositional matching repair on Lean 4.36

This Lake package checks the graph operations shared with the
[Four Colour development](../README.md). It reads the same Lean sources
as the larger development. The toolchain and Mathlib are pinned here so
the operations can build independently of the classical map libraries.

From the repository root, with Elan installed, run

```sh
cd lean/fourcolor-classical/compositional
lake exe cache get
lake build LocalRepair
```

[LocalRepair](LocalRepair.lean) checks the selected roots and their
dependencies. It allows only propositional extensionality, classical choice
and quotient soundness as axioms, and rejects dependencies on the classical
colouring theorem, discharging and configuration checks. The complete
classical proof and the general spherical supply problem are separate.

## Where the interaction lives

Give each vertex of a finite simple graph a sign. A legal matching must
contain every edge joining equal signs. Write J(p) for these compulsory
edges under signs p. The rank counts unmatched vertices. A switch may
change the signs everywhere while editing matching edges only inside a
chosen region H.

For a switch from p to q, a compulsory edge must change if a compulsory
edge on the other side demands a different partner at either endpoint.
These conflicts are the exact minimum set of edits. Start each matching
with its compulsory edges and add every nonconflicting compulsory edge
from the other side. The two matchings then agree everywhere else.
[LocalConflictWalk](../MettapediaFourColor/LocalConflictWalk.lean) relates
this description to actual transitions. [LocalJointCost](../MettapediaFourColor/LocalJointCost.lean)
also optimizes both ranks at that minimum set of edits.

Sometimes editing more edges **inside the same region** improves the ranks.
The exterior must still be identical on both sides. A path with vertices
0 through 7 illustrates why. Freeze just edge 3–4 and take signs
`01010101` and `01101001`. The latter force edges 1–2 and 5–6.

| Frozen edge 3–4 | Best number of edges under the first signs | Under the second signs |
|---|---:|---:|
| Absent | 4 | 2 |
| Present | 3 | 3 |

The separate optima suggest (4, 3). No choice of the frozen edge realizes it.

## One witness per boundary pattern

A port is a vertex incident to both an editable and a frozen edge.
For **fixed** p, q and H, keep a largest exterior matching per set of
free ports, requiring it to include the compulsory exterior edges of both
fields. Discard infeasible choices. The same saved matching works on both
sides of the switch.

1. Cut any feasible pair at H. Its exterior is common to both matchings.
2. Replace that exterior with the saved one for its set of free ports.
   No interior edge loses an endpoint. Neither rank increases.
3. For each field, put in the compulsory interior edges, rejecting a
   collision. Complete with a maximum matching on the remaining free
   vertices using only H. Each added edge lowers the rank by two.

This proves an exact test for *every pair* of rank bounds, with at most
2^b exterior representatives for b ports. The bound concerns the number of
representatives for a given pair of signs. It gives no bound on the number
of sign fields or the time needed to find representatives. See
[the filling law](../MettapediaFourColor/LocalSharedExterior.lean) and
[the replacement proof](../MettapediaFourColor/LocalBoundaryProfile.lean).

[LocalBufferedSwitch](../MettapediaFourColor/LocalBufferedSwitch.lean)
uses the representatives directly. Let d be the current field's minimum
rank. A step to a field with minimum at most d must admit ranks at most
d + 2s on both sides. If the region policy permits moves of at most two
edges within radius one and s is at least one, a sequence of such steps
ending at minimum zero lifts to a real matching walk from any legal
starting witness. The allowance follows the lowest rank seen so far.
The proof gives a sufficient sequence criterion. Finding such a sequence
for every relevant spherical map remains open.

## Finite control

Run `python3 tools/fourcolor/micromath/embedded/local_reach.py` from the
repository root with NetworkX installed. This Python check compares the
rank bounds and reachability with explicit matching witnesses. On the
dodecahedron it checks 125 fields up to global reversal and 2,155 full
states. Across radius-two tests, 6,040 compatible exterior choices reduce
to 3,880 patterns. With one spare pair the minimum-edit criterion reaches
100 fields, and the regional criterion reaches all 125. These are finite
program checks. The general laws above are Lean proofs. The Python check
does not generate a Micromath certificate.
