# Compositional matching repair on Lean 4.36

This Lake package checks the graph operations shared with the
[Four Colour development](../README.md). It reads the same Lean sources
as the larger development. The toolchain and Mathlib are pinned here so
the operations can build independently of the classical map libraries.

From the repository root, with Elan installed, run

```sh
cd lean/fourcolor-classical/compositional
lake exe cache get
lake build
```

[LocalRepair](LocalRepair.lean) checks the selected roots and their
dependencies. It allows only propositional extensionality, classical choice
and quotient soundness as axioms, and rejects dependencies on the classical
colouring theorem, discharging and configuration checks. The complete
classical proof and the general spherical supply problem are separate.

The default target [GeometricRepair](GeometricRepair.lean) checks the
reduction to [one exposed pair](../MettapediaFourColor/LocalOnePair.lean)
and the [remaining geometric hypotheses](../MettapediaFourColor/LocalGeometric.lean).
It includes [SphericalRepair](SphericalRepair.lean), which checks the
[ladder audit](../MettapediaFourColor/LocalLadderAudit.lean) and actual
rotation systems. Use `lake build LocalRepair` for the graph argument alone.

The geometric implication has a precise gap. On the specified cubic
spheres, given a one-zero flow at each edge, a counterexample would
supply an optimal matching with just two free vertices. It would also
survive every disjoint choice of the second matching, satisfy the
pentagonal constraints and lack several types of reducible bands.
A sign change that reduces the number of free vertices, or leaves it
unchanged and reduces the number of compulsory edges, would give a
contradiction. The existence of such a change is open.

The [width-six theorem](../MettapediaFourColor/LocalSixEdits.lean) allows
arbitrary intermediate ranks. [Thirty edits](../MettapediaFourColor/LocalEscortCore.lean)
per move suffice with strictly decreasing rank from the compulsory edges
of any maximum cut. Both constructions take a Tait colouring as input.
They do not supply a colouring or bound the radius of those edits.

## The same sphere can trap one start and admit a simple repair from another

A sign field divides the vertices into two sets. Edges staying in either
set must be matched. A cut is maximum when the number of these compulsory
edges is as small as possible. A legal state also allows extra matching
edges. A move can reassign signs anywhere. Its radius measures only the
matching edges that changed.

Fix any nonnegative integer k. Set m = 6k + 24 and h = 2k + 12. Draw
2m vertical columns with rows 0 through h. In row t join column j to
j + 1 modulo 2m when j and t have opposite parity. At each end fold
the 2m slots into two rails of m slots each. At the second end reflect
the labels by j ↦ 5 − j modulo 2m. Each rail has m − 2 posts. Attach
slots 0 and 1 to the first post, the last two to the last post, and
each intervening slot to its own post. Put a tie vertex between every
two consecutive posts. Join opposing ties by crossbars.

[The embedding theorem](../MettapediaFourColor/LocalLadderEndpoint.lean)
gives a bridgeless cubic sphere. Cyclic cuts have size at least five,
and a cyclic five-cut has at most five vertices on one side. The same
result includes a proper three-edge colouring.

**Trapped start.** Give consecutive rows opposite signs. Give all posts
the opposite sign to the end rows and all ties the opposite sign to the
posts. Match the horizontal rungs and the crossbars. This leaves exactly
4(m − 2) posts free. A single ball of radius k misses a cap and at least
one of two widely separated routes joining its rails. Along an unchanged
unmatched edge the two endpoint signs must both flip or both stay put.
The surviving route makes the two far rails agree about this flip.
[Propagation](../MettapediaFourColor/LocalLadderRelay.lean) forces the
original matching everywhere. [Induction on moves](../MettapediaFourColor/LocalLadderLocked.lean)
allows the ball to move and the rank to fluctuate without limit.
The matching never changes. With two radius-two balls and at most
six edits per step, [a walk to completion exists](../MettapediaFourColor/LocalLadderRepair.lean).

**A maximum cut.** Alternate signs both vertically and horizontally.
On each rail give all posts the sign of its even slots and all ties
the other sign. Precisely the even slot attachments are compulsory.
Pair slots 0 and 1, 2 and 3, and so on. Within each pair, travel down
one row, across one rung and back. The two attachments close that path
through one post or through two posts and a tie. These cycles of length
five or seven are vertex-disjoint. Every cut misses at least one edge
per odd cycle. Our cut misses exactly one, proving
[optimality](../MettapediaFourColor/LocalLadderPeak.lean).

**Finish without changing signs.** Keep the crossbars. Each post takes
its middle attachment except the first, which takes slot 0. Only slot 1
and the last slot on each rail remain. The far fold pairs the two last
slots. At the near fold the two slots numbered 1 are the ends of a
path on eight vertices. Replace its three horizontal rungs by four
vertical edges. Use every remaining interior rung. This describes one
[perfect matching](../MettapediaFourColor/LocalLadderPartner.lean) containing
all compulsory edges. Starting with just those compulsory edges, add
the other edges of this matching one at a time. Each step frees no
vertex and covers two more. The path change above describes how to
choose the final matching, so the actual schedule never has to remove
a rung. [The strict path theorem](../MettapediaFourColor/LocalLadderBest.lean)
bounds both edit count and radius by one.

The trapped start [fails to maximize the cut](../MettapediaFourColor/LocalLadderPeakAudit.lean).
Thus these maps separate arbitrary starts from a favourable maximum cut.
Whether some bounded radius suffices from a well-chosen maximum cut on
**every** map in the target class remains open.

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
representatives for a given pair of signs. To find them, reserve a
subset of ports, force the union of both exterior requirements and find
a maximum matching on the remaining unreserved exterior vertices. Reject
incompatible requirements. The new exterior may leave additional ports
free. The old interior fillings still fit and the exterior has at least
as many edges. Two further matching problems optimize the two interiors.
The number of sign fields remains unbounded. See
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
to 3,880 patterns. Maximizing with reservations selected 3,820 distinct
representatives in this run. With one spare pair the minimum-edit criterion reaches
100 fields, and the regional criterion reaches all 125. These are finite
program checks. The general laws above are Lean proofs. The Python check
does not generate a Micromath certificate.

## The last two unmatched vertices

Suppose a legal matching M leaves exactly x and y free in a cubic graph.
A perfect matching B disjoint from M always exists. Here is the count.

1. Delete M. All vertices now have degree two except x and y, which
   have degree three. The two sides of the given bipartition have the
   same degree sum. If both exceptions were on one side, that side
   would have exactly one fewer vertex. The total would then be odd.
   But M covers all except two vertices in pairs.
2. With one exception per side, any set of n vertices on one side sends
   at least 2n edges to its neighbours. If there are m neighbours, they
   receive at most 2m + 1 edges. Hence n ≤ m. Hall's theorem supplies B.
3. Deleting B from the original graph leaves cycles. On each cycle M
   already pairs all vertices except possibly x and y. If they lie on
   the same cycle, every cycle is even. Alternating along the cycles
   finishes the edge colouring. If they lie on different cycles, both
   cycles are odd and this choice of B cannot finish.

[The matching argument](../MettapediaFourColor/LocalPairComplement.lean)
also works after selecting the exposed pair. At deficiency two,
[the selection theorem](../MettapediaFourColor/LocalPairChoice.lean)
gives one common witness for any two exposable vertices on opposite sides.

### Allowing B to use edges of M

Each shared edge has to leave M. This frees both its ends. The new
demands are the original free vertices and the ends of the shared edges.
Let A be the permitted edit region. A perfect matching K disjoint from B
can agree with M everywhere outside A exactly when

* all shared edges lie in A, and
* each component of A after deleting B has an even number of demands.

Join pairs of demands within each component. Toggle an edge if an odd
number of the joining paths use it. Every vertex then has odd degree in
the new matching. Only two edges outside B are available there, so odd
means exactly one. This produces K and leaves B intact. Conversely,
taking the symmetric difference with K gives precisely that parity law.

For a single shared edge and two separated demands the rule is especially
simple. One released end has to reach x, the other y. More generally
each cut separating x and y that no editable edge outside B can cross
must contain a shared edge. A collection of such cuts with no shared
edge crossing two gives a lower bound on releases for the chosen B.

[Exact edits and reconstruction](../MettapediaFourColor/LocalPairRelease.lean)
· [one shared edge](../MettapediaFourColor/LocalPairBridge.lean)
· [cut lower bound](../MettapediaFourColor/LocalReleaseCuts.lean)

On the cubic dual of a 20-vertex triangulation, two fixed sign fields
each have a unique optimal matching M with two free vertices. Each M
admits four disjoint choices of B. All four separate the exposed pair.
To finish, the minimum number of shared edges is one for the first M
and two for the second. These are finite [program checks](../../../tools/fourcolor/micromath/embedded/pair_complement.py).
The choice of signs matters. Neither example rules out choosing a better
initial field. Finding a successful choice on every required spherical
map remains open.

### Choosing the two matchings together

Suppose an edge set A may change. Keep the matching edges outside A
fixed and call them P. Mark each vertex left uncovered by P. Assign any
subset T of A to the first matching. The [exact criterion](../MettapediaFourColor/LocalParityPartition.lean)
asks for **one** choice of T that passes both tests.

1. Every component using T contains evenly many marked vertices.
2. Every component using all graph edges outside T and P has even order.

Count isolated vertices as components in both tests. To see why this
works, pair the marks by paths in T and add those paths modulo two to P.
Every vertex now has odd incidence. At least one edge at each vertex
is therefore reserved. The graph for the second test has degree at most
two. Pair its vertices by paths in the same way. Odd incidence there
means exactly one edge per vertex. This second matching leaves at most
two edges per vertex available to the first, so its odd incidence also
means exactly one. Neither matching can conflict with the other.

Conversely, from a successful terminal matching take its editable
edges as T. The bipartite two-regular complement has a perfect matching,
which witnesses the second test. This also explains why the tests
apply when several separated regions must cooperate.

With two unmatched vertices, a strict move must finish. The number of
unmatched vertices changes by an even number. Hence the criterion
decides [strict reachability](../MettapediaFourColor/LocalSplitFinish.lean)
for any permitted family of regions at rank two. Finding a suitable
allocation of edges on every required map remains open.

The [finite control](../../../tools/fourcolor/micromath/embedded/pair_split.py)
examines the two sign fields above. For each, five edits suffice to
cover all vertices by a matching. The two parity tests can each pass
on those five edges with different allocations. Neither admits a
common allocation there. Completing with a valid sign field takes a
minimum of 13 and 11 edits respectively.
