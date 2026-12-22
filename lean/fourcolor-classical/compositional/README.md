# Compositional matching repair on Lean 4.36

This Lake package checks the graph operations shared with the
[Four Colour development](../README.md). It reads the same Lean sources
as the larger development. The manifest pins Mathlib and the
[map library](https://github.com/corun1024/4ct/tree/3db71e0a786a1f19be04c5266fe3d06fed216885)
from Chris Emery’s Lean port of the Gonthier–Werner formalization.
The graph operations build independently. The final transfer to plane
maps uses the library’s reduction to minimal counterexamples.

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

The default target [PlanarRepair](PlanarRepair.lean) runs the
[matching](../MettapediaFourColor/AugmentAudit.lean) and
[locality](../MettapediaFourColor/LocalAudit.lean) audits. It checks the
conditional conclusions for maps and
[plane drawings](../MettapediaFourColor/LocalReference.lean). The initial
[selection principle](../MettapediaFourColor/AugmentReference.lean)
and the narrower one-pair hypothesis each suffice.

The other default target, [EmbeddedRepair](EmbeddedRepair.lean), checks
a different use of the same witness discipline. For configuration 4,
[the joint diamond argument](../MettapediaFourColor/DiamondJointRepair.lean)
supplies reducibility. It needs no generated bulk certificate. The
[embedded consumer](../MettapediaFourColor/Config4Reconstruction.lean)
takes a contract colouring and returns a colouring of the whole map.
Its `repair_history` theorem traces the actual selected disk through
two insertions. One common colour shift aligns the disk with the chosen
exterior. Every exterior dart reads back that same exterior assignment,
which may differ from the input before recolouring.

The [general reconstruction](../MettapediaFourColor/EmbeddedReconstruction.lean)
can attach any construction relation reaching every complete colouring
of a patch. The audit checks the joint repair and both readback laws.
For the general classical argument, the configuration checks and seven
arity exclusions are explicit inputs to `fourColorTheorem_of_checks`.
The configuration 4 substitution makes an existing repair available to
this consumer. It changes no count in the complete classical proof.

The geometric target also runs the
[intrinsic induction](../MettapediaFourColor/IntrinsicReductionAudit.lean)
and [minimum-degree-five](../MettapediaFourColor/MinimumFiveFanAudit.lean)
audits. These cover the stated classes of spherical triangulations.

[MinimalRepair](MinimalRepair.lean) checks the
[conditional theorem for spherical graphs](../MettapediaFourColor/LocalSphericalSelection.lean).
It includes [GeometricRepair](GeometricRepair.lean), the [one-pair
argument](../MettapediaFourColor/LocalOnePair.lean), and
[SphericalRepair](SphericalRepair.lean) with the
[ladder audit](../MettapediaFourColor/LocalLadderAudit.lean).
Use `lake build LocalRepair` for the graph argument alone.

The [route interpretation](../../mettapedia/Mettapedia/GSLT/Core/RouteWitness.lean)
is shared with the general GSLT library. Splitting a history keeps a
single intermediate state and the witnesses on both sides. For a
[phase query](../MettapediaFourColor/LayerQueries.lean), every new test
reads the same complete assignment. This is what prevents two tests
on the same cycle from silently choosing different phases.

## Where the universal argument stops

The input graph has finite vertices in Lean's `Type`. Each connected component
on at least three vertices carries cyclic orders whose face orbits satisfy
Euler's sphere equation. The stellar construction and cubic dual reduce
this colouring problem to three-edge-colouring bridgeless cubic maps.

Suppose a cubic map has no such colouring. Choose one with as few vertices
as possible, allowing parallel edges in the comparison class. The existing
[selection proof](../../mettapedia/Mettapedia/GraphTheory/FourColor/GoertzelV24SphericalMinimalCounterexampleSelection.lean)
gives the least map a simple graph presentation. The
[minimality argument](../MettapediaFourColor/LocalMinimalInput.lean)
now supplies the inputs to the matching problem.

* In a minimal obstruction every face has at least five darts. Thus
  5F ≤ 3V, and substituting 2E = 3V in V − E + F = 2 gives V ≥ 20.
  The same map has no triangles or quadrangles and satisfies the internal
  connectivity condition.
* Choose any edge, delete its two ends and colour the smaller capped map.
  Lifting gives a conserved field with that edge as its only zero.
  The edge can be specified freely. The resulting fields for different
  edges need not agree.
* In an optimal state, only one pair of vertices remains unmatched.
  A [residual obstruction](../MettapediaFourColor/LocalGeometric.lean)
  survives every disjoint choice of a second matching, satisfies the
  pentagonal constraints and lacks several types of reducible bands.

**Open step.** Supply a new sign field on this residual geometry that
reduces the number of free vertices or ties that number with fewer
compulsory edges. Either conclusion contradicts optimality. The theorem
`spherical_four_of_residual` proves that this step would suffice.
Conversely a Tait colouring gives zero deficiency, so the exchange
proposition and universal spherical cubic Tait colourability are equivalent.
This converse measures the strength of the open claim. The forward
argument uses no such colouring as input.

## Moving a single marked edge

In a cubic graph take two perfect matchings F and H with just one common
edge xy. Call xy the mark. Removing F leaves cycles. On a cycle missing
x and y, H must take every second edge. The first choice fixes the rest.
At x and y the choice is forced because H already uses xy.

To clear a proposed detour from x to y, mark each cycle where the detour
uses an H-edge. Such a cycle must switch its entire alternating choice.
This works exactly when no switch touches x or y and the detour never
asks the same cycle to keep the opposite choice elsewhere. If it works,
the new partner avoids the detour. Its complement then puts x and y on
one cycle. Every cycle is even and alternating two colours on them,
with a third on the partner, finishes the colouring. The
[phase theorem](../MettapediaFourColor/LocalPhaseChoice.lean) proves both
directions of the detour test.

The [short-cycle arguments](../MettapediaFourColor/LocalMarkTravel.lean)
give another option when a detour fails. Keep one whole matching at
each step and move the mark to another edge. In a hypothetical residual
obstruction a pentagon supplies both interior edges of the other arc,
a hexagon supplies two distinct choices, and seven- and eight-cycles
supply at least one. On an [octagon](../MettapediaFourColor/LocalEightPivot.lean)
at most two changes at the original mark are needed before finishing
or finding a new mark. Moving the mark alone gives no decreasing measure.

## How the geometry supplies a choice

Consider a finite simple cubic map on a sphere with cyclic vertex
rotations, no bridges and no cycles of length three or four. Face sizes
count darts. At least twelve distinct pentagons each have a pentagonal
neighbour or at least three incidences with hexagons.

Here is the [count](../MettapediaFourColor/LocalTwelveFaces.lean).
Call the other pentagons isolated for this argument. Each sends one
unit across each edge bordering a face of size at least seven. It
sends at least three. A face cannot receive two units in a row.
At the common vertex the two sending pentagons would meet along
the third edge. An n-sided face with n ≥ 7 therefore receives at
most ⌊n/2⌋ ≤ 3(n−6). Euler gives twelve more pentagons than the sum
of n−6 over these larger faces. At least twelve pentagons remain
after accounting for all senders.

Mark an edge of contact with one of those short neighbours. Try both
initial matchings. A finish means the ends meet off the current
matching, possibly after changing partners once at that same mark.
Otherwise there are **four distinct alternative marks**. Each of the
two original matchings can be kept while moving onto either face.

* On the pentagon, walk round the other side. The two arms at the
  marked edge are off the retained matching. Of the two edges between
  the arms exactly one joins the two marked cycles.
* On a hexagon there are three edges between the arms. The middle
  edge itself can be a link. If both outer edges belong to the
  matching and the middle edge lies on a third cycle, choose the
  phase on that whole cycle that avoids the middle edge. The new
  partner misses the full detour, giving a finish. In the remaining
  cases an outer edge is a link.
* [Girth and cyclic order](../MettapediaFourColor/LocalContactPivot.lean)
  keep the two destinations on opposite faces distinct. A destination
  from one matching cannot equal one from the other because only the
  original mark is shared.

[Contact.of_minimal](../MettapediaFourColor/LocalContactSupply.lean)
proves that a least counterexample has at least twelve such faces.
At each selected contact a starting pair exists and **every** starting
pair has the four alternatives. Different contacts need not have the same
pair. The missing step is to show that some sequence of these or more
general exchanges finishes. A branching process can still cycle.

## How far a failed contact must reach

Hold F fixed. Circle all its edges that can be the sole common edge of
F and a new partner. If F is unfinished these are exactly the edges
joining the two odd complementary cycles. The following test allows a
fresh partner at **any** of the circled edges.

On a pentagon or hexagon touched by a circled edge, either the
short-arc construction finishes or all its vertices are on those two
cycles. In the latter case the circled edges are exactly the changes
of a bit around the face. Hence there are evenly many.

Delete the circled edges and try to join the ends of the original
mark. If no exchange finishes, there are two possibilities.

* If the ends are separated, the [circled edges form a cut](../MettapediaFourColor/LocalSiteCut.lean).
  Each one joins the same two cycles, so restoring any one reconnects
  the ends. Both shores have odd size. Counting endpoints of F on one
  shore makes the number of crossing edges odd. In a least obstruction
  it is at least five. [Internal six-connectivity](../MettapediaFourColor/LocalBeltCount.lean)
  forces a shore of at most five vertices in the equality case.
* If the ends are connected, close a simple connecting path with the
  original mark. This separates the two incident faces in the dual
  graph of circled edges once the original dual edge is removed.
  Each side has odd total degree in the original dual subgraph, so
  each reaches a face with an odd number of circled edges. These
  [two distinct faces](../MettapediaFourColor/LocalDualBypass.lean)
  must each have at least seven sides. The formal separation argument
  [sums face labels](../MettapediaFourColor/LocalFaceSeparation.lean)
  on the spherical rotation.

Thus a single exceptional face of any length cannot explain a failed
bypass. With all faces of size five or six, apply the first case to
each starting matching. The two cuts meet only at the original mark.
[At least nine distinct choices](../MettapediaFourColor/LocalBeltSupply.lean)
are reachable in one exchange class. This does not yet show that the
class contains a successful colouring.

## Why the choice of face matters

There is a [52-vertex example](../MettapediaFourColor/LocalNonagonChoice.lean).
Use whole perfect matchings as nodes. A step through a face is allowed
when two matchings meet in exactly one edge on that face. The edge can
change on every step. From the displayed start the nine-sided face gives
a closed cycle of exactly six matchings. None leaves a bipartite graph
after removal. From each of the six, one step through the neighbouring
pentagon gives a matching with a two-colourable complement.

Lean checks the [rotation and actual incident faces](../MettapediaFourColor/LocalNonagonMap.lean),
the [closed set](../MettapediaFourColor/LocalNonagon.lean) against arbitrary
partners and the full three-colour witnesses. The finite input checks
are computer-assisted. The conclusion concerns this rule for changing
partners. Its six matchings are **not** legal signed states. This
example gives no lower bound for arbitrary walks through legal states.

The [replay and Boolean proofs](../../../tools/fourcolor/micromath/embedded/README.md#choosing-an-incident-face)
separate the numerical search from the reusable decisions.

## Finite geometry

The [dodecahedron](../../mettapedia/Mettapedia/GraphTheory/FourColor/DodecahedronSource.lean)
has 60 darts. A finite check of the rotation verifies that five face steps
return each dart and a single step fixes none. Each period divides the
prime 5, so every face has five darts. There are exactly twelve faces.
This avoids computing the set of all face orbits to verify its size.

The cut coordinates in this argument may start anywhere and run in
either direction. The [rotation](../../mettapedia/Mettapedia/GraphTheory/FourColor/Compositional/CyclicMatchingRotation.lean)
and [reflection](../../mettapedia/Mettapedia/GraphTheory/FourColor/Compositional/FiveCutWordTransfers.lean)
laws work at every positive boundary width. Measure clockwise from one
endpoint of a chord. The second chord crosses precisely when its endpoints
fall strictly on opposite sides of the first chord's other endpoint,
with neither at the origin. A rotation preserves both offsets and a
reflection reverses the order. The other five-cut word checks retain
their finite computations.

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

## Two different costs of long cylinders

With five columns and k + 2 rows, the
[sharp construction](../MettapediaFourColor/FiveCylinderOptimalReduction.lean)
needs exactly ⌊(k + 2)/2⌋ + 2 centres in the simultaneous hole operation.
Each removes six darts. The smaller sphere is even and its three-colouring
lifts to the specified four-colouring. No fixed number of
[closed stars](../MettapediaFourColor/FiveCylinderLocality.lean) covers
the centres as the number of rows grows.

With six columns, one can colour using a fixed alternating rule. But
testing arbitrary joins of the prescribed left and right halves requires
at least 2^(k + 2) different messages from the left. The
[cut theorem](../MettapediaFourColor/CylinderCut.lean) makes each row
carry one independent bit and proves that a join works precisely when
the two words agree. A construction need only produce one agreed word.
