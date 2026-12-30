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

[Alternating circuits](#alternating-five-turns-at-two-pentagons) force
a repair when two adjacent outer tips both avoid the conflict colour.

[Mixed fans](#three-exchanges-on-a-mixed-fan) admit arbitrarily many changes
of side colour under a common post condition. [The wheel test](#the-exact-conflict-on-a-wheel)
characterizes the obstruction with a fixed exterior.

[A widened cut](#splitting-a-widened-cut) combines independent colourings of the two sides
while preserving one phase of exchanges from a specified lift.

[Trapped six-site rims](#why-a-trapped-rim-must-have-different-interiors)
require at least 216 distinct exterior edge assignments.
The [joint sector test](#reading-the-whole-exterior-at-once) raises this
to 324 on a triangulated disk with an additional finite program check.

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

[FamilyRepair](FamilyRepair.lean) checks the geometric and repair
audits in the same default build. The counts name roots within each
audit. Their dependency closures overlap.

| Audit | Roots | Content |
| --- | ---: | --- |
| [Near-linear diamonds](../MettapediaFourColor/NearLinearDiamondAudit.lean) | 23 | Two exact source presentations and their shared repair |
| [Diamond profiles](../MettapediaFourColor/DiamondProfileAudit.lean) | 25 | Reconstruction without the original 1, 2 and 4 certificates |
| [Five-ring transport](../MettapediaFourColor/FiveRingAudit.lean) | 58 | Pentagonal boundary transport |
| [Hinges](../MettapediaFourColor/HingeAudit.lean) | 42 | Joint choices at a hinge |
| [Joint wheels](../MettapediaFourColor/JointWheelConstructiveAudit.lean) | 24 | Separated stars, one smaller map and simultaneous repair |
| [Five/six operations](../MettapediaFourColor/NativeFiveSixOperationAudit.lean) | 8 + 6 | Geometric supply and consumers, with a retained diamond profile |
| [Five/six induction](../MettapediaFourColor/FiveSixJointAudit.lean) | 179 | Unconditional colouring through 18 vertices and the conditional joint induction |
| [Distance layers](../MettapediaFourColor/LayerAudit.lean) | 29 | Layer recognition and geometric consumers |
| [Wheel supply](../MettapediaFourColor/JointWheelSupplyAudit.lean) | 15 | Separation of the regions used by simultaneous reductions |
| [Wheel examples](../MettapediaFourColor/JointWheelExamplesAudit.lean) | 20 | Two actual colourable consumers |
| [Geometric constructions](../MettapediaFourColor/GeometricCoreCheckpointAudit.lean) | 50 | Boundary corners, palette layers and strip joins |
| [Joint boundary](../MettapediaFourColor/JointBoundaryAudit.lean) | 30 + 26 + 4 | An arbitrary collar length with a fixed cap colouring and an obstruction to prescribed transport |
| [Branching junction](../MettapediaFourColor/BranchingJunctionAudit.lean) | 32 + 19 | Geometry and phase compatibility |
| [Branching closure](../MettapediaFourColor/BranchingClosureAudit.lean) | 20 + 19 | Ternary choices and loop components |
| [Loop history](../MettapediaFourColor/LoopHistoryAudit.lean) | 5 | The switches produce the actual field used to reconstruct the junction |

Two native audits cover [duality](../MettapediaFourColor/NativeFiveSixDualAudit.lean)
and [simplicity](../MettapediaFourColor/NativeFiveSixSimpleAudit.lean).
The [planar closure audit](../MettapediaFourColor/PlanarGraphBoundaryAudit.lean)
checks how a disk supplies the exterior hypothesis. Nine strip audits
then test the same principle on D0099. Here **port six** names a position
on an eleven-port boundary. The [disk theorem](../MettapediaFourColor/StripSixJointReconstruction.lean)
assumes the specified occurrence and initial colour pattern. It proves
strict vertex descent and reconstructs a whole colouring agreeing with
one recoloured exterior. The [mixed example](../MettapediaFourColor/StripSixMixedExample.lean)
shows why arbitrarily many switches of one fixed colour pair can fail.

The [bounded theorem](../MettapediaFourColor/FiveSixEighteen.lean) covers
every finite connected simple spherical triangulation with degrees five and
six through 18 vertices. At order 18 the six vertices of degree six can
form a belt, which has its own colouring argument. The
[joint induction](../MettapediaFourColor/FiveSixJointInduction.lean) at
arbitrary size still needs a proof for residual sources of orders 19–72
and for auxiliary maps that escape the existing reductions.

The third default target, [EmbeddedRepair](EmbeddedRepair.lean), checks
a different use of the same witness discipline. For configuration 4,
[the joint diamond argument](../MettapediaFourColor/DiamondJointRepair.lean)
supplies reducibility. It needs no generated bulk certificate. The
[embedded consumer](../MettapediaFourColor/Config4Reconstruction.lean)
takes a contract colouring and returns a colouring of the whole map.
Its `repair_history` theorem traces the actual selected disk through
two insertions. One common colour shift aligns the disk with the chosen
exterior. Every exterior dart reads back that same exterior assignment,
which may differ from the input before recolouring.
This target also checks the [transfer](../MettapediaFourColor/TriangleChainTransferAudit.lean)
and [minimum cost](../MettapediaFourColor/TriangleChainMinPlusAudit.lean)
laws along boundary triangles and an [obstruction to extending a
contract](../MettapediaFourColor/TriangleChainContractObstructionAudit.lean).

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
* The [separated-face theorem](#two-sites-can-borrow-one-colour)
  covers any number of large faces at pairwise dual distance at
  least six. A remaining obstruction has two distinct faces of
  size at least seven within five steps.
* [Every pentagon must approach a pair](#every-pentagon-must-approach-a-pair).
  Given the exterior fields supplied in the residual problem,
  each pentagon in an unresolved map is within four dual steps
  of a large face which has a second large face within five.
* [Every original five/six sphere](#all-original-fivesix-spheres)
  is four-colourable, with no bound on its size. A cyclic cut and
  the wheel argument cover complementary cases.
* [Cuts that preserve the degree bound](#cutting-without-raising-a-degree)
  extend this to maximum degree six and to mixtures with Eulerian
  pieces and capped antiprisms.
* [A joint choice across a pentagon](#a-joint-choice-across-a-pentagon)
  keeps the same degree bounds when neither shore is a single cap.
* [One large vertex per piece](#one-large-vertex-per-piece)
  gives a closed induction with no upper bound on that degree.
* [A straight return to a five](#a-straight-return-to-a-five)
  gives a joint contraction and a test for restoring a row of any length.
* [Three paths at a five beside a six](#three-paths-at-a-five-beside-a-six)
  decide whether any sequence using one split of the palette can work.
* [Four tips on reopening](#four-tips-on-reopening) gives all simultaneous
  switch choices when the quotient colouring is stationary.
* [Five switches and a count](#five-switches-and-a-count) restores the
  tips or finishes, and turns an imbalance into a short repair.
* [Three switches to line up a six](#three-switches-to-line-up-a-six)
  supplies a paired field directly and gives a count for a specified axis.
* [Two hexagons between two pentagons](#two-hexagons-between-two-pentagons)
  forces a repair whenever a chain of comparisons returns to one input.
* [Following the pentagons](#following-the-pentagons) shows where
  a failed repair forces two large faces across the same edge.
* [A wheel with a pentagonal neighbour](#a-wheel-with-a-pentagonal-neighbour)
  forces a large face immediately next to every coupled pentagon.
* [Two large faces near each pentagon](#two-large-faces-near-each-pentagon)
  proves that pairwise distance at least four suffices.
* [Two poles of arbitrary degrees](#two-poles-of-arbitrary-degrees)
  colours every spherical triangulation with at most two vertices
  of degree above six, and allows a different pair in each piece.
* [A fork or four short rims](#a-fork-or-four-short-rims)
  locates positive curvature among nearby large faces when
  residual improvement fails.
* [A fork is necessary](#a-fork-is-necessary) shows that a residual
  failure requires a large face with two other large faces within
  three steps. It uses a seven-petal repair and split curvature.
* [Colouring separated pairs from geometry](#colouring-separated-pairs-from-geometry)
  removes the initial colouring hypothesis for that class and
  gives a twelve-pattern strategy with one exposed neighbour.
* [A budget for branching faces](#a-budget-for-branching-faces)
  permits branching and gives a necessary alternative for
  residual failure in terms of short cycles and face lengths.
* [When branches cost nothing](#when-branches-cost-nothing)
  permits arbitrarily many branches and drops the forest
  condition when the companions are sufficiently far apart.
* [Four possible positive rims](#four-possible-positive-rims)
  reduces the cost to three face lengths and forces six
  actual occurrences if improvement fails under separation five.
* [Five steps between companions](#five-steps-between-companions)
  repairs every positive profile with a common edge update
  and removes the remaining cost under this separation.
* [Two paths through adjacent middles](#two-paths-through-adjacent-middles)
  allows many four-step paths and singles out the special
  pair of routes needed in the remaining problem.
* [Two wings with one exterior](#two-wings-with-one-exterior)
  handles touching large vertices and proves a forest theorem
  with no contribution from degree seven.
* [Four contacts per bare pentagon](#four-contacts-per-bare-pentagon)
  uses two-step incidence counts even when large stars overlap.
* [Why adjacent sevens can be allowed](#why-adjacent-sevens-can-be-allowed)
  uses an even bound on the weight paid by each large vertex.
* [Starting outside a hole](#starting-outside-a-hole)
  supplies the exterior colouring even with cycles of sevens.
* [Three sevens anywhere](#three-sevens-anywhere)
  allows triangles among the large vertices and proves the full
  dart induction for that degree domain.
* [Count a rim once](#count-a-rim-once)
  keeps one neighbour of arbitrary degree in the exterior and
  combines two charges on a single rim.
* [Two pentagon neighbours](#two-pentagon-neighbours)
  counts unused units on every large rim and forces at least
  four large vertices if the supplied repairs fail.
* [Contract toward a large vertex](#contract-toward-a-large-vertex)
  closes the induction for up to three large vertices per piece.
  Their degrees and pairwise distances are unrestricted.
* [Why four large vertices suffice](#why-four-large-vertices-suffice)
  reads the demand at each hexagon. The equality case on a
  nine-position rim forces three copies of the same block.
* [When two hexagons ask for help](#when-two-hexagons-ask-for-help)
  proves the five-large-vertex bound. The exterior supply
  argument works for arbitrarily many large vertices.
* [Keeping several neighbours](#keeping-several-neighbours)
  reconstructs the whole wheel on one exterior. The new
  budget counts large neighbours even in arbitrarily large clusters.
* [Surviving large vertices](#surviving-large-vertices)
  carries their edges through the induction. Two independent
  large vertices suffice as an upper bound. A cycle through
  seven large vertices or a cubic spanning graph on eight also works.
* [Why a bare pentagon costs four](#why-a-bare-pentagon-costs-four)
  uses the odd rim to force sixteen sites among degree-seven
  vertices and certain pentagons.
* [Bare pentagons form disjoint pairs](#bare-pentagons-form-disjoint-pairs)
  repairs two shared sides together, even when the exterior visits
  a vertex more than once.
* [Why the last shared pair disappears](#why-the-last-shared-pair-disappears)
  uses the whole ring of five hexagons around one bare pentagon.
  Each such pentagon then requires five separate incidences.
* [Why twelve pentagons need direct contact](#why-twelve-pentagons-need-direct-contact)
  counts the last positions of two-step contacts. A strip of four
  triangles rules out adjacent end marks.
* [Why one pair of links suffices with six large vertices](#why-one-pair-of-links-suffices-with-six-large-vertices)
  follows a hexagon's demand across a shared pentagon.
* [Why all six large vertices cannot tie](#why-all-six-large-vertices-cannot-tie)
  gives two short transfers and covers six arbitrary large vertices
  per maximal piece.
* [How to pay for a bare pentagon](#how-to-pay-for-a-bare-pentagon)
  combines the two balances and reaches seven large vertices per piece.
* [How to move a boundary before repairing it](#how-to-move-a-boundary-before-repairing-it)
  uses a degree test at adjacent sevens and one shared restoration colour.
* [Why one calculation covers both orientations and shorter rims](#why-one-calculation-covers-both-orientations-and-shorter-rims)
  proves a second adjacent-sevens rule with only two specified pentagons.
* [Why eight large vertices suffice](#why-eight-large-vertices-suffice)
  reads a second pentagon across a shared edge when all costs tie.
* [Why a pentagon branch needs a leaf](#why-a-pentagon-branch-needs-a-leaf)
  goes beyond rules that transfer charge across just two triangles.
* [Why tight links cannot touch](#why-tight-links-cannot-touch)
  combines a movable seam with one visible neighbour of arbitrary degree.
* [Four independent large vertices](#four-independent-large-vertices)
  gives a colouring when the large vertices have independence number at most three.
* [Five connected pentagons](#five-connected-pentagons)
  forces a repair by moving two ends of the same chain together,
  unless the cluster touches a vertex of degree at least eight.
* [Eight pentagon clusters](#eight-pentagon-clusters)
  and twenty large faces are necessary if pentagons touch
  only pentagons and heptagons and every repair fails.
* [One centre and three exceptions](#one-centre-and-three-exceptions)
  permits arbitrarily many large vertices and proves how the
  condition passes through cuts and hole fillings.
* [Two centres](#two-centres) cover arbitrarily many large
  vertices. Either centre may instead be four exceptions.
* [Overlapping covers](#overlapping-covers) allow many centres
  and exceptional sets, each contributing a fraction of a unit.
* [Opposite wings](#opposite-wings) move one boundary point to
  limit how many crowded heptagons can use the same neighbour.
* [Directed requests](#directed-requests) use an actual conflict
  and three compatible colours to lower the average capacity.
* [Nine large vertices](#nine-large-vertices) combines ordinary
  erasure, directed requests and a local balance on edges.
* [Ten large vertices and an incidence test](#ten-large-vertices-and-an-incidence-test)
  gives a decreasing allowance for each additional large neighbour.
* [Five disjoint pairs of touching pentagons](#five-disjoint-pairs-of-touching-pentagons)
* [Opening the exterior with nine remote pentagons](#opening-the-exterior-with-nine-remote-pentagons)
* [Bends in a connected group of pentagons](#bends-in-a-connected-group-of-pentagons)
* [One connectivity test or two fixed moves](#one-connectivity-test-or-two-fixed-moves)
* [Branches among the fives](#branches-among-the-fives)
  gives a colouring from the degrees inside one component of fives.
* [Passing charge through a six](#passing-charge-through-a-six)
  bounds the combined cost of adjacent fives and contacts with large vertices.
* [Five independent large vertices](#five-independent-large-vertices)
  gives a hereditary bound by sharing the cost at an overlap.
* [Mixed neighbourhood covers](#mixed-neighbourhood-covers)
  combines overlapping stars, independent sets and isolated exceptions.
* [Disjoint large stars](#disjoint-large-stars)
  permits arbitrarily many large vertices and unrestricted degrees on a reduced sphere.
* [Overlapping rims](#overlapping-rims)
  permits shared neighbours and counts the pentagons each large vertex sees.
* [Sharing a rim](#sharing-a-rim)
  combines distant centres of arbitrary degree with overlapping smaller rims.
* [Paying for shared hexagons](#paying-for-shared-hexagons)
  counts the junctions that can incur extra cost and keeps savings elsewhere.
* [Trimming triples](#trimming-triples)
  uses the same wheel repair on a smaller set of claims and locates four necessary sites.
* [Counting the ends of runs](#counting-the-ends-of-runs)
  handles unbounded runs and identifies the precise branches needing extra credit.
* [Pairing shared pentagons](#pairing-shared-pentagons)
  removes the bound on double middles when large vertices are independent.
* [Thirty units per heptagon](#thirty-units-per-heptagon)
  allows unboundedly many touching heptagons when the pentagon test passes.
* [Six sites around three pentagons](#six-sites-around-three-pentagons)
  forces all 27 normalized words and six actual contacts if repair fails.
* [A fill or a new stripe in three switches](#a-fill-or-a-new-stripe-in-three-switches)
  counts twelve connected subgraphs and exhibits a sharp example.
* [Paths and barriers for shared switches](#paths-and-barriers-for-shared-switches)
  reconstructs one joint choice from binary implications.
* [A distance law for component switches](#a-distance-law-for-component-switches)
  gives an exact binary description of whole Kempe classes and repairs.
* [Reversible diameter switches](#reversible-diameter-switches)
  force two paths through a common interior vertex in a trapped class.
* [One connected cut for two rounds](#one-connected-cut-for-two-rounds)
  characterizes repair from 012012 and explains a sharp three-round example.
* [Independent interfaces](#independent-interfaces) reduce failure
  of simultaneous edge requests to one or two incompatible demands.
* [Shared targets](#shared-targets) test arbitrary overlaps by component parity.
  Three opened spokes suffice to certify a complete repair.
* [When every pair succeeds](#when-every-pair-succeeds) isolates a
  permanent obstruction to combining three repairs.
* [Keeping a spoke](#keeping-a-spoke) lifts exterior rounds from one
  shared colouring with a bound on changes of opening.

**Open step.** Supply a new sign field on this residual geometry that
reduces the number of free vertices or ties that number with fewer
compulsory edges. Either conclusion contradicts optimality. The theorem
`spherical_four_of_residual` proves that this step would suffice.
Conversely a Tait colouring gives zero deficiency, so the exchange
proposition and universal spherical cubic Tait colourability are equivalent.
This converse measures the strength of the open claim. The forward
argument uses no such colouring as input.

## Moving the opening with the colouring

Delete the two ends of a marked cubic edge. Keep its four other
incidences as **separate** dangling edges. Write the two colours on
one side, then the two on the other. The colours are the nonzero
elements of the Klein four-group. At every remaining cubic vertex
they sum to zero. Summing over vertices cancels interior edges in
pairs, so both sides have the same sum. If this sum is nonzero,
it is the unique [colour for the missing edge](../MettapediaFourColor/LocalFourPort.lean).
Otherwise each pair is monochrome. The two sides may disagree.

Exchange two colours on a whole component of those colours, including
any dangling edges it reaches. Recompute the components after each step.
For instance [one actual route](../MettapediaFourColor/LocalPortExamples.lean) is

```text
CC|CC  ->  BB|CC  ->  BB|AA  ->  BB|BB  ->  CB|CB
```

With the third colour fixed, the [reachable fields](../MettapediaFourColor/LocalPortFreedom.lean)
are exactly the proper fields that agree on which edges have that colour.
On each path or cycle the other two colours have only two possible orders.
Thus one can correct every component on which the orders differ.

### Why changing the opening helps

In the dual put a colour on each face of the cubic map. Read the
difference across each edge. At the opening complete the differences
using the common sum. On a sphere this field
[integrates uniquely up to translation](../MettapediaFourColor/LocalPortDual.lean).
Around the hole with corners u,w,v,z the two sides read
`u+w, w+v | u+z, z+v`. The last pair runs against the facial traversal.
The missing edge can be restored exactly when u and v have different
colours. Four equal arms require both u=v and w=z in colour.

The [two notions of reachability](../MettapediaFourColor/LocalPortRoutes.lean)
agree. For a fixed difference a, the links of difference a form two
complementary bichromatic graphs. Moving one such component by a
preserves the set of those links. Conversely the discrepancy between
any two assignments with that same set can be resolved componentwise,
allowing a common translation. One component on one side can require
several on the other. This gives a [single exchange test](../MettapediaFourColor/LocalPortPath.lean)
at a stalled edge. Its ends in the dual must be disconnected along
links of the chosen difference for the exchange to finish.

Now remove the dual vertex u and allow any incident edge to be the
opening. A move of the opening adds one colour difference all the way
around u. The [disk theorem](../MettapediaFourColor/LocalPortEscape.lean)
says that on a face of size at most six these moves and ordinary exchanges
can finish exactly when Kempe swaps on the disk can free a boundary colour.
Here is the key [counting step](../MettapediaFourColor/LocalPortSix.lean).
For a swap of two colours, an untouched colour that occurs at most once
can be used at u with its sole possible conflict opened. Otherwise
both untouched colours occur at least twice. At most two positions
remain. Open one and put the opposite active colour at u from the
other, before and after the swap. This keeps the same fixed-difference
links away from the opening. The component argument now applies.

In particular, two starting pairs with one matching in common at
different marks on this face are [connected](../MettapediaFourColor/LocalPortTransfer.lean).
All links away from u agree on that matching. On a
[52-vertex sphere](../MettapediaFourColor/LocalPortReturnMap.lean),
[no sequence](../MettapediaFourColor/LocalPortReturn.lean) at the original
mark 1–3 finishes from a specified pair. Keeping its first matching
and moving to 0–2 on the same pentagon gives an
[escape from that very start](../MettapediaFourColor/LocalPortRescue.lean).
The obstruction concerns one class. Other pairs work even at 1–3.
This is weaker than a lock for every equal-endpoint colouring in
[Tilley's sense](https://www.mdpi.com/2227-7390/6/12/309).

The [audit](PlanarRepair.lean) checks the obstruction separately from
the escape. The [replay and proof sizes](../../../tools/fourcolor/micromath/embedded/README.md#four-port-repair)
separate finite checks from the general theorems. Existence of a
successful class somewhere on every residual sphere remains open.

## How far can one opening travel?

Delete a dual vertex and read the colours of its neighbours in cyclic
order. A missing colour restores the vertex outright. A colour that
occurs once lets us put the vertex back with exactly one conflict, at
the unique occurrence. This is a new choice of opening on the same
map. All statements below start from one complete four-port field.

| Rim | Guaranteed accessible positions | Allowed operations |
| --- | ---: | --- |
| 5 | 5 | Exchanges at a fixed opening and slides of the opening |
| 6 | At least 5 | The same two operations |
| 7 | At least 4 | Exchanges with the centre temporarily absent |
| 7 | One or at least four | [Exchanges at a fixed opening and slides](#when-an-opening-cannot-move) |

The [interval rule](../MettapediaFourColor/LocalPortInterval.lean)
works at any size. Divide the four colours into two pairs using a
nonzero Klein difference. Put a bit on each face to say which pair
it belongs to. Start where the bit changes on the rim. Edges between
bits lead through the cubic exterior to a second change. Close this
path along the rim. On the sphere the resulting circuit gives a cut
of the dual. No link within one pair crosses the cut in the disk.
Exchange the two colours in each pair on one side, a whole component
at a time. On the rim this changes exactly the interval between the
two ends. The exterior determines the second end.

For example, number positions from zero. On the pentagon with word
`01023`, target the first position. Use pairs 03 and 12 and start
after position zero. The other end is after position 1, 2 or 3.
The three possible words are `02023`, `02323` and `02313`.
The first two free a colour. In the last, zero occurs just once at
the target. Renaming and reversal give every repeated target case.

For a [hexagon](../MettapediaFourColor/LocalPortTravel.lean) name two
targets. If neither works and all four colours occur, the multiplicities
are 3,1,1,1 or 2,2,1,1. A triple occupies alternate sites. For two
doubles count the opposite repeats. The [rank check](../MettapediaFourColor/LocalPortWord.lean)
uses these cases. Put a target at zero. Rank a triple 2, no opposite
repeat 5, and two opposite repeats 4. With one opposite repeat use 3
if both targets carry the non-opposite repeat and 1 otherwise. A free
colour or usable target has rank zero. For each positive rank some
partition has at least three changes and lowers the rank for any
switch confined to part of one pair and constant along each run.
[Alternation](../MettapediaFourColor/LocalPortAlternation.lean) supplies
such a switch on the actual disk.

For a [heptagon](../MettapediaFourColor/LocalPortHeptagon.lean), try
to confine the opening to three named positions. If there is a
conflict, the first colour occurs only at the opening. The next two
colours are distinct and different from the first. Name the first
three colours 0,1,2. Each remaining position has two choices. For
each of these sixteen words the [short check](../MettapediaFourColor/LocalPortSeven.lean)
tries the three partitions and each possible first change, allowing
every possible second change. Within two interval exchanges a colour
is absent or occurs once outside the nominated three, with no other
occurrence. After each individual Kempe step some colour occurs at
most once by counting. This [allows reinsertion](../MettapediaFourColor/LocalPortRelay.lean)
even when the two sides of a step require different openings.
The two finite word checks use Lean kernel computation. Connectivity,
transport and reconstruction are proved for arbitrary exteriors in
the stated spherical setting.

The [global consequence](../MettapediaFourColor/LocalPortSurround.lean)
uses only the first two rows. Follow all possible finite trajectories
from the chosen field. Either one reaches a face of another size or
every missed face is surrounded by reachable hexagons. Indeed, a
reached neighbour of a missed face has used up its one exception.
It can send the opening across the third edge at the corner to the
next neighbour. Continue around the missed face, then use dual
connectivity. In particular every edge of a pentagon touching another
pentagon can be reached on a five/six sphere. If no trajectory finishes,
[the same trajectory can be continued](../MettapediaFourColor/LocalPortMatching.lean)
to a locked pair of perfect matchings at any reached opening.
The remaining selection problem is to force an actual finish.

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

## A pentagon can protect a long return

Suppose perfect matchings F and H share just xy. Around a pentagon
write the vertices in order x, r, s, a, y. When both matchings are
unfinished, interchange the direction if necessary so that rs is in F
and sa is in H. Write C for the cycle of x in G − F and Z for the cycle
of y in G − H.

If C and Z miss each other we can move the mark from xy to rs.
[Paste the new matching](../MettapediaFourColor/LocalCapExchange.lean)
only on C and the three vertices y, a, s. The new partner takes ya and
rs. The **long** path in Z from y back to a stays intact. The complement
now joins r to s through x, y, that path and a. This supplies a colouring
even when the path is arbitrarily long.

[All spokes](../MettapediaFourColor/LocalCapShore.lean) gives one way
geometry ensures this works. If every F edge from C goes to the other
marked cycle of G − F, the sector facing away from that cycle follows C
all the way around. The sphere then keeps Z off C. The formal theorem
[AllSpokes.exchange](../MettapediaFourColor/LocalCapPentagon.lean)
allows any other face sizes. An independent [cap argument](../MettapediaFourColor/LocalCapDisk.lean)
uses the order of the exterior ports and the noncrossing of actual paths.
One return can enclose arbitrarily many consecutive hexagonal gaps.

At a five-edge cut with a five-vertex shore every matching edge from
that shore is a spoke. This rules out that case at a pentagon of a
least obstruction. When both sets of marks are cuts, each must have at
least seven edges. Together they supply **at least thirteen** choices.

There is a further constraint on the cuts. Give a vertex two bits
according to which side of each cut contains it. Put x at 11 and y at
00. Failure of the protected return in both directions forces vertices
at 10 and 01. The [boundary of region 10](../MettapediaFourColor/LocalCapMeeting.lean)
has some edges from each cut. The part from the first cut is nonempty
and omits xy, so cannot itself disconnect the graph. Some face therefore
sees an odd number of those edges. On that same face it sees an odd
number from the second part as well. Repeat for 01.

We can choose the odd-incidence face for each region while omitting
one prescribed face. Omit the face across xy from the pentagon. On
the pentagon the neighbours of x and y have labels 11 and 00, leaving
only one vertex for the two off-diagonal regions. One witness must
therefore lie on a **third face**. On this face each cut has an edge
on each side of the other cut. These four marked edges are distinct.

[The supply theorem](../MettapediaFourColor/LocalCapTurn.lean) applies
at twelve or more distinct pentagons of a hypothetical least obstruction,
to every pair at the chosen contact of each. If a set of marks fails
to separate, the alternative involving two distinct large faces still
applies. With at most one large face, [absence of the third face
forces improvement](../MettapediaFourColor/LocalCapRemote.lean) in the
specified deficient state. When the third face exists, finding a
successful exchange remains open.

### A third face even when deleting the marks leaves a path

Label every vertex by two bits. The first is constant on each cycle
outside F and the second on each cycle outside H. Put 11 at x and 00
at y. For each bit require the vertices carrying one to be connected
in the original graph. Taking just the two cycles at x always works
when neither complementary graph connects x to y.

If neither exchange succeeds, **every** such labelling must have a face
away from the two faces at xy with all four transitions in the square

```text
01 ----- 11
 |        |
00 ----- 10
```

[Follow the second cycle](../MettapediaFourColor/LocalCapWindow.lean)
from y to its first entry into the first bit's selected side. Close
the walk within that side and across xy. The bottom transition occurs
just once. As in the cut proof, a face detects it, and reversing the
roles of the bits ensures that at least one witness misses both faces
at xy. On that face the diagonal is impossible. If another side were
missing, a single bit or a corner indicator would detect the bottom
transition, contradicting [the face test](../MettapediaFourColor/LocalCapWindowFace.lean).

The [selection theorem](../MettapediaFourColor/LocalCapWindowSupply.lean)
allows either end as x, regardless of the other face lengths. A single
allowed labelling without such a face forces a finish. The test gives a
sufficient condition. These four edges need not be available marks.
The [control](../../../tools/fourcolor/micromath/embedded/cycle_window.py)
independently checks the predicted finishes. The two-change example
below has the required face even though the first exchange fails.

### Two intersections and one partner

The [exact test](../MettapediaFourColor/LocalCapIntersection.lean)
eliminates the search over connected sides. Let X and Y denote the
components at x and y, with a subscript for the matching removed.
All allowed labellings show the four transitions on some remote face
if and only if X_F meets Y_H and X_H meets Y_F.

The two contacts supply the first-entry walks above. If X_F misses
Y_H, keep X_F as the first side. Delete Y_H and take everything still
connected to x as the second side. It contains the first side, so
label 10 disappears. The other failure is symmetric. A missed contact
allows a finish retaining **either** matching, possibly at different
marks. If F has no one-exchange finish, varying H while retaining F
cannot make the test succeed at any pentagonal mark.

A [joint choice law](../MettapediaFourColor/LocalCapJoint.lean)
applies once F and xy are fixed and a partner exists. Each piece
names edges the partner must spare. For an arbitrary family of
overlapping pieces a single partner exists exactly when every pair of
pieces can be served together, including each piece with itself.
A forbidden request on a marked cycle fails alone. Opposite choices
on one free cycle fail in a pair. With no conflict, use the requested
choice on each cycle, retaining the old choice elsewhere. The first
and fourth edges along a free cycle show why checking single requests
alone can fail even for vertex-disjoint edges.

Apply this to a [circuit](../MettapediaFourColor/LocalCapCircuit.lean)
through y avoiding X_F. If one partner spares the circuit, its two
edges at each vertex exhaust the complement there. Hence the new
Y-component misses X_F. Conversely every missing contact supplies
such a circuit. For a pentagon y-a-b-c-d-y avoiding xy, it is enough
that b lies outside both marked cycles. Edges ab and cd are forced
into F, and sparing bc takes just one choice on its free cycle.

The [two starts](../MettapediaFourColor/LocalTwinOpening.lean) on
the 52-vertex sphere use this last rule after changing the retained
matching. Lean checks the walks and components. The audit excludes
the previous table of finishing partners and their detours. The
[program checks](../../../tools/fourcolor/micromath/embedded/circuit_selection.py)
compare the tests with actual partners. Universal supply of a
successful change remains open.

### What a successful switch must remember

At a mark xy, F and H are perfect matchings sharing exactly xy.
Suppose replacing F by J alone works, and replacing H by K alone
works. The [square rule](../MettapediaFourColor/LocalPhaseTransfer.lean)
says both replacements work together exactly when they change
disjoint sets of vertices. At an unmarked vertex the two old mates
occupy two edges. Each change would require the one remaining edge.
This short argument is independent of the number and length of the
cycles changed.

A [new mark](../MettapediaFourColor/LocalConflictSwitch.lean) is
available on the old x-cycle when that cycle crosses between the
two new cycles, assuming there are just two. To test a mark,
[trace the forced decisions](../MettapediaFourColor/LocalReturnTrace.lean)
out from both ends, alternating spare and take. This gives exactly
the edges spared by every partner. With additional cycles, copy the
decisions there from one old partner. Every old choice gives exactly
one new partner, and this accounts for all new partners. A path
joining the new ends in that complement finishes the exchange.

Two examples separate the questions of moving and finishing.

* At 25–27 on the [first sphere](../MettapediaFourColor/LocalTwinConflict.lean)
  a circuit of length 17 asks for opposite choices on an eight-cycle.
  Even unlimited exchanges using the old mark, any mark within the
  union of the two loops or any edge touching the eight-cycle stay
  in three states. No such move finishes. The two branches have
  identical partitions, yet 36–37 works only on one branch and
  28–29 only on the other. The [common exit](../MettapediaFourColor/LocalTwinTrace.lean)
  12–16 works on both. The initial matching itself has other exits.
* At 9–21 on the [second sphere](../MettapediaFourColor/LocalPhaseSquare.lean)
  the initial matching has no direct finish, even if the mark can
  be chosen freely. The four states at the fixed mark form a square.
  Replacing the retained matching twice can reach its opposite corner.
  There the original conflict on the thirteen-edge loop persists,
  together with the entire component partition, every legal mark,
  every partner at 9–21 and the actual mates on both loops.
  Nevertheless, 1–6 now works. [The lower bound](../MettapediaFourColor/LocalPhaseSquareDecision.lean)
  rules out guaranteed strict descent at 9–21 by any well-founded
  rank reading only those observations until a direct finish appears.
  A different first mark or additional information can change the answer.

The [replay](../../../tools/fourcolor/micromath/embedded/conflict_switch.py)
checks the finite inputs and includes a third sphere where the successful
marks have to lie on the spare cycle. The local composition rule is also
checked in [Micromath](../../../tools/fourcolor/micromath/embedded/switch_laws.py).
Universal supply of a successful sequence is open.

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

## A second change of partner can be necessary

On [another 52-vertex sphere](../MettapediaFourColor/LocalTwinMap.lean)
the common edge 6–17 lies between two pentagons. Removing the first
matching leaves cycles of lengths 17 and 35. Removing the second leaves
cycles of lengths 21 and 31. Each has nine possible marks.

[One mark fixes the entire partner](../MettapediaFourColor/LocalPairRigidity.lean).
Take one endpoint out of each odd cycle. On the two even paths left over,
each endpoint forces its next edge. Repeat until both paths are empty.
This exhausts the choices, even if a partner may change anywhere.

* Keeping 6–17 forever alternates between the same two matchings.
* Starting on either side, all nine choices fail to finish in one change.
* Moving the mark in any of the sixteen other ways permits a finish on
  the very next change.

[The proof](../MettapediaFourColor/LocalTwinCut.lean) checks separation
of the ends after every first choice and a path outside the final matching
after each second choice. [The third face](../MettapediaFourColor/LocalTwinReturn.lean)
is present. Its existence alone cannot guarantee an immediate finish.
The finite data are [reproducible](../../../tools/fourcolor/micromath/embedded/twin_cut.py).
The lower bound concerns this starting pair and the partner operation.
A legal signed state has a bipartite complement. The two starting
matchings here have odd cycles in their complements.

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

## Choosing once for a whole network

Suppose each node of a diagram carries signs on the **same** graph.
Each link specifies which matching edges may change. The diagram can
branch and rejoin, and returning to a node requires returning to its
actual matching. Different visits may have different matchings if they
are represented by distinct nodes.

1. For each graph edge, keep the links that forbid changing it. Copy a
   demand for this edge to its whole connected component of those links.
   Include any prescribed matching edges, for instance at the start.
2. Reject a prescribed absence that now has a demand, or two demands
   giving one vertex different partners. Otherwise the propagated edges
   already give a legal matching at every node.
3. Choose a destination. An extra edge is available there if both ends
   are free and the edge is allowed at **every** node to which it must
   be copied. Take one maximum matching of these available edges.
   Copy each selected edge to its own component.

The last step is exact. Every extra edge in any solution passes this
test. Conversely the copies can never collide because they all come
from one matching. Thus the best final rank is the number of free
vertices after propagation minus twice this maximum size. There is
no intermediate rank bound. [Propagation](../MettapediaFourColor/LocalLockedNetwork.lean)
and [reconstruction](../MettapediaFourColor/LocalLockedFinish.lean)
prove the test and return an actual walk from the specified start.
Finding the signs and permitted regions from the geometry is still open.

For **exact minimum edits on each link**, lock every edge except the
compulsory conflicts. The [demand theorem](../MettapediaFourColor/LocalDemandNetwork.lean)
then characterizes realizability. On a connected diagram all extra
edges are common to every node and touch no compulsory edge anywhere.
[One matching](../MettapediaFourColor/LocalNetworkRank.lean) optimizes
every rank together. This stronger simultaneous conclusion uses the
exact conflict sets.

### A difference between existence and rank

For a single branching point, [pairwise compatibility](../MettapediaFourColor/LocalSharedDeparture.lean)
of exact departures suffices for one shared start when rank is free.
Each conflicting demand involves at most two branches.
[Capacity](../MettapediaFourColor/LocalDepartureCapacity.lean) can still
depend on every branch.

Take two paths, each alternating between n + 1 ports and n intervening
vertices. Join corresponding ports by paths of five edges. Start with
opposite signs across each edge. Request i reverses the two middle
vertices of rung i, forcing its second and fourth edges. Zero edits
then require these edges in the starting matching. If any request j
is missing, match rung j on edges one, three and five. Each rail can
now cover its remaining ports. With all requests present no port can
use a rung. Each rail must miss at least one port, and missing one on
each suffices. The [construction](../MettapediaFourColor/LocalDepartureRail.lean)
and [sharp bound](../MettapediaFourColor/LocalDepartureRank.lean) work
for every n. These graphs test the matching abstraction. They are
subcubic and do not supply a lower bound for normalized cubic maps.

### Paying for a closed schedule

For a prescribed cyclic list of admissible sign fields, keep each old
edge compatible with the new compulsory edges and insert all compulsory
edges. Start empty and run the list once. The result is a fixed starting
matching for the next lap. Each edge bit has either kept its value or
been set to a constant during the first lap.

[The second lap](../MettapediaFourColor/LocalGreedyLoop.lean) minimizes
the number of changes on **each edge simultaneously** over all closed
histories with these signs. To see why, track one edge. Whenever the
greedy bit changes, every legal new matching agrees with the new bit.
So the change can be charged either to a change in a competing history
or to the disappearance of a disagreement with that history. Summing
around a loop cancels the initial and final disagreements. This minimizes
total edits at any nonnegative edge prices. It gives no bound on the
largest single move, its radius or the intermediate ranks.

[Finite tests](../../../tools/fourcolor/micromath/embedded/departure_network.py)
include a dodecahedral loop costing 38 changes even though its separate
links suggest 36. They also exhibit a two-ball plan that reaches rank
zero and another whose best possible rank is two.

### Which edges ever have to change?

For prescribed visits an edge must take both values exactly when some
visit requires it and another disallows it, possibly by requiring a
different partner. To attain this bound on all edges at once, keep
everywhere all edges required somewhere and allowed everywhere, then
add the requirements of each visit. The [proof](../MettapediaFourColor/LocalDiagramFootprint.lean)
also shows why inserting arbitrarily many intermediate steps cannot
remove an unavoidable change. This counts distinct edges across a tour.
A bound on simultaneous edits needs a separate argument.

### How to minimize the total cost on a branching diagram

Fix the signs at each node. A node may also prescribe a legal starting
matching or forbid individual edges. Give each link a nonnegative
integer price per change, the same for all graph edges. In this problem
changes are allowed on every link.

Solve one binary cut problem per graph edge. Put a node on the selected
side when its matching uses that edge. Include every node where the edge
is required and exclude every node where it is forbidden or a different
partner is forced. Minimize the price of the links crossing the cut.
**Break ties by taking the fewest nodes.**

Why can the answers be used together? If two edges meet at a vertex,
call their selected sets A and B. Neither requires any node in the
overlap. Delete the overlap from both sets. On each link the total
number of cut crossings can only stay the same or fall. The original
sets were each optimal. Both smaller sets would therefore be optimal
too, contrary to the tie rule. Thus the original sets are disjoint.
At every node they describe one legal matching.

The [cut proof](../MettapediaFourColor/LocalDiagramCut.lean) works for
any common cost satisfying this inequality. In particular one may
[charge only once](../MettapediaFourColor/LocalDiagramBlocks.lean) for
an edge that changes within a block of nodes. Blocks may overlap.
For ordinary link prices the [sum of the minima](../MettapediaFourColor/LocalDiagramPrice.lean)
also certifies a forced wide move whenever it exceeds the proposed
width times the sum of link prices.

If the final matching is unknown, price both values of each edge at
the destination. Keep the two prices separately. A candidate matching
pays the selected price for every edge in it and the unselected price
for each remaining edge. [The terminal theorem](../MettapediaFourColor/LocalDiagramTerminal.lean)
proves that this sum is attainable for every legal destination matching.
Thus optimizing the final rank subject to a budget leaves a single
weighted matching problem, with all earlier choices reconstructed.

The common price assumption matters. Suppose two incident edges must
exchange places in two steps, with either edge allowed at the middle
node. Charge the first edge 3 then 1 for changes and the second 1 then 3.
Each separately prefers to be present in the middle, costing one each.
Together the minimum is four. The finite controls check this failure
and compare the price formula against every destination matching on a
cube and a dodecahedron.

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

## A pentagon with five hexagonal neighbours

In a **reference least counterexample**, every pentagon touches another
pentagon or a face of size at least seven. This statement uses induction
over smaller planar maps. It places no new hypothesis on OnePair.

Read the picture in the dual triangulation. A vertex of degree five has
five neighbours of degree six. Between consecutive neighbours sits an
exterior vertex called a hat. Each neighbour has one more exterior
vertex, its free position. The
[ordered star calculation](../MettapediaFourColor/LocalPortOccurrence.lean)
gives the ten distinct exterior positions in alternating order. Contract
the centre, its five neighbours and the five hats. The
[existing wheel geometry](../MettapediaFourColor/EvenWheelCarrierRepair.lean)
proves planarity and strict dart descent for this quotient regardless of
the parity of the rim. Minimality supplies **one** quotient colouring.

Give the centre its quotient colour. Every hat has this colour and each
free position has a different colour from it. Each rim vertex has two
available colours. If the free colours vary, start immediately after a
change, using the previous free colour, and continue greedily. The last
list already excludes the first choice. This is the nonconstant part of
Philip Franklin's wheel argument (*The Four Color Problem*, 1922,
pp. 231–232).

If the free colours coincide, the ten positions alternate 0 and 1 after
renaming. Direct filling is impossible. The five rim vertices would have
to alternate 2 and 3. Here is how exterior exchanges break the tie.

1. Choose a nonzero two-bit difference. Pair each colour with its XOR by
   this difference. Mark each place on the ten-cycle where the pair
   changes.
2. Follow the separating edges from a chosen mark. There is a second
   mark in the same component by parity. Close the path through the
   removed patch. On the sphere the resulting closed field gives a
   binary side labelling. On the ring its value changes only at these
   two marks. Every exterior Kempe component stays on one side.
   The [cut proof](../MettapediaFourColor/LocalPortDivide.lean)
   works for a connected patch with any number of ports under the
   [stated incidence and order conditions](../MettapediaFourColor/LocalPortWindow.lean).
3. Make one or two such cuts for the **same** exterior colouring.
   The colour pair and the two side labels give three bits per position.
   Flip whole components meeting selected triples. The
   [realization proof](../MettapediaFourColor/LocalPortJoint.lean)
   shows why these changes can be made together.
4. The [eleven boundary rules](../MettapediaFourColor/LocalPortCrown.lean)
   start at 0101010101. Each names the difference, the starting marks,
   and possible new words. For every choice of return marks at least
   one new word respects the three bits. Each word has an explicit
   filling or leads to an earlier rule. The finite checks of return
   marks, bit comparisons and final colours use Lean kernel computation.
   They put no bound on the number of vertices in a switched component.

The [installation](../MettapediaFourColor/LocalPortInstall.lean) keeps
the entire recoloured exterior and fills the six inner vertices. There
are two ways to enter this argument. A
[matching pair](../MettapediaFourColor/LocalPortCrownGain.lean) with
one matching covering all ten ports gives improvement directly. The
[smaller-map proof](../MettapediaFourColor/LocalPortCrownExclusion.lean)
works without that matching condition. It uses the reference minimality
argument from Chris Emery's Lean port of the Gonthier–Werner proof.

### When the neighbours can have degree five too

The stronger conclusion is that **every five touches a vertex of
degree at least seven**. It follows by combining three repairs, all
using full planar minimality. Here is how to choose between them.

Read the five neighbours in cyclic order. Call them petals. The
outside positions seen by one petal run from its starting seam to the
next seam. A five sees just the two seams. A six sees one extra
position between them. The [rotation proof](../MettapediaFourColor/LocalPortLayout.lean)
constructs those positions in order. A seam belongs to both adjacent
petals. The five-cycle condition on the native map ensures that two
seams joined by an edge flank a petal of degree five.

* With five sixes, use the ten-position argument above.
* With five fives, use the alternating path construction below.
* Otherwise start at a five immediately following a six. Number the
  petals from zero. If positions 2 and 3 read 6, 5, start again at
  position 3. Its predecessor is a six, and its new position 2 is
  the original five. Thus positions 2 and 3 read 66, 56 or 55.
  [This choice](../MettapediaFourColor/LocalPortNecklace.lean)
  works without inspecting position 1.

### Why a longer boundary can solve a shorter one

Keep each seam and allow a petal to see more positions between its
two seams. The exterior graph keeps all its edges. Add temporary
vertices for the new positions and join consecutive positions in the
longer boundary. A triangle on an old boundary edge is the simplest
example. The old exterior has the following useful property for each
division of the palette into two pairs. Each change of pair around
the boundary can be matched to another change by a cut which
separates no two adjacent vertices of the same pair.

[The property survives insertion](../MettapediaFourColor/LocalPortStretch.lean).
If a stretch between old positions changes pair twice or more, match
a change to another within that stretch. Cut off the intervening new
vertices. If there is a single change, the old ends belong to
different pairs. Use the old cut and place its other crossing at
any change along the second stretch it supplies. Each extra edge
crossed at a change joins different pairs.

[Prolong the starting colours](../MettapediaFourColor/LocalPortProlong.lean)
without repeating the contracted colour on any new position. Avoid
both old ends at the first new vertex, then alternate two colours
avoiding the reserved colour and the far end. Execute the longer
repair. On restriction, a switched component can split into several
smaller ones. [Switch all of them](../MettapediaFourColor/LocalPortRestrict.lean).
Every old edge is still present in the larger graph. No switch cuts
through a component of the old graph. At the end, each petal sees
a subset of its longer list of neighbours, so the very same filling
works. The [comparison theorem](../MettapediaFourColor/LocalPortProfile.lean)
allows any number of petals to shorten by any amount down to degree
five. For a prescribed contraction its seams must remain independent
on the shorter wheel.

Apply this to position 1. Treat it as a six even if it is a five.
The upper rows below all contract the seam before petal 0 and leave
the seam before petal 1 uncontracted. Thus shortening petal 1 never
puts two contracted seams next to each other. In each row number
outside positions from zero, starting at the first petal's initial
seam. The [seam lemma](../MettapediaFourColor/LocalPortLayers.lean)
proves independence. The [quotient proof](../MettapediaFourColor/LocalPortCluster.lean)
keeps the exterior connected, supplies a planar map with fewer darts
and reads a single boundary colouring from it. Its contracted colour
occurs exactly in those positions. After prolongation name that
colour 0 and the next two colours 1 and 2. They are distinct since
the next two positions are adjacent and neither was contracted.

| Upper degrees | Contracted positions | Normalized words | Words needing exchanges |
| --- | --- | ---: | --- |
| 56666 | 0, 3, 5, 7 | 27 | 012010101, 012010303, 012020201 |
| 56566 | 0, 4, 6 | 18 | 01210303, 01230301 |
| 56556 | 0, 3, 5 | 9 | 0120101, 0120201 |

For example, the first row is 0120x0y0z with x, y, z independently
in {1,2,3}. The [finite checks](../MettapediaFourColor/LocalPortShort.lean)
give direct fillings for 47 of the 54 entries. For the other seven
they use 12 single-cut rules including intermediate words. Each rule
lists a colour difference, one turn and the permitted outcomes. The
kernel checks every possible return, each filling and the finite
classification. [Reconstruction](../MettapediaFourColor/LocalPortDeploy.lean)
retains one complete colouring throughout. The dependency audit
requires the restriction theorem in this proof and excludes the
separate 55566 and 55555 checks. The former follows from 56566 and
the latter is covered by the general path argument.

### An alternative for paired petals at any hub degree

If the fives form disjoint adjacent pairs, omit the seam inside
each pair and contract the other seams with the wheel. The omitted
seam plays the role of one free position shared by both fives.
This works for **any hub degree at least five** when the other
petals have degree six.

For a nonempty collection of pairs, give the retained seams their
common quotient colour b. If the free colours vary, Franklin's
argument applies. Otherwise they all have colour a. Partition the
palette into two pairs with a and b on opposite sides. Take the
retained seam just before one paired petal. If the free positions
flanking this seam are disconnected in their two colours, switch the
component of one. The free colours now vary. If connected, the
[separation argument](../MettapediaFourColor/LocalPortBypass.lean)
keeps the complementary two-colour component of the seam away from
every other retained seam. Switch that component, give the hub
colour a and the chosen petal colour b. The remaining petals can
alternate the other two colours, starting next to the changed seam.
This [one-exchange law](../MettapediaFourColor/LocalPortPaired.lean)
works with an arbitrary exterior, including components that meet
many positions.

### What the high vertices must supply

An independent [path argument](../MettapediaFourColor/LocalPortThread.lean)
works for **arbitrarily many pentagonal petals**. Select alternate
seams, yielding one consecutive pair of unselected seams when the
length is odd. Reserve the first and last petals at the wrap. Between
selected seams each intervening pair of petals has the same list of
at least two colours. Enter with a colour different from the one
reserved for the exit. If the incoming colour belongs to the list,
put it second. Otherwise choose the second colour to avoid the
reservation and use a different list colour first. This keeps the
reservation through the whole chain. For odd length reserve the
colour needed on the last unpaired petal. The [ring proof](../MettapediaFourColor/LocalPortAllFive.lean)
handles both parities without a single exterior switch.

Consequently every high vertex spends at least one place on a
neighbour other than a five. Let Q be the sum of degree minus six
over the h vertices of degree at least seven. Euler gives 12 + Q
fives. Each needs a high neighbour. Counting available places gives

```
12 + Q <= sum over high vertices of (degree - 1) = Q + 5h
h >= 3,    Q >= 3.
```

All sixes touch a five or a high vertex by the all-six wheel law.
The closed stars of the high vertices contain at most Q + 7h vertices.
Adding each five's star costs at most two more vertices, since it
already shares the two ends of an edge and the two vertices opposite
that edge. The resulting [bound](../MettapediaFourColor/LocalPortCharge.lean)
on the dual vertex count is N <= 24 + 3Q + 7h.

This rules out a reference least counterexample with only fives and
sixes, or even with at most two high vertices. The induction ranges
over all smaller planar maps. A quotient can leave the five/six
class, so the separate induction confined to that class keeps its
own residual. The general selection problem is open when the high
vertices can meet all these requirements. No classical configuration
or discharging rule is removed by these results.

### Two adjacent regions can shrink together

A [joint contraction](../MettapediaFourColor/LocalPortRegionContract.lean)
partitions the triangulation into any number of nonempty connected
pieces with connected complements. Two pieces may touch along several
edges. In the rotation at each contracted piece the surviving darts
follow the [same order](../MettapediaFourColor/LocalPortRegionStep.lean)
as when that piece alone is shrunk. To check Euler's inequality, sum
the single-piece counts. Each deleted edge has one owner. A lost
triangle contains a deleted edge and can be
[assigned to one piece](../MettapediaFourColor/LocalPortRegionCounts.lean).
The quotient is planar, and losing even one edge strictly decreases
the dart count. A single colouring of that smaller map gives one
colour per piece and distinct colours across every surviving edge.

For a concrete use, take a hub of degree d at least five. In rim
order suppose its first m = d − 2 neighbours have degree five.
Call the last two the tip and the root. When m is odd require the
tip also to have degree five. There is no upper bound on the root
degree, or on the tip degree when m is even.

```
root     P0     P1     ...     P(m−1)     tip
     Y0     Y1     Y2      ...         Ym
```

Here Yi is the outside vertex shared across the corresponding rim
edge. Shrink the hub, the m petals and the even-indexed Yi together.
The selected Yi are independent. The [patch proof](../MettapediaFourColor/LocalPortRegionPatch.lean)
shows both shores are connected even for this partial star. For odd
m also shrink the tip, root and Ym together. All other pieces are
singletons. The surviving hub–root edge
forces different colours.

Keep the root colour. Keep the tip colour for even m. For odd m the
tip sees the root colour twice, at the root and at Ym. Avoid that
colour, the hub colour and the colour on its one further outside
contact. This gives a [choice for the tip](../MettapediaFourColor/LocalPortFanEnds.lean).
Thread pairs as above, reserving the tip colour in the even case.
In the odd case reserve the colour different from the hub, root
and new tip for the last unpaired petal. The [extension](../MettapediaFourColor/LocalPortFanRestore.lean)
keeps the complete exterior colouring.

As a result, [every vertex](../MettapediaFourColor/LocalPortFanRule.lean)
of a reference least counterexample needs at least two neighbours
of degree different from five. In even degree two such neighbours
cannot be the endpoints of just one rim edge if all others are fives.
Write o(y) for the number of neighbours of high vertex y which are
not fives and k(x) for the number of high neighbours of a five x.
Counting incidences between fives and high vertices gives the
[exact balance](../MettapediaFourColor/LocalPortFanBudget.lean)

```
12 + sum over fives of (k(x) − 1) + sum over high vertices of (o(y) − 2) = 4h.
```

Both sums are nonnegative. Let s(y) count neighbouring fives that
also touch a different high vertex. A five counted k times with
k ≥ 2 contributes at most 2(k − 1). Thus
[at some high vertex](../MettapediaFourColor/LocalPortFanSelect.lean)
**2o(y) + s(y) ≤ 11**, since the sum of those scores is at most
12h − 24. This selects a place to try a repair. It leaves open
whether every selected neighbourhood can be repaired.

### Two nonadjacent neighbours of degree at least six

The [tied row argument](../MettapediaFourColor/LocalPortTieRule.lean)
removes the extra tip condition above. At **any** degree d at least
five, a run of d − 2 consecutive neighbours of degree five suffices.
Here is the odd case, written with d = n + 5 and n even.

Keep the final five R of the run and its two successors M and L.
Remove the hub and the first n + 2 petals. The exposed edge sequence
runs along the seams and returns through R, M and L.

```
external cycle     Y0 Y1 ... Yn  T  X  R  M  L  (Y0)
petals removed         one on each step from Y0 to X
```

[Contract two regions together](../MettapediaFourColor/LocalPortTiePatch.lean).
The hub region includes the removed petals and the even seams through
Yn. The other region is the path X–R–M. Each has connected complement
and the quotient has strictly fewer darts. Use the complete colouring
of this smaller planar map. Name the hub colour 0, the colour of L
A and the colour of M B. These are distinct. Call the fourth colour C.
Reopen R, avoiding 0, B and the colour of its one remaining exterior
neighbour. This works because X and M both have colour B. Now the
[exposed cycle](../MettapediaFourColor/LocalPortTieAccount.lean) reads

```
0  *  0  *  ...  0  T  B  R  B  A        T and R each A or C.
```

Try 0 at the hub. Between two zero seams the pair of petals has
the same two choices. If the preceding colour differs from a
reserved colour, order the pair to leave its last colour different
from the reserve too. This [threads](../MettapediaFourColor/LocalPortTieSpan.lean)
any number of pairs. If a middle seam is A, the pair can be B,C
after reserving B on the prefix, so one can restart reserving A.

1. **Look at T and R.** If equal, reserve B on the prefix, then use
   B and the other side colour on the last two petals. Otherwise
   [start a cut](../MettapediaFourColor/LocalPortTieTurn.lean) at T–X
   for the split AC versus 0B. If it separates T and R, exchange
   A,C on one shore to make them agree. The left end is still A or C.
   The only other return isolates X. Switching B to 0 there extends
   the stripe to the end. Failure now requires R = A and no earlier
   occurrence of A. In particular T = C.
2. **Use the original tied colouring.** If no earlier seam has
   colour B, use C at the hub, alternate B,A through the first n
   petals and finish with B,0. Otherwise [start a cut](../MettapediaFourColor/LocalPortTieSolve.lean)
   just after the last earlier B, for the split AB versus 0C.
   A return just before X lets us exchange 0,C on the whole tail.
   Reserve C up to that B seam, cross it with C,A, alternate B,A
   and finish with B,C. Every other return separates that earlier
   B from the terminal block X,R,M,L. Exchange A,B on its shore.
   This creates the earlier A which guarantees success in step 1.

Each cut lifts to whole components of the current exterior. The
[reconstruction](../MettapediaFourColor/LocalPortTieRestore.lean)
keeps the entire final exterior colouring. The bound of two cuts
allows many component switches. This is a uniform family argument
with no search over rows. The induction uses full planar minimality.

Consequently, no single rim edge contains all the neighbours of
degree above five. Three mutually adjacent rim vertices are
impossible on an induced cycle of length at least five. Thus there
are two nonadjacent neighbours of degree at least six at every
vertex. This still allows separated runs and high neighbours.

### A seven with four consecutive fives

One fewer five suffices at degree seven. Label the neighbours in
order P₀,P₁,P₂,P₃,R,M,L. Only the four P's must have degree five.
Let Yᵢ be the seam just before Pᵢ and Y₄ the seam just before R.
The [three regions](../MettapediaFourColor/LocalPortDoublePatch.lean)
contracted at once are

    L P₀ Y₁         P₁ hub P₂ Y₂         R P₃ Y₃

Each fits inside a star. The common quotient is planar, has fewer
darts and receives one colouring by minimality. Retain everything
except the hub and the P's. In each end region the two surviving
vertices are nonadjacent. The central region retains only Y₂.
Name the central colour 0, the colour of L 1 and that of M 2.
All three differ by the edges of the original triangle hub–L–M.
The [exterior](../MettapediaFourColor/LocalPortDoubleRead.lean)
reads as follows.

    Y₀ Y₁ Y₂ Y₃ Y₄ R M L
     x  1  0  r  y r 2 1     r = 1 or 3,  x ≠ 1,  y ≠ r

To fill a word, choose a hub colour absent from R,M,L. Colour
the four petals in order from L to R. Each must avoid the hub,
its two seams and both its neighbours on this path. Write the hub
and petals as a five-digit string. Of the 18 inputs, 15 take one of
02312, 02321, 02323, 03212 or 03232. Here are all remaining moves.

    word      XOR   gap     return → new word / filling
    21012121   2     0      1 → 01230303 / 12302    3 → 01210303 / 12302
                            5 → 01012101 / below    7 → 01012121 / 02323
    01012101   3     1      0 → 01021202 / 13230    2 → 01312101 / 32020
                            6 → 01321231 / 03213
    31013121   3     0      1 → 01320212 / 03213    3 → 01010121 / 02323
                            7 → 01013121 / 03232
    21032321   2     5      0 → 01032303 / 12320    2 → 01212101 / 23030
                            4 → 01230101 / 32012    6 → 01230321 / 02312

Number gaps from zero, just after the corresponding position. Group
colours into the two pairs exchanged by the XOR. A turn changes
pairs. The [directed return](../MettapediaFourColor/LocalPortDirected.lean)
at a turn goes the other way across the pairs. For each reply,
the XOR is applied uniformly on each colour pair on each shore.
The shores are the arc between the gaps and its complement. Thus
each reply lifts to whole exterior components. At most two cuts
are needed, with no bound here on the number of components.

The small [input check](../MettapediaFourColor/LocalPortDoubleSeed.lean)
and [reply checks](../MettapediaFourColor/LocalPortDoubleAnswers.lean)
use kernel computation and can also be done by hand. The
[native theorem](../MettapediaFourColor/LocalPortDoubleRule.lean)
reuses the row's rotation and reconstruction proofs. The shape
is R024 in the Robertson–Sanders–Seymour–Thomas catalogue. An
[earlier native proof](../../../tools/fourcolor/classical/README.md)
already removed its separate certificate. This derivation gives
a short alternative and earns no further removal.

### How three consecutive fives constrain the whole map

Take three consecutive fives on the rim of a high vertex H. The
middle five x must have a second high neighbour. Otherwise its
neighbours in order would be

```
H    5    a    b    5       a,b in {5,6}.
```

[Keep H in the exterior](../MettapediaFourColor/LocalPortArcRead.lean)
and expose the other four petals around x. The boundary starts at H
and follows the path across the exposed petals. Each five contributes
one edge to the path, each six contributes two. Keep all the exterior
edges at H, regardless of its degree. A smaller spherical quotient
gives the [initial colouring](../MettapediaFourColor/LocalPortArcSupply.lean).
The [reconstruction](../MettapediaFourColor/LocalPortArcRestore.lean)
respects the final colour of H even if an exchange changed it.

For a = b = 5 the preceding fan argument already suffices. Here are
the other three cases after fixing the first two colours to 0 and 1.
Positions start at 0. Listed zeroes are *all* the initial zeroes.

| Petals | Zeroes | Starts | Fill directly | Exceptions up to swapping 2 and 3 |
|---|---|---:|---:|---|
| 5565 | 0,2 | 24 | 22 | 0101232 |
| 5655 | 0,5 | 24 | 22 | 0121303 |
| 5665 | 0,2,4,6 | 27 | 23 | 01010202, 01020201 |

The [finite checks](../MettapediaFourColor/LocalPortArcShort.lean)
give an explicit filling or pick a turn for a separating path.
For each possible return they give a filling or an earlier step.
The longest branch uses four such choices. One choice can move several
whole Kempe components. The conclusion about the
[middle five](../MettapediaFourColor/LocalPortArcRun.lean) uses full
planar minimality only in supplying and consuming the smaller map.

Each five touching just one high vertex must therefore be beside a
non-five on that rim. Each non-five has only two sides. With d, o, s
measured at the same high vertex, this gives

```
d ≤ o + 2o + s ≤ 3(2o + s)/2.
```

The [selected vertex](../MettapediaFourColor/LocalPortArcRange.lean)
has 7 ≤ d ≤ 16. Summing instead gives Q + 36 ≤ 12h, where Q is
the sum of d − 6 over the high vertices. Since Q ≥ h, at least
four high vertices are needed.

Finally every vertex is a defect or touches a defect, by the all-six
wheel law. Every five touches a high vertex. A high vertex and its
rim cover the five itself. Its two further neighbours outside that
wheel lie across the adjacent rim edges. All those exterior positions
together [cost at most d](../MettapediaFourColor/LocalPortArcDensity.lean).
Writing N for the number of dual vertices gives

```
N ≤ sum over high vertices of (1 + 2d) = 13h + 2Q ≤ 37h − 72.
```

These are restrictions on a least counterexample. A repair at one
of the remaining neighbourhoods is still needed.

### One unmatched five on an even rim

Read a wheel of even degree in reverse rotation order. Start with
a five and a six, then concatenate any sequence of the blocks
`6` and `55` to complete the rim. For example,
`56 55 6 55 6` has degree eight and qualifies.

A five advances one step along the second row, a six two steps.
Contract the core together with position 0 and the odd positions
from 3 onwards. They are spaced. From a colouring of the smaller
map, rename the colours to read

```
0 1 2 0 a 0 b 0 c 0 ...  (back to position 0).
```

All free letters are nonzero. Each remaining block sees a triple
`0 a 0`. In a block of two fives, the first sees `0 a` and the second
sees `a 0`. Give the hub colour 0 and the initial five and six
colours 2 and 3. Along the remaining path we have the nonzero
colours except the indicated letter, repeated twice in a double
block. The last colour must differ from 2.

* If a step has two choices, both colours of the next list remain
  possible, and so on to the last list. Hence failure
  [forces the whole path](../MettapediaFourColor/LocalPortRibbonPath.lean)
  from 3 to 2. At each step the old colour, the letter and the
  new colour are the three different nonzero colours.
* Separate colours {0,1} from {2,3} at the first 1 to 2 transition.
  The exterior supplies a return. On the arc containing the initial
  0 and 1 we can interchange 2 and 3, or interchange 0 and 1.
  [Both alternatives](../MettapediaFourColor/LocalPortRibbonCut.lean)
  come from whole components of the same exterior colouring.
* Suppose interchanging 2 and 3 also fails. Read both forced paths
  backwards from 2 on the affected suffix. The letter must be 1,
  since otherwise one of the two letters would equal the current
  path colour. Thus on that suffix both paths alternate 2 and 3.
  Number the path starting at step 0 with colour 3. The length is
  even, so the suffix has 2 at even steps and 3 at odd steps. Before
  the first 2, the original path has 3 at even steps and 1 at odd
  steps. These descriptions disagree at **both** parities.
* Choose the 0 and 1 interchange instead. The preceding argument
  ensures that position 3 stays zero and that the path has already
  reached 2 when it has to avoid changed zeroes. Give the first
  two petals colours 3 and 1. Exchange 1 and 3 along the original
  path up to its first 2. The earlier letters are 2, and the step
  into 2 is still legal. Keep the rest of the path. On the changed
  suffix its colours avoid both 0 and 1. It ends in 2 beside 3.

The [parity argument](../MettapediaFourColor/LocalPortRibbonParity.lean)
and [reconstruction](../MettapediaFourColor/LocalPortRibbonRepair.lean)
work even when one letter serves two petals or the cut crosses a
block. The [wheel law](../MettapediaFourColor/LocalPortRibbonRule.lean)
has no length bound.

### Why some high vertex has degree at most thirteen

Refine the earlier score. Start with 2o + s. A five touching at
least three high vertices pays one extra to a high neighbour if
its two flanks there are fives. There is
[at most one extra](../MettapediaFourColor/LocalPortTileCharge.lean)
per five. Indeed, the other high neighbours of an isolated high
position on a pentagon must occupy the two adjacent positions
opposite it. Hence a five touching k high vertices still pays at
most 2(k − 1). Again some high vertex has score at most eleven.

On this rim draw two kinds of tiles.

* A non-five covers itself and both flanks.
* If two consecutive fives have a high vertex opposite their edge
  outside the wheel, mark the edge and cover its two ends.

The [middle-five rule](../MettapediaFourColor/LocalPortTileGeometry.lean)
ensures coverage. Each two-position tile is paid by its endpoints.
A five on two marked edges pays twice by the extra rule. Thus
there are at most five tiles. If the rim length is at least 14,
there is [at most one unit of overlap](../MettapediaFourColor/LocalPortTileCount.lean).
An overlap requires five triples on a rim of length 14.

Adjacent non-fives would overlap twice. A high petal would have
a five on each flank, costing two more units. Neither flank can
pay for a marked edge, since any overlap excludes two-position
tiles. Thus all the non-fives are sixes.

Pair consecutive fives across every unmarked edge. A five covered
once has exactly one such partner. With no overlap the paired
wheel law applies. With one overlap, just one five is left between
two sixes. Start at that five and apply the even-rim law above.
Both cases contradict minimality. Consequently
[`thirteen`](../MettapediaFourColor/LocalPortTileExclusion.lean)
selects a high vertex of degree **7 through 13** with score at most
eleven. This conclusion uses smaller planar maps. It leaves the
repair of the remaining short rims open.

### Every five and every six has a high neighbour

We can now [contract several regions](../MettapediaFourColor/LocalPortRegionFamily.lean)
in a single smaller map. Divide a wheel into a hub region and
disjoint intervals of petals. Assign boundary positions to the
regions they touch. Two positions assigned to the same region
cannot be consecutive. The [disk argument](../MettapediaFourColor/LocalPortPartitionDisk.lean)
proves that each region and its complement are connected. One
colouring of the quotient gives a common colour to the positions
assigned to each region. We retain that whole exterior through
each exchange. The [reconstruction](../MettapediaFourColor/LocalPortPartitionRun.lean)
returns its final colouring everywhere outside the wheel.

Suppose all six neighbours of a six have degree five or six. Pair
the fives within each run. Even runs use the matched wheel. One
odd run uses the ribbon. At least two odd runs leave just the four
rows below up to rotation. Each digit on the boundary is a colour,
and each letter can take any colour different from its two equal
neighbours. In the first three rows name the first two colours 0
and 1, then choose the remaining names so `a` differs from 3.
In the last row the three regions touch pairwise, fixing all names.

| Petal degrees | Boundary | Starts | Needing exchange | Cuts along a branch, at most |
|---|---|---:|---:|---:|
| [565666](../MettapediaFourColor/LocalPortPartitionDirect.lean) | `01a10b0c0d` | 54 | 0 | 0 |
| [565556](../MettapediaFourColor/LocalPortPartitionDirect.lean) | `01a10b0c` | 18 | 0 | 0 |
| [566566](../MettapediaFourColor/LocalPortPartitionOpposite.lean) | `01a1b10c0d` | 54 | 3 | 4 |
| [565656](../MettapediaFourColor/LocalPortPartitionAlternating.lean) | `01a12b20c` | 27 | 2 | 1 |

The finite checks in Lean cover the six positions, permitted starts,
direct fillings and every return of each chosen cut. A cut may
require several whole-component moves. The proof does not give a
constant bound on the number of edges changed. The starts include
all required words and may include words with no physical exterior.

Thus [each six](../MettapediaFourColor/LocalPortSixHigh.lean), like
each five, needs a neighbour of degree at least seven. In a least
counterexample the closed stars of the high vertices cover the map.
Write `h` for their number, `Q` for their total degree excess above
six, and `r` for the extra copies when each vertex is counted once
for every high star containing it. The stars count `7h + Q` vertices
with multiplicity. There are `12 + Q` fives by Euler. Hence the
[exact constraints](../MettapediaFourColor/LocalPortDominates.lean)
on the number of sixes and the total size are

    number of sixes + r + 12 = 6h
    number of vertices + r + 36 ≤ 19h

The second bound uses the earlier inequality `Q + 36 ≤ 12h`.
These constraints still allow high vertices to meet each other,
and leave the general selection problem open.

### Five distinct high vertices of degree seven through thirteen

Use the same score as in the thirteen-degree bound. A high vertex
touching no other high vertex has score at least **eight**. All high
vertices have score at least **seven**. In the equality case the
vertex has degree seven and touches another high vertex.

**The two-run repair.** First suppose only fives and sixes surround
the hub. There must already be two nonadjacent sixes, by the fan
argument. Suppose there are exactly two. Count the fives on the two
arcs between them. The lengths can be arbitrarily large.

* Two even runs pair off. Use the matched wheel.
* Two odd runs give an initial 565, then pairs, a six and more pairs.
* With one odd run of length at least three, start with 5556 at its
  end. Again pairs, a six and pairs remain.
* With one odd run of length one, start with 656. Only pairs remain.

The [rotation proof](../MettapediaFourColor/LocalPortTwoAlign.lean)
makes the choice before a smaller map is coloured. In the last
three cases use two [connected regions](../MettapediaFourColor/LocalPortTwoRegions.lean).
Call the hub region A. The other region B takes the middle six
of 565, the last three petals of 5556, or all of 656. Pin the
indicated slots to their regions. The last A is also the first
slot of the tail. Pin every second slot from there back to slot zero.

| Initial petals | Exterior slots | Petal colours |
|---|---|---|
| 565 | A B c B A | u v u |
| 5556 | A B c d B A | v u B v |
| 656 | A B c d B A | u B v |

Read A and B now as their colours. They differ by adjacency.
Take u,v to be the other two colours. In the first row choose v
different from c. In the last two rows take u different from c and
v different from d. This is possible because c and d differ. A
five reads the two slots it spans, a six reads three. This verifies
each [initial segment](../MettapediaFourColor/LocalPortTwoHeads.lean)
by hand.

Each remaining pair sees a common list of two available colours.
Between different prescribed endpoints, colour the pair from left
to right. If possible use the far endpoint colour on the first
petal. Otherwise neither petal needs it. The second petal can
therefore stay different from the far endpoint. Repeat for as
many pairs as needed. When the initial segment ends agree, there
is a six between the two strings of pairs. Give it a colour
avoiding A, its middle slot and the common end colour. This makes
the endpoints different on each string, even when a string is
empty. [Both strings](../MettapediaFourColor/LocalPortTwoTails.lean)
use that same choice. Thus [at least three sixes](../MettapediaFourColor/LocalPortTwoExclusion.lean)
are necessary.

**Low score.** With no high neighbour, a score at most seven now
means exactly three sixes and at most one unit left for fees. Three
consecutive fives would require a marked edge and two fees. So the
three runs have lengths at most two and sum to at least four.
The [four possibilities](../MettapediaFourColor/LocalPortTileShort.lean)
up to rotation are 220, 112, 122 and 222. The first and last pair
off. The third uses the ribbon. For 112 read 5656556, pin the
initial 565 as above, and pin alternating tail slots to A.
The [short check](../MettapediaFourColor/LocalPortTwinSingleton.lean)
uses eleven direct fillings and four exceptional words after
renaming colours. With slots zero and one named 0 and 1, each
exception needs just one request. The word and request positions
start at zero.

| Word | Klein difference | Turn after slot | Filling choices across returns |
|---|---:|---:|---:|
| 0101010101 | 2 | 0 | 5 |
| 0121010201 | 3 | 5 | 4 |
| 0121030203 | 1 | 5 | 4 |
| 0121030303 | 2 | 1 | 5 |

The count in the last column is of changed boundary words. One
request can change several whole components. The finite work is
checking the fillings, the legal returns and the four short shapes.

Now suppose the hub touches a high vertex. Write d for the degree,
o for the number of non-fives and F for the fees. Set aside the high
petal. Each unpaid five must touch one of the other non-fives on
the rim. Each such non-five has two sides. At least max(0, 2 − F)
of the sides are spent on the set-aside petal, since either flank
that is a five pays. Hence the [bound](../MettapediaFourColor/LocalPortTileService.lean)

    d + 2 + max(0, 2 − F) ≤ 3o + F.

With d ≥ 7, o ≥ 2 and score 2o + F ≤ 7 this forces d = 7 and
score seven.

**Global consequence.** The sum of the scores over h high vertices
is at most 12h − 24 by the earlier Euler count. Take the m vertices
with score at most eleven and let t of them have score seven.
Counting the shortfall below twelve gives

    24 ≤ 4m + t ≤ 5m.

Thus [at least five distinct hubs qualify](../MettapediaFourColor/LocalPortFiveHubs.lean).
Each has degree seven through thirteen. If exactly five qualify,
at least four are sevens touching another high vertex. This is a
supply theorem under reference minimality. Whether some qualifying
hub must supply a successful repair remains open.

### Six hubs by keeping one neighbour in the exterior

In a reference minimal counterexample, the score of every high
vertex is at least **eight**. The Euler deficit of 24 therefore
requires [at least six distinct hubs](../MettapediaFourColor/LocalPortSixHubs.lean)
of degree seven through thirteen with score at most eleven.
If exactly six qualify, all six have score eight.

**Why only two shapes remain at seven.** The previous bound fixes
the degree at seven and gives a high neighbour H. Write o for the
number of non-fives on the rim, h for the number of high neighbours
and F for the fees. Each unpaid five needs an adjacent six. A six
has just two sides, so
[the count](../MettapediaFourColor/LocalPortTileHeat.lean) gives

    7 − o ≤ 2(o − h) + F,     2o + F = 7.

It follows that h = 1 and o is two or three. With one six, both its
sides must serve unpaid fives. Neither of those fives touches H.
With two sixes there is only one fee, so at least one six touches H.
Three consecutive fives would require two fees. This fixes the
[remaining order](../MettapediaFourColor/LocalPortTileSeven.lean)
up to reflection.

**One quotient, two regions.** Keep H in the exterior. Read H at
position zero and the remaining boundary in order. A five spans
one edge of this boundary and a six spans two. Consecutive petals
share the slot at their junction. Region A contains the hub, H and
all petals outside B. The table gives the petals taken by B in
brackets. Each letter in the last column belongs to the indicated
region. A dot is free.

| Six petals in order | Short boundary |
|---|---|
| 555[6]55 | `A.A.B.BA.` |
| 55[655]6 | `A.AB.B.BA.` |

Both regions are connected. The first and last slots beside H
are free, so contracting the regions and lifting the colours leaves
all exterior edges at H proper. The [full layout](../MettapediaFourColor/LocalPortArcRegions.lean)
can have any number of further slots around H. One use of
minimality supplies the [whole exterior colouring](../MettapediaFourColor/LocalPortArcQuotient.lean).
The letters specify initial equalities. Exchanges may change them.

**How to check a request.** For a nonzero Klein difference, split
the four colours into its two pairs. Request a cut at a gap where
the boundary passes between pairs. A return must occur at a
different such gap. The cut gives two sides. Within each side and
pair, change all the sites or none by the chosen difference.
These changes lift to whole exterior components. For each possible
return the [rule](../MettapediaFourColor/LocalPortArcRequest.lean)
checks a direct answer or passes the resulting word to an earlier
repair. A direct answer gives the centre colour followed by the
seven petals, ending with the current colour of H. Check that the
petals avoid the centre and each other cyclically, and that each
of the first six avoids all slots it spans.

| Order up to reflection | Proper words up to palette | Direct | Exceptions | Maximum requests in this proof |
|---|---:|---:|---:|---:|
| [555655](../MettapediaFourColor/LocalPortArcOneSix.lean) | 27 | 20 | 7 | 1 |
| [556556](../MettapediaFourColor/LocalPortArcTwoSix.lean) | 41 | 39 | 2 | 5 |

For example, the second row has exceptional words `0102020201`
and `0102021201`. Both request the gap after position six, with
differences 3 and 2 respectively. The second needs at most two
requests. The short proofs give all replies, with the most
significant digit first. [Reflection](../MettapediaFourColor/LocalPortArcMirror.lean)
keeps position zero and uses exactly the same exterior route.
Lean checks the finite case splits, fillings and possible returns.
The word counts summarize the initial equality patterns and are
separate from the proof of coverage. One request may move several
components. Universal selection from the remaining hubs is open.

### When adjacent hubs compete for the same fives

In the dual of a reference minimal counterexample, call a vertex
**high** if its degree is at least seven. The score counts each
non-five on its rim twice and adds the fees above. Two high vertices
of score eight can be adjacent only if they form an isolated edge
in the graph of high vertices.

**The tight rim.** Write d for the degree, h for the number of high
neighbours, o for the number of non-fives and F for the fees. Give
one unit to each non-five, one to each position next to a six for
each such six, and the fee to its own position. Every position gets
at least one unit, hence

    d + 2h ≤ 3o + F = score + o.

At score eight with h ≥ 2, this forces h = 2 and o = 3 or 4.
If o = 4, there are no fees, so neither high neighbour can be next
to a five. Each is next to at least one six. That wastes at least
two units, although at most one is spare. Thus o = 3, d = 7 and
every position gets exactly one. The unique six has an unpaid five
on each side. The next position out on either side cannot be high
or six, so both are fives. This [determines the order](../MettapediaFourColor/LocalPortTwoHot.lean).

    6  5  5  H  H  5  5

The same argument excludes three high neighbours at score nine.
They would force d = 7, o = 4 and equality, again leaving room
for only two high neighbours.

**Use both sides of an edge.** Suppose adjacent high vertices x
and y both score eight and x has a second high neighbour. The
order above puts x and y in a triangle with that neighbour. Thus
y also has the same tight order. The other triangle on xy has a
five p at its tip. Its neighbours in order are

    y  x  a  t  b

Here a and b are the unpaid fives from the two tight rims. The
only high neighbour of a is x and the only one of b is y.
The vertex t cannot see x or y because the rim has no chords.
It cannot be high because it touches a. If t has degree five,
its two neighbours beyond b, p, a each touch a or b. That leaves
no place for the high neighbour required at every five.
If t has degree six, the consecutive fives b, p, a give the
[opposite-spoke repair](../MettapediaFourColor/LocalPortMomentApply.lean).
The [collision proof](../MettapediaFourColor/LocalPortWingCollision.lean)
uses the actual common faces.

**A balanced transfer.** Every high vertex with the tight order
requests one third of a point from each high neighbour. A payer y
scores at least nine. One high neighbour of y, the third vertex of
the triangle, cannot request anything. The five on the other side
pays a fee. Thus m requests at y imply m < h and score ≥ 2h + 1.
At score nine we also have h ≤ 2. Hence every payer retains at
least 26/3 points. Each recipient reaches 26/3. Only a score-eight
vertex with at most one high neighbour can remain below that level.
Call these vertices exposed.

Write N for the number of high vertices, E for the exposed ones,
M for those scoring at most eleven before transfers, and X for
payers initially scoring twelve or thirteen. The [sum of transfers](../MettapediaFourColor/LocalPortThirds.lean)
is zero. A vertex in X loses at most four thirds more than its
original surplus above twelve. A vertex scoring at least fourteen
retains twelve. Counting the Euler deficit in thirds gives

    72 ≤ 10N + 2E,       72 ≤ 10M + 2E + 4X.

Thus [at least eight high vertices or an exposed hub](../MettapediaFourColor/LocalPortShareSupply.lean)
are necessary. The first count concerns all high vertices. It does
not supply eight vertices of score at most eleven.

**A repair at an exposed seven.** Two runs of exactly two fives
leave three other positions, at least two of which are sixes.
Retain the remaining position. Depending on its location the six
petals read 556556, its reverse, or [556655](../MettapediaFourColor/LocalPortArcCentral.lean).
For the last order use the same short boundary `A.AB.B.BA.` and
put the bracketed petals of 55[665]5 in B. Up to renaming colours,
38 of 41 words fill directly. The finite check has three exceptions.

| Word | First difference | Turn after slot | Maximum requests |
|---|---:|---:|---:|
| 0102020201 | 3 | 0 | 4 |
| 0102321203 | 1 | 8 | 1 |
| 0102323201 | 3 | 1 | 1 |

The Lean proof checks the fillings and the replies to each request.
[The choice of arc](../MettapediaFourColor/LocalPortTwoGaps.lean)
uses only the degrees. The smaller planar quotient and the common
colouring come from the retained-petal construction. Other exposed
rims and the case of many high vertices remain open.

### A long rim forces a periodic word

Let a high vertex have degree d and score s. Set m to the integer
part of s/2. In a reference least counterexample the [length
bound](../MettapediaFourColor/LocalPortNearLimit.lean) is

    d + 2 ≤ 3m

with just one possible exception. The exception has d = 3m − 1,
m even and at least six. Its rim, up to rotation, reads 56 followed
by m − 1 copies of 556. This is a necessary condition, with no
claim that an exceptional hub exists.

**Why the period is forced.** Suppose d ≥ 3m − 1. Each non-five
covers three positions and each marked edge covers two. Both
cost two units. [Covering the rim](../MettapediaFourColor/LocalPortTileCount.lean)
needs exactly m tiles. At most one position can be covered twice,
and then all tiles must have length three. Two adjacent non-fives
would already give two overlaps. A petal of degree at least seven
would have a five on each side. Both would need a fee, and neither
fee can belong to a marked edge without creating an overlap in
the presence of a two-position tile. Only one spare unit remains.

An exact tiling gives the matched wheel. In the remaining case,
the double cover is a five between two sixes. Write 0 for a five
and 1 for a six. Away from this five every three consecutive
bits sum to one. Starting at the overlap the first two bits are
01, so the next bit must be 0. Continue to obtain
[010010...01](../MettapediaFourColor/LocalPortTilePeriodic.lean).
Odd m gives an even wheel and the earlier ribbon repair.

**What changes for odd wheels.** Read the free colours of the
remaining petals after the initial 56. Two consecutive fives in a
pair see the same free colour. Suppose direct filling and exchanging
2 and 3 beyond the cut both fail. Reading backwards forces the free
colours there to be 1. The path alternates between 2 and 3. Reading
forwards from 3, the adjusted path can rejoin as soon as the original
path hits 2. Until that hit, it alternates between 3 and 1 and every
free colour is 2. Thus failure to rejoin leaves just one possible
[form at any length](../MettapediaFourColor/LocalPortRibbonParity.lean),
an even number of twos followed by an odd number of ones.

For m = 4 the rim reads 56556556556. In the nine free colours a
break at four would split a pair. This leaves four words, written
here with the pinned slots included.

| Twos before the break | Boundary | First difference | Turn after slot | Maximum requests |
|---:|---|---:|---:|---:|
| 0 | 012010101010101 | 2 | 1 | 1 |
| 2 | 012020101010101 | 2 | 10 | 3 |
| 6 | 012020202020101 | 2 | 12 | 4 |
| 8 | 012020202020201 | 1 | 2 | 2 |

**Finite computer check.** Lean verifies the [18 requests and 73
filling entries](../MettapediaFourColor/LocalPortElevenBreaks.lean),
including every possible return at each request. The entries are
explicit witnesses. One request may involve several whole-component
exchanges in the same exterior. This covers the odd eleven-wheel.
The other near-limit possibility at degree eleven, three sixes
and a marked edge, already has an exact tiling.

**Consequence for supply.** Let M count high hubs of score at most
eleven and S count those of score at most nine. These sets lie in
degrees 7 through 13 and 7 through 10 respectively. The second is
a subset of the first. Each step of three degrees starting at
eighteen forces another two points above twelve. The [Euler
bound](../MettapediaFourColor/LocalPortShortSupply.lean) gives

    12 + sum over high hubs of max(0, floor(d/3) − 5) ≤ M + S.

For instance, if M is seven, at least five of the seven have
degree at most ten. The argument uses full minimality to colour
smaller maps. Selecting a successful exchange on an arbitrary
residual sphere remains open.

### Looking through a six

Take a high hub y and a degree-six neighbour x. Suppose both
triangles at the edge yx have third vertices of degree five. In a
reference minimum, **x has another high neighbour**. Otherwise
the neighbours of x read

    y   5   a   b   c   5        a, b, c in {5,6}.

[Eight cases](../MettapediaFourColor/LocalPortFlankedRule.lean)
suffice, whatever the degree of y. Keep y when taking the smaller
planar quotient. In the [longest case](../MettapediaFourColor/LocalPortFlankedLong.lean)
keep its edge to the contracted region as well. After naming colours,
the quotient gives a boundary of the form

    0 1 2 a 2 b 2 c 2 d.

Here the letters denote colours. The first three each avoid 2 and
the last avoids both 0 and 2. That leaves 54 entries. Eleven explicit
fillings handle 49 of them. Five need exchanges, two by reflection.
Each request covers every possible return, and each continuation
uses the resulting complete exterior colouring. The finite colour
checks and the choice among eight degree patterns are part of the proof.

**Why the exits are distinct.** Call a five unpaid if its fee at y
is zero. Suppose the two fives at yx are unpaid. Neither can touch
another high vertex. A second high neighbour z of x must lie
opposite y in the cyclic list of six neighbours. A second common
neighbour of y and z would create a four-cycle. Its diagonal must
run to x and would make one of the unpaid fives touch z. Thus x
is the only common neighbour. Two different such sixes lead to
[different high vertices](../MettapediaFourColor/LocalPortAcross.lean).
An edge between the destinations would require a common supporting
neighbour of y, also impossible.

**Count the exits.** Write d for the degree of y, h for its number of
high neighbours, o for its number of non-fives and F for its total
fees. At least d − o − F neighbours are unpaid fives. Each needs a
six next to it on the rim. Count one more incidence for each of the
D unpaid fives between two sixes. There are o − h sixes. Each
supplies at most one incidence except when both sides are unpaid
fives. Each such exception gives one distinct destination. Thus

    d − o − F + D ≤ o − h + number of destinations
    d + h + D ≤ score + number of destinations.

This [bound](../MettapediaFourColor/LocalPortAcrossSupply.lean)
works at arbitrary high degree. In the case d = 10 and score = 8,
at most three non-fives would force exactly three sixes and one of
[three ribbon readings](../MettapediaFourColor/LocalPortTenGaps.lean),
all repairable. So o = 4 and F = 0. If two non-fives were consecutive,
they would use both spare places in the tiling and force the matched
wheel repair. Thus every six has two unpaid flanks. The hub and
[its four destinations](../MettapediaFourColor/LocalPortTenDestinations.lean)
are five pairwise nonadjacent high vertices. This proves a spacing
condition. It leaves open how much charge each destination can spare
and how many other hubs may need it.

### Paying from the other side of a six

The same rim has to serve two purposes. It supports the unpaid
fives here, and it may have to pay the high vertex across a six.
Keeping track of **which side** is used gives a sharper bound.
In a reference minimum there would be at least five high vertices
with

    degree + number of high neighbours ≤ 11.

**The local repair.** Say an unpaid five u at y is paired if it
has another five beside it on that rim. Let the other neighbour
beside u be a six x. In the triangle on xu away from y the third
vertex must be a six. Indeed u has no other high neighbour. If
that third vertex were a five, reading around u from y on the
side of x would give

    y   6   5   a   5       a in {5,6}.

[Retain y](../MettapediaFourColor/LocalPortTailRule.lean) and use
the smaller planar quotient for the four remaining neighbours.
After naming colours, the two readings leave 12 and 18 boundary
words respectively. In the first reading only 0102303 requires
an exchange. In the second the two exceptions are 01020201 and
01023203. The longest possible sequence of requests is

    01020201 → 01020301 → 01202301 → 01203201 → fill.

The [finite checks](../MettapediaFourColor/LocalPortTail.lean)
include the fillings for every other return at every step.
Reflection supplies both reversed readings. Each continuation
uses the full colouring produced by the previous exchange.

**The transfer.** At a six with two unpaid flanks, ask the high
vertex opposite for one unit per paired flank. Count one unit
as half a point of the earlier score. These requests have a
[unique destination](../MettapediaFourColor/LocalPortCrossCharge.lean).
Around the six x read y,u,v,z,v′,u′. The flank u at y uses the
side v at z. The repair forces v to be a six whenever u makes a
request. The reverse side uses v′. No second source can charge
through the same x at z.

**Why there is room.** At each high vertex, give each neighbouring
six two places. An unpaid five with two sixes beside it uses one
place at each. A paired unpaid five uses two at its single six.
Every unpaid five has now taken two places. A six with two unpaid
flanks can cover the excess exactly with its requests.

What if that same six must pay an incoming request? An unpaid
flank here cannot be paired. Otherwise the repair, read backwards,
would require a six where the source has an unpaid five. So
each side of an arriving six can support a single unpaid five
or pay along an edge to another six. The two uses are disjoint.
This [count](../MettapediaFourColor/LocalPortCrossJoint.lean)
works for every rim length.

Write C for units requested, P for units paid and s = 2o + F for
the original score. There are o − h sixes and at least d − o − F
unpaid fives. Therefore

    2(d − o − F) + P ≤ 2(o − h) + C
    2(d + h) ≤ 2s + C − P.

Summing cancels the transfers. Euler gives a deficit of at least
48 against the target of 24 per high vertex. Since d ≥ 7 each
vertex contributes at most ten to the deficit. Thus at least
[five vertices](../MettapediaFourColor/LocalPortCrossEleven.lean)
have d + h ≤ 11. Their original scores can exceed eleven. At a
deficit with s ≥ 12 an actual payment, hence a pair of adjacent
sixes on the rim, is necessary.

A separate calculation at **one whole point** per request pays
the ten of score eight in full. It requests at least four units
and pays none. The two prices give separate inequalities. Using
the higher price for receipts and the lower price for payments
would break cancellation. A successful repair at one of the
remaining vertices is still needed.

### When all crossings stay inside

A high hub has degree at least seven. Follow a six on its rim
when both flanks are unpaid fives. Cross to the opposite high
hub and repeat, allowing every possible continuation. There are
two ways this can end.

* At some reachable hub a six has a flank of degree at least
  six, or a flank of degree five that touches another high hub.
  This is a [boundary triangle](../MettapediaFourColor/LocalPortRingExit.lean).
* Every such six at every reachable hub allows a crossing.
  Then the whole sphere can be coloured using one smaller map.

Here is the second argument. Every crossing can be read in
reverse. The rule about an incoming request prevents a five
beside that six from also sitting beside a five on the rim.
It cannot sit beside another high either, since it is unpaid.
So the rim [alternates](../MettapediaFourColor/LocalPortRingReturn.lean)
between fives and sixes. At a six the two opposite hubs account
for all its neighbours. At a five the two adjacent sixes
account for both neighbours off the rim. Thus no edge leaves
the union of these stars. By connectedness it
[covers the sphere](../MettapediaFourColor/LocalPortRingSpread.lean).

Reserve colour zero for all the sixes, which are independent.
The high hubs are independent too. Each five touches just one
hub, its anchor, and at most two other fives. Adjacent fives
have distinct anchors. [Contract the spokes](../MettapediaFourColor/LocalPortRingHubs.lean)
from every hub to its fives, all at once. The result is a
planar quotient with strictly fewer darts. In one colouring
of this smaller map each five reads the two bits at its anchor.
The words at adjacent fives differ.

Use the first bit to give each hub the name red or blue. Each
five may use either of the other two nonzero colours. Why do
these choices fit together around every ring?

* A path fills greedily. On a cycle with unequal neighbouring
  lists, start with a colour absent from the last list. Go
  around the long way. The last vertex need only avoid the
  previous colour, since its list already excludes the first.
* If all lists agree, the first bits agree. The second bits
  therefore differ across every edge. Use those bits to choose
  between the two available colours.

The [list proof](../MettapediaFourColor/LocalPortRingRigid.lean)
uses the degree sum in a smallest failing subset and needs no
enumeration of paths or cycles. The [palette](../MettapediaFourColor/LocalPortRingNames.lean)
check in Lean is finite, with four words and sixteen ordered
pairs. The argument works simultaneously for arbitrarily many
rings sharing anchors. The smaller map supplies a single bit
pair at each shared anchor.

In a reference minimal counterexample the colouring alternative
is impossible. Thus [every high hub touching a six reaches a
boundary triangle](../MettapediaFourColor/LocalPortRingNative.lean).
If it touches no six it has two nonadjacent high neighbours.
In particular at least five hubs with d + h ≤ 11 satisfy this
alternative. A route may have length zero and several routes
may meet. Reaching a triangle still leaves the problem of
repairing it. These geometric routes do not prescribe Kempe
switches.

### When paths share both ends

Suppose each site of a path must avoid zero and one nonzero
anchor name. There are exactly two choices at each site. Fix
one legal colour at the first site. What may the last site wear?

[Send a single message](../MettapediaFourColor/LocalPortRingWire.lean)
along the path. A nonzero message means that colour is forced.
Zero means that either legal colour is possible. It never means
to colour the site zero. For the next anchor b the update is

    free      -> free
    forced p  -> p + b

Addition is bitwise exclusive or. If p differs from b, the next
site must avoid both and the third name is p + b. If p equals b,
either remaining name works. From two available predecessors,
at least one differs from any requested next colour. This proves
both directions of the update and recovers a whole path for each
accepted end colour.

Try both starts. If both remain forced, their current colours
are the two distinct legal names. For both to stay forced the
next anchor has to be the third name again. Consequently a
[change of anchor](../MettapediaFourColor/LocalPortRingJoint.lean)
leaves at most one forbidden **pair** of tip colours. With a
constant anchor the path alternates. Closing a ring therefore
fails exactly for odd length with a constant anchor.

Now join [three paths](../MettapediaFourColor/LocalPortRingBundle.lean)
at both tips. Their interiors are disjoint, and the paths have
the same anchor at each shared tip. If every path has an anchor
change, at most three of the four possible pairs are excluded.
Choose a surviving pair once, then recover all three interiors.

Four paths can fail. Give both tips anchor B and use one path
for each pair of legal names s,t. Its four anchors are

    B    B+s    B+t    B

At the choice s,t both interior sites must wear B, so their
edge fails. This obstruction concerns fixed anchor names. It
does not exclude changing the exterior or choosing different
paths. Geometric supply is a separate question.

The finite palette identities use at most three two-bit inputs
in the kernel checks. The length and the two-way reconstruction
are proved by induction. A [Micromath replay](../../../tools/fourcolor/micromath/embedded/README.md#passing-a-colour-constraint-along-two-paths)
tests sharing the update across two paths with common inputs.

### Copying part of a second colouring

Suppose p is proper except at the edge xy. At each vertex i we
can either keep p(i) or take a proposed colour q(i). If we take
q(i) and the old colour at a neighbour j is q(i), we must take
q(j) too. Draw an arrow from i to j in this case.

Start at x. Change every vertex reachable by arrows, including x.
The [only possible failure](../MettapediaFourColor/LocalPortPush.lean)
is an edge inside that set whose proposed colours agree. Indeed
an edge leaving the set cannot fail, since it would be another
arrow. Outside the set the old bad edge is gone. Conversely,
any successful mixture using the proposal at x is forced to use
it throughout the same set. This test is exact.

Now suppose the proposal itself is proper except at uv. It fails
from x exactly when x reaches **both** u and v. We can start at
either x or y, since at least one must change. So any one missing
arrow path among the four below suffices.

    x -> u       x -> v
    y -> u       y -> v

We can freely permute the names of the second field before
drawing arrows. In particular we can take a permutation of p
itself and test whether the two ends of its gap still reach
each other. The [strict improvement theorem](../MettapediaFourColor/LocalPortPushGain.lean)
applies this test to actual integrated fields on the faces of
a cubic sphere. It needs no colouring of a smaller map. It
leaves open whether some pair and alignment must succeed.

**A four-face change at the locked opening.** At the edge 1–3
of the 52-vertex example the component exchanges alone are
permanently locked. Keep the same mark and perform two of them,
fixing names 3 then 1 on the components through vertex 0.
The [resulting field](../MettapediaFourColor/LocalPortPushReturn.lean)
is still locked under the old moves. Its dual gap has labels
0 and 3. Rotate the names 0 to 2, 2 to 3 and 3 to 0 on faces
0, 1, 2 and 6. These faces contain one end, omit the other
and are closed under the requests. Thus this larger move
succeeds. The [face differences](../MettapediaFourColor/LocalPortPushChart.lean)
give a Tait colouring on the original rotation.

The propagation argument is by hand. The finite checks in Lean
verify the two whole components, the face field and the closure
of the specified four faces. The [program replay](../../../tools/fourcolor/micromath/embedded/face_rotation.py)
also checks that no single palette permutation on a subset
repairs the original starting field and that deleting any one
of the four selected faces spoils this particular repair.

### Matching the four names across a cut

There is a shorter way out of the same lock. Keep the first field
p and obtain a second field q by one exchange. Paint a set S with
a relabelled copy of q and leave p everywhere else. Put an end
of p's gap inside S and an end of q's gap outside. This removes
both possible internal conflicts. Only crossing edges need a test.

Draw a four by four square. For each crossing edge ij with i inside
and j outside, cross out column p(j) in row q(i). A permutation
must select a clear cell in each row with no column repeated.
[Hall's marriage theorem](../MettapediaFourColor/LocalPortPushHall.lean)
says this is possible exactly when there is no completely crossed
rectangle of size 1 by 4, 2 by 3, 3 by 2 or 4 by 1. Indeed, k rows
without k available columns have at least 5 − k common forbidden
columns. The converse follows by counting.

For fixed p and q, different parts of a cut contribute to one
square by union. They must use the same permutation. If S grows
by one vertex, remove the incidences now internal and introduce
the new crossings. The [update rule and strict gain](../MettapediaFourColor/LocalPortPushCut.lean)
retain the witnesses behind the cells. Another edge can still
forbid a cell after the first edge disappears.

On the [locked example](../MettapediaFourColor/LocalPortPushSplice.lean)
exchange the component through vertex 0 keeping name 1 fixed.
The single face 0 crosses out an entire row. Taking faces
0, 1, 2, 4, 5 and 6 instead permits the assignment
`0,1,2,3 ↦ 3,0,1,2`. Lean checks the physical component, both
fields, the obstruction on one face and the completed colouring
on the original sphere. The splice is an additional operation
beyond ordinary two-colour exchanges.

The [program](../../../tools/fourcolor/micromath/embedded/face_splice.py)
checks uniqueness for this cut and computes shortest exchange
distances before splicing on this one orbit. The geometric question
is whether some such cut and pair of fields must exist across
the supplied contacts of every remaining map.

### When a second gap helps

Imagine two railway loops and one broken link between them.
Sending a signal round either loop cannot repair that link.
Make a second break between the same loops. Now each loop has
two ends to join. The two signals together repair both breaks.

On a cubic graph, give the edges values in the Klein four group
and require the three values at each vertex to sum to zero.
A zero is a gap. With no gaps the three incident values are
distinct, giving a Tait colouring.

Here is a test for any number of gaps. Choose a nonzero value
`b`. Mark the two ends of each gap, with multiplicity. On the
graph of edges carrying either nonzero value other than `b`,
each connected component must have an even number of marks.
This is necessary and sufficient for filling all gaps with `b`
and adding `b` only along those allowed edges.

* Necessity follows by summing changes on one component.
  Every allowed edge is counted twice.
* For sufficiency, choose a vertex in each component and send
  each mark to that vertex along a path. Add the signals on
  shared edges before changing colours. Repeated traversals
  cancel in pairs. The even total cancels at each chosen vertex,
  and changing either allowed value gives the other one.

[Routing](../MettapediaFourColor/LocalPortPhaseFlow.lean) and
[gap filling](../MettapediaFourColor/LocalPortPhaseThread.lean)
prove this for arbitrary finite cubic graphs in the stated
geometry domain. There is also a [face version](../MettapediaFourColor/LocalPortPhaseCompare.lean).
Fix the first bit of each face colour. Mark each edge where both
bits agree. Second-bit comparisons must change on those edges.
Additional changes are permitted only on a chosen subgraph of
the edges across which the first bit differs. The same test is
exact, and integration on the sphere gives one assignment of
colours to all faces. A [bridge argument](../MettapediaFourColor/LocalPortPhaseForest.lean)
suffices when each remaining conflict is individually reversible.

**How to make a useful second gap.** Take an edge of value `a`
whose endpoints are joined by a path of the other two nonzero
values. Add `a` around that circuit. The first gap remains and
the chosen edge becomes a second gap. Recompute the components
for `b` on this new field. For gaps `xy` and `uv`, exactly three
pairings need consideration.

```text
x--y   u--v          x--u   y--v          x--v   y--u
```

Each line means connectedness by an allowed path. One pairing
suffices. [The equivalence](../MettapediaFourColor/LocalPortPhasePairs.lean)
and [the resulting gain](../MettapediaFourColor/LocalPortPhaseChord.lean)
require no bound on path length.

On the [locked sphere](../MettapediaFourColor/LocalPortPhaseReturn.lean)
the original gap is 1--3. Open 9--10 by a circuit of length 22.
The resulting components separate 1 from 3 and 9 from 10.
The following two walks repair both gaps together.

```text
1 -- 6 -- 14 -- 16 -- 37 -- 34 -- 35 -- 32 -- 31 -- 26 -- 20 -- 9
3 -- 4 -- 2 -- 10
```

Lean checks these walks, the separation and the complete colouring.
The four-port lock for ordinary switches remains valid. The new
move deliberately passes through a field with two zeros.

**Open supply problem.** A fixed opening can resist all simple
single-chord attempts. The [finite replay](../../../tools/fourcolor/micromath/embedded/phase_chord.py)
finds such an intermediate state on this same sphere. One prior
ordinary switch repairs that failure. No general theorem yet forces
a useful circuit, a prior switch or a balanced collection of gaps
at one of the supplied contacts. The classical proof is unchanged.

### What two rounds can accomplish

In each round choose a nonzero Klein value and add it on any
even subgraph. In a cubic graph this allows a whole collection of
disjoint cycles anywhere. The second round may use different cycles
and a different value. Fix the two distinct directions `a,b`.
The initial field `f` must sum to zero around every vertex. Some
edges can already be gaps.

**Exact rule.** Pick a perfect matching `M`. Erase it temporarily
and check that every remaining cycle has even length. If so, one
can finish in the two rounds. The intermediate gaps are exactly

* the old gaps belonging to `M`, and
* the edges of `M` that previously carried `a`.

Every successful pair of rounds arises this way as far as the
gap set is concerned. In particular, a restriction on where new
gaps can occur becomes a restriction on the overlap of `M` with
the old `a` edges.

**Proof by hand.** Write every edge value as two bits in the basis
`a,b`. In a finished colouring the edges coloured `b` form a
perfect matching. Outside it, the two other colours alternate.
After round one the first bit must already be the final one,
zero exactly on this matching. The second bit is still the old
one, zero exactly where the old value was zero or `a`. This
proves necessity.

Conversely, use the alternating colouring outside the chosen
matching, putting `b` on the matching. Replace the first bit of
the old field by its final value, then do the same for the second
bit. Each change has even incidence at every vertex because the
old and final fields both sum to zero there. This is a legal pair
of rounds and gives precisely the gaps above.

Lean proves [the construction](../MettapediaFourColor/LocalPortPhaseLayer.lean),
[exact gap sets and permitted regions](../MettapediaFourColor/LocalPortPhaseExact.lean)
and [the component test](../MettapediaFourColor/LocalPortPhaseParity.lean).
The test preserves complete edge assignments. Without an overlap
restriction, finding such a matching is equivalent to finding a Tait
colouring. The missing step is a geometric way to select it.

**Why one additional gap can fail.** On a
[54-vertex example](../../../tools/fourcolor/micromath/embedded/phase_overlap.py)
all 67 perfect matchings costing zero or one new gap for some
first direction leave an odd cycle. At cost two, 31 matchings pass.
One repair keeps the gap 28--34 and opens 3--4 and 19--26.
Another fills 28--34 immediately and opens 6--8 and 7--12.
The same initial field admits an ordinary four-port repair in
four exchanges. The lower bound concerns two rounds from this
particular start. The counts and the example are program checks.

### When two alternating circuits work together

Start with two perfect matchings `F,H` meeting only at the mark.
Erase `F` for a moment. Every vertex has two edges left, so the
remaining graph consists of loops. The edges of `H` pair all the
vertices of these loops except the two ends of the mark. When
these lie on distinct loops, both loops are odd. All other loops
are even.

Choose one or more vertex-disjoint circuits alternating between
edges in `F` and edges outside it. Include the mark. Swap which
edges belong to `F` on all these circuits to form `M`. Exactly one
edge at every touched vertex leaves the matching and one enters.

Here is a way to test this choice entirely on the old strands.

1. Cut the old loops at the edges about to enter the matching.
   Rejoin the strands along the edges about to leave it.
2. Put a dot at each end of every cut edge belonging to `H`.
3. Test whether every rejoined loop has an even number of dots.

**Why this is exact.** The rejoined loops are precisely the
complement of `M`. The old mark is now available to `H`.
The uncut edges of `H`, including the mark, pair every undotted
vertex within its own loop. Thus each loop has the parity of its
dot count. An odd loop cannot alternate two colours. On each even
loop we may alternate, or start with the remaining pairs of `H`
and toggle paths joining pairs of dots. Add changes modulo two
on shared edges. Every vertex has odd incidence after the toggles
and at most two available edges, hence exactly one. This produces
a second perfect matching disjoint from `M`. Colour those two
matchings and the leftover edges with three distinct colours.

A single loop through all the changed vertices suffices. That
simplification has a limitation. When the original complement
consists of just two odd loops, both are cut by the exchange at
the mark. Then every strand meets a changed vertex, so demanding
one rejoined loop through the changed vertices demands a
Hamiltonian cycle. The dot test allows several loops.

[Lean proves the exchange and the one-loop criterion](../MettapediaFourColor/LocalPortPhaseTurn.lean),
[the exact dot test and strict gain](../MettapediaFourColor/LocalPortPhasePorts.lean).
The test allows any number of circuits. A proof that the geometry
of every remaining map supplies a successful choice is open.

**Two checks on actual maps.** For these specified pairs of
circuits, each individual exchange leaves odd loops. Both
exchanges together allow all the ends to pair.

| Vertices | First circuit only | Second circuit only | Both |
|---:|---|---|---|
| 54 | 5, 49 | 15, 39 | 18, 36 |
| 52 | 23, 29 | 15, 37 | 8, 44 |

On the 54-vertex map the ends of 13--20 and 51--52 each land on
different loops. Pair 13 with 52 and 20 with 51. The other dots
can pair within their original edges' respective loops.
[The program](../../../tools/fourcolor/micromath/embedded/phase_turn.py)
checks the paths and the full colouring. These particular circuits
show the benefit of a joint choice. Other single circuits also
succeed on both maps.

### Following odd faces through a change of matching

On a cubic sphere with a perfect matching, join faces across the matching
edges. Include isolated faces. Call the resulting components regions.

**Parity rule.** A second disjoint perfect matching exists exactly when
every region has evenly many odd faces. Face length here counts darts.
To see the rule, remove the first matching. The remaining loops are
disjoint. Each separates the sphere into two sides. The boundary length
of any region has the parity of the sum of its face lengths, since
internal edges count twice. In the other direction, sum over all
regions on one side of a loop. The other boundary loops cancel in pairs,
leaving that loop's length. Even loops can be coloured alternately.

[Lean](../MettapediaFourColor/LocalPortRegionPoles.lean) implements the
separation step by integrating a flow supported on the loop.
When two matchings meet at a single edge, there is a further shortcut.
In the two incident dual triangles look at the corners opposite the
shared edge. These two corners name exactly the odd regions, cancelling
if they lie in the same one. Indeed, label any region by one and all
others by zero. The change across a complementary loop edge is the same
at both ends. Pair vertices using the second matching. Away from the
shared edge the changes cancel. At the two remaining vertices the common
side cancels and the two opposite corners remain.
[The exact test](../MettapediaFourColor/LocalPortRegionCharge.lean)
also covers coincidence of the two regions.

**Which switches are available?** Choose a set of faces. In each dual
triangle the marked side corresponds to the matching edge. Whenever its
two ends have the same membership, the third corner must agree. Exactly
then toggling the boundary gives another perfect matching. Every perfect
matching occurs this way by integrating the difference of the two
matchings. See [the triangle rule](../MettapediaFourColor/LocalPortRegionCut.lean)
and [its converse construction](../MettapediaFourColor/LocalPortRegionReach.lean).

The residual hypothesis supplies matchings meeting on any prescribed
edge. Choose a neighbour of the opening at one endpoint and use a
matching containing that neighbour edge. It necessarily avoids the
opening. Its difference with the original matching therefore separates
the two incident faces. Orient the cut either way and minimize the
selected set by inclusion **before testing parity**. See
[existence](../MettapediaFourColor/LocalPortRegionRoot.lean).

There is a useful restriction on such a minimal side. Keep any choice of
edges outside the original matching which do not cross the cut and touch
every vertex. Such a choice exists. In each dual triangle a kept edge
joins the third corner to one end of the marked side. Any union of
components joined across kept edges therefore satisfies the triangle
rule. Taking just the component of the chosen incident face must give
the entire selected side by minimality. [This holds for every choice of
kept edges](../MettapediaFourColor/LocalPortRegionSupport.lean).

**Which switches succeed?** Write an odd face in the row of its old
region and the column of its new region. Cancel two entries in the same
cell. Their old and new connecting paths may be entirely different.
The two odd rows are known before switching. Every column must be even
afterwards. Two examples of success are

```text
                  new region               new regions
                      A                      A   B
first odd row         x                      x   .
old even row          .                      x   x
second odd row        x                      .   x
```

[The intersection law](../MettapediaFourColor/LocalPortRegionGrid.lean)
holds for any number of rows and columns. With four entries the same
[three possible pairings](../MettapediaFourColor/LocalPortRegionRelay.lean)
used for two gaps decide success and give strict progress. The
[example replay](../../../tools/fourcolor/micromath/embedded/phase_region.py)
tests both arrangements. The remaining geometric question is why some
available exchange at some supplied contact must succeed.

### Meeting four demands in one matching

Choose a set of faces containing an odd number of odd faces. Ask for
a matching edge on its boundary. Call this a **demand**. A matching
passes every such test precisely when its regions have even parity.
For if a boundary is missed, the set is a union of whole regions.
Conversely an odd region itself supplies a missed test.

[The four-demand theorem](../MettapediaFourColor/LocalPortRegionFour.lean)
uses a connected cubic sphere with the standing geometry assumptions
and a pair of perfect matchings meeting just at each chosen edge.
The pairs may vary with the edge. For **any four** demands, even
overlapping ones, **one perfect matching meets them all**. Repetitions
are allowed. Lean also permits two-bit labels with nonzero sum on
the odd faces. Project to a coordinate where the sum is one.

Here is the argument by hand.

1. At each edge try the two partners. A missed test agrees across
   the edge and distinguishes the two opposite corners by the parity
   rule above. The partners cannot both miss the same test. Away from
   the two ends of the edge they mark different sides of each dual
   triangle, so all three labels there would agree. At either end the
   other two edges lead to triangles of this kind, forcing agreement
   there too. The test could have no boundary.
2. Suppose no matching meets all four demands. Label each face by its
   four membership bits. Give each edge a width equal to the number
   of changing bits. Two different tests must fail at each opening,
   one for each partner. Hence every width is at most two.
3. At a widest edge of width `w`, sum the widths of its four neighbours.
   Each changing bit contributes at least once on each side of the
   edge. Each failed test contributes twice because the opposite
   corners differ and the edge endpoints in the dual agree. Thus
   `4w ≥ sum ≥ 2w + 4`. Equality forces width two throughout this
   neighbourhood. [Connectedness propagates the equality](../MettapediaFourColor/LocalPortRegionSpread.lean).
4. Write the four bits as `a,b,c,d`. Colour each face by the two bits
   `a XOR b, a XOR c`. Equal colours would require the first three bits
   to stay fixed or all three to change. Neither permits exactly two
   changes in four positions. So the colouring is proper. Taking
   differences across edges gives the three distinct nonzero colours
   at every cubic vertex. Any one colour class gives a perfect matching
   with even complementary loops, contradicting the supposed failure.

**An unbounded collection at one opening.** Fix an edge and consider
all old perfect matchings omitting it. Either partner at that edge meets
every demand missed by any of these old matchings, simultaneously.
Indeed, a test missed by the new matching agrees across the edge.
If an old matching also missed it, that matching would force the
opposite corner in each triangle to agree with the endpoints. This
contradicts the opposite-corner rule. [One more arbitrary test](../MettapediaFourColor/LocalPortRegionFence.lean)
can be met by choosing between the two partners. A previously met test
can become a new miss.

**How many times must a face change?** Allow changes only inside some
fixed set of faces. At any stage a challenger may specify any missed
demand. A reply takes an inclusion-minimal legal side through an edge
of that boundary and retires its faces. A first reply on the whole
sphere [always exists](../MettapediaFourColor/LocalPortRegionExit.lean).
[The game theorem](../MettapediaFourColor/LocalPortRegionGame.lean)
says that a winning strategy exists exactly when some successful change
is possible in the allowed set. Given a target, choose a boundary edge
it uses and minimize a side inside the remaining change. The difference
is [still legal](../MettapediaFourColor/LocalPortRegionSplit.lean)
because it leads to the same perfect matching. Every move retires at
least one face. Conversely the disjoint moves compose by addition
modulo two and give a single successful change.

The [62-vertex example](../../../tools/fourcolor/micromath/embedded/phase_exit.py)
separates a one-move bound on surviving intersections from the number
of demands met. At its fixed opening even the better partner needs at
least six intersections for a successful minimal side. Larger changes
give two. **Universal selection remains open.** The four-demand proof
uses the width bound two, which need not follow from two missed tests
among five. The game theorem uses a successful target for the forward
direction. Neither argument supplies a matching meeting all demands
on every sphere.

### How many tests can one opening satisfy?

The same two-partner geometry gives a stronger bound when many
openings are available. Choose any list of `n` demands in advance.
Among any set of edges, **at most n(n−1)/2 edges** admit a pair of
partners both of which miss something on the list. At every other
edge, even if someone else chooses the pair, one of the two matchings
meets the entire list.

For each demand take the intersection of all perfect matchings
missing it. Call these the edges forced by the miss. Suppose that
at an opening the first partner misses test A and the second misses
test B. Then A and B are distinct. By the opposite-corner argument,
every matching missing A must contain the opening edge. The same
holds for B. But any edge forced by both misses belongs to both
partners, so it can only be the opening edge.

```text
edges forced by missing A  ----\
                                +---- intersection = the opening edge
edges forced by missing B  ----/
```

[The unordered pair identifies the edge](../MettapediaFourColor/LocalPortRegionIdentify.lean).
Counting the possible pairs proves the bound. There are two uses.

* [All edges](../MettapediaFourColor/LocalPortRegionMany.lean). A cubic
  graph on `v` vertices has `3v/2` openings if partners exist everywhere.
  We can meet any list with `n(n−1) < 3v`. In particular eight tests
  fit as soon as the graph has at least twenty vertices.
* [Short contacts](../MettapediaFourColor/LocalPortRegionContacts.lean).
  A short contact joins a pentagon to a pentagon or a hexagon in the
  dual. There are at least 24 distinct such edges on the sphere under
  the standing assumptions. Thus seven tests leave at least three
  contacts available, since seven tests have only 21 pairs.
  [In the residual problem](../MettapediaFourColor/LocalPortRegionEntries.lean)
  we obtain strict improvement or three such contacts, each with a
  matching meeting all seven tests, its actual partner and the four
  destinations from the two short faces.

**Why 24?** Euler gives `sum(6 − face length) = 12`. Multiply by 35.
Each pentagon now has 35 units. Send seven along every side facing a
face of size at least seven. Keep seven for every other side.

Around a receiving face of size `k`, suppose `r` sides receive a
payment and `t` consecutive pairs both receive one. Then `2r ≤ k+t`
by counting adjacent pairs cyclically. Together with `r ≤ k` this gives

```text
7r = 3r + 2(2r) ≤ 5k + 2t ≤ 35(k−6) + 2t.
```

Each of the `t` pairs puts two pentagons across the third edge at a
vertex. That gives a directed short contact. [The map is injective](../MettapediaFourColor/LocalPortContactDarts.lean)
because it is a composition of dart permutations. Thus each directed
short contact accounts for at most nine of the 420 units left by Euler.
There are at least 47 directed contacts, hence at least 24 edges.

The quantifier matters. The list is fixed before the opening is chosen.
The result allows arbitrarily long lists on larger graphs, but supplies
no bound on how many tests suffice to check every possible odd region.
A newly missed test can depend on the matching just chosen.

### Ten matchings with disjoint failures

On a facial pentagon in the residual problem we can walk through
complete matchings so that **each demand fails at most once in any
ten consecutive matchings**. This gives one matching meeting any nine
specified demands. The order of the quantifiers matters. We do not
know how to meet every demand at once.

Here is the argument. A demand labels the faces so that the sum of
the labels on odd faces is nonzero. A matching misses it if the labels
agree across every matching edge. Mark the one common edge of two
perfect matchings. Suppose deleting the first matching leaves the
marked ends on separate circuits. These are the only odd circuits.

1. **Look at just two circuits.** The jump of a missed label is constant
   along each complementary circuit. Its sum over the odd faces is
   the sum of the two jumps at the marked ends. One jump must be
   nonzero. Any matching missing this same demand must therefore keep
   every matching edge incident to that circuit. Conversely, put a
   bit on one side of the circuit and zero on the other. The matching
   misses this boundary precisely when it keeps all those edges.
   Thus a whole family sharing a failure with the first matching
   shares one of its [two circuit tests](../MettapediaFourColor/LocalPortRegionCommon.lean).
   The two [corner tests](../MettapediaFourColor/LocalPortRegionSites.lean)
   also recognize all possible new marks for it.

2. **Move the mark two positions.** Write the rim as i j k l m. If
   the first matching takes ij and kl, both can serve as marks.
   Keeping that matching, replace its partner at ij with one at kl.
   The new partner cannot take ij. Unless it finishes it must take mi.
   This advances the pair of positions by two, visiting all five
   possibilities before returning. Any missed demand forces both
   possible marks. Two different positions therefore cannot miss
   the same demand, since their forced edges would conflict.

3. **Protect the exterior choice.** Let z be the other end of the
   spoke at m. The circuit through lm separates z from the circuit
   through jk. Paste the new partner only on the latter circuit and
   the three vertices i, l, m. The [splice](../MettapediaFourColor/LocalPortRegionSplice.lean)
   preserves the old partner's choice at z. This uses spherical
   geometry and keeps one actual matching.

4. **Check the first return.** At the outside end of the spoke at i,
   the six successive matching choices have the following form, with
   A and B the two alternatives to taking the spoke.

       time        0  1  2  3  4  5
       spoke at i  A  B  A  *  A  B
       spoke at j  C  *  C  D  C  D

   The star means the spoke itself. Consecutive choices off the
   spoke differ, because the two matchings share only their rim mark.
   The two choices bracketing the star agree by the splice. Hence both
   outside choices reverse. Each old odd circuit contains one of
   those exterior vertices. By step 1 no old failure survives the
   [first lap](../MettapediaFourColor/LocalPortRegionAlternation.lean).

The [walk](../MettapediaFourColor/LocalPortRegionRun.lean) can start
at any position in the residual setting. The argument works from
every time in it, proving the [ten-term bound](../MettapediaFourColor/LocalPortRegionWindow.lean).
There is a second [simultaneous choice](../MettapediaFourColor/LocalPortRegionShield.lean).
Give four arbitrary old perfect matchings and one extra demand.
Each old matching can occupy at most one of the five positions.
At a spare position every test missed by any of the four must be hit.
That position occurs twice in the window, so at least one of the
two also meets the extra demand.

The limit is real. A [replay on 54 vertices](../../../tools/fourcolor/micromath/embedded/phase_pivots.py)
has a legal periodic walk of length ten. Four alternative choices
at three of its steps give a complete colouring. This example rules
out automatic progress on every walk of this kind. The earlier
[ten-step obstruction](../MettapediaFourColor/LocalClockParity.lean)
concerns a more restrictive, deterministic choice of components.
The open question is whether a closed collection of failed states
can withstand **all** the available choices. The classical proof
and its configuration counts are unchanged.

### Two matching changes or four long circuits

Choose an edge ij on a facial pentagon of an internally six-connected
cubic sphere satisfying the [local geometry](../MettapediaFourColor/AugmentSupply.lean)
and having at least thirteen vertices. Take two perfect matchings F
and H whose only common edge is ij. A change replaces a matching
by another that intersects it in exactly one edge. The next change
may use a different edge. A matching is **ready** if a disjoint
perfect matching exists. The remaining edges give the third colour.

[Two changes or four long circuits](../MettapediaFourColor/LocalPortRegionTwo.lean)
gives the following alternative, starting at F. If no ready matching
can be reached in at most two changes, look at the circuits through
i and j after deleting F, and again after deleting H. In each complement
i and j lie on distinct odd circuits. All four circuits, counted with
their matching, must satisfy three restrictions.

* At least **seven** edges leave the circuit's vertex set.
* Its length is at least **nine**.
* Either the matching has a chord joining two circuit vertices,
  or at least **thirteen** edges leave.

Here is a hand argument. Failure in two changes from F implies failure
in one from both F and H. Readiness would follow if i and j were
on the same complementary circuit. When they are apart the partner
pairs all vertices on either marked circuit except the endpoint of
the mark. This gives odd length. Any union of complementary circuits
separating the two ends has odd order. Its boundary is odd by
summing degrees. The same applies when a cut is
[common to every partner](../MettapediaFourColor/LocalPortRegionWall.lean).

**Five exits.** Suppose a union of circuits of the complement of H
separates i from j by fewer than seven edges. Every crossing belongs
to H. Both sides contain cycles, so the boundary has size five and
one side has five vertices by internal connectivity. Write the pentagon
as i j k l m with i on that small side, reversing the walk if necessary.
Then m is inside and k is outside. If l were inside, adjoining j and k
would absorb two exits and add at most two. This would give a
[forbidden cut](../MettapediaFourColor/LocalPortRegionEar.lean)
with at least six vertices on each side.

Thus H takes ml. The only possible second rim edge of F is kl, and
F must take it since otherwise the other arc connects i to j off F.
The exterior neighbours a of i and b of m are on the small side.
The [fifth vertex x](../MettapediaFourColor/LocalPortRegionMeet.lean)
is both the F-mate of a and the next neighbour of b off H.
Triangles and squares would be needed to identify any of these
vertices earlier.

```text
          i ---- j
        / |       \
       a  |        k
       |  |       /
       x  m ---- l
        \ |
          b
```

[Move the mark to kl](../MettapediaFourColor/LocalPortRegionTurnBack.lean)
while retaining the partner choice at b. In the new complement one
can walk k j i m l if im is open. If im is taken, use k j i a x b m l.
The edge ax stays open since F takes it. The edge bx stays open by
the retained choice. This reconnects the new endpoints, so the
[marked-edge criterion](../MettapediaFourColor/LocalPortRegionUndirected.lean)
gives readiness. The other end uses the inverse transfer of the same
exterior choices. Applying this argument in both orders proves the
seven-exit bound.

**Why thirteen?** Consider the circuit through i off F. Label the
two sides of this circuit differently. The labels are constant along
edges away from the circuit. Outside it, the group on j's side sends
at least seven edges to the circuit by the previous argument. Any
nonempty group on the other side contains an entire complementary
circuit and sends at least five. These
[disjoint sets of exits](../MettapediaFourColor/LocalPortRegionGroups.lean)
cost at least twelve, hence thirteen by parity.

With fewer exits and no chord, every matching spoke points to j's
side. There is a unique sector facing the other way at every circuit
vertex. [Transport a second face labelling](../MettapediaFourColor/LocalPortRegionSectors.lean)
along these sectors, using the circuit through i off H for its wall.
The label stays different from that seen at j. Thus the circuit through
j off H misses the circuit through i off F. The
[pentagon exchange](../MettapediaFourColor/LocalCapPentagon.lean)
then succeeds. Finally, a chord consumes two distinct vertices in
addition to the seven exits. This proves the length bound.

`Wall.two_gain` turns a violation of the four restrictions into a
strict improvement of a narrow state. `Wall.four_long` applies to
**every** partner pair on **every** pentagon of a residual state.
The missing step is to force a violation somewhere or find an escape
with all four circuits long. The
[computer checks](../../../tools/fourcolor/micromath/embedded/README.md#the-outer-fork-and-a-three-change-example)
cover the local fork and a separate example between two octagons.
The universal supply problem remains open.

### When the other circuit must come back inside

Keep the same pentagon and shared edge xy. Call the circuit of x off F
the rim A. Call the circuits of x and y off H the near and far circuits.
If neither matching is ready or one change from ready, the near circuit
must use an **inward F edge** from A. Inward means on the side opposite
the edge xy. This holds at both endpoints and with F and H exchanged.

To see why, shade one side of the near circuit. Walk round the inside
of A, starting in the sector at x opposite xy. At each vertex, the
two successive inside sectors either coincide or are separated by an
inward F edge. If the near circuit uses none of these edges, the
[shade stays constant](../MettapediaFourColor/LocalPortRegionFollow.lean).
At x this shade differs from the one at y. The far circuit would
therefore miss A. That gives the protected pentagon exchange above.

Take such an inward edge. It is a chord, or the near circuit
[comes back to a different vertex](../MettapediaFourColor/LocalPortRegionReturn.lean)
of A through the interior. Indeed, delete the edge and follow the
rest of that circuit until it first hits A. Returning to the original
vertex would use a second F edge there. The first interior vertex
lies on a whole spare circuit off F, separated from both marked ends.
As in the count above, this requires at least thirteen edges leaving A.
[The alternative](../MettapediaFourColor/LocalPortRegionCrossed.lean)
uses one actual pair F,H throughout. Failure of any one of the four
tests gives a colouring in at most two changes starting at F.

#### The nine-vertex case supplies a new mark

A pivot here means an H edge along A going directly from near to far.
It [supplies a new partner](../MettapediaFourColor/LocalPortRegionSpareCost.lean)
for H. The mark misses both x and y and the new matching differs from F.

* The far circuit must touch A, by the protected pentagon exchange.
  Its vertices on A have at least two exits along A. Both exits are
  H edges, hence have distinct ends. The same holds for the near circuit.
* If no pivot exists, these four edges must each end on a spare
  circuit off H. Their four spare ends are distinct because H is
  a matching. This proves a pivot exists on a rim of **any length**
  meeting fewer than four spare vertices.
* If A has nine vertices, the required inward edge is a chord. The
  near circuit contains x and both neighbours along A, and also the
  two ends of the chord. Neither end is x. Both cannot be neighbours
  of x since that would make a triangle. Thus the near circuit takes
  at least four positions. The far circuit takes at least two.
  Only three are left for spare vertices.

[Lean proves](../MettapediaFourColor/LocalPortRegionNinePivot.lean)
that on a rim with at most nine vertices we either finish within
two changes or have a pivot. In a residual state it constructs the
two-step walk F to H to a different matching at the new mark.

**How much does the rim tell us?** In two
[computer-checked examples](../../../tools/fourcolor/micromath/embedded/README.md#choosing-on-a-nine-cycle)
the nine positions read `XXXXYYXXX`, with X near and Y far. Number
them 0 through 8 starting at x. The chord joins 2 and 6. The pivots
are 3–4 and 5–6. On the first sphere only 5–6 allows a finish on the
next change. On the second only 3–4 does. Even the exterior path
pairings and their parities agree for each proposed new matching.
On a third sphere neither pivot finishes that quickly. All three
admit longer repairs. This rules out a selector using just the
specified observations for that deadline. Universal selection with
more information, a different opening or longer walks remains open.

### One boundary history for every change

Split a graph into two sets of vertices. Start from a fixed perfect
matching. Each move chooses another perfect matching with exactly
one edge in common with the previous one. To finish, find a disjoint
partner for the last matching. In a cubic graph this colours all the
edges. Use one colour on each of the two matchings and the third
colour on the remaining edges.

Here is what the two sides have to agree on.

1. For each new matching, specify which crossing edges it takes.
2. Give the left side responsibility for all edges touching it,
   including the crossing edges. The right side takes the rest.
   One bit says which side accounts for the unique common edge.
   That side must see exactly one among its own edges, the other
   must see none.
3. Specify the crossing edges of the final disjoint partner.
   Each side checks disjointness on its own edges.

Each side must realize the **whole history** with a single sequence
of local matchings. If the records agree, glue at every time. Each
vertex has precisely the edge selected on its side and the crossing
edges agree. The responsibility rule counts a common edge just once.
Conversely restricting any successful walk supplies both sequences.
[History](../MettapediaFourColor/LocalPortRegionHistory.lean)
proves this for a specified number of moves. [JointWalk](../MettapediaFourColor/LocalPortRegionJointWalk.lean)
proves it for arbitrary finite walks and derives a Tait colouring
and the improvement of a deficient state under the respective graph
hypotheses.

On a finite graph we can omit any one fixed crossing edge from every
mask. Internal edges match two vertices at a time, so each side knows
the parity of its crossing count from its vertex count. The starting
matching guarantees the parities agree. Hence each side recovers
the same missing bit. [Compact](../MettapediaFourColor/LocalPortRegionCompact.lean)
proves that the shorter test is exact. For a known length `n` and
cut size `w > 0`, a record takes `n*w + w - 1` bits. This counts
one record. It bounds neither the number of records to consider
nor the length of a shortest walk.

[Three worked cuts](../../../tools/fourcolor/micromath/embedded/phase_joint_history.py)
show why the accounting bit and the final disjoint partner must
stay together. The existence of a common history somewhere among
the supplied contacts is still open.

### When an exchange on a whole loop clears a hexagon

Keep the mark xy fixed. The two perfect matchings F and H share just
that edge. Their union consists of the isolated mark and alternating
loops. Interchange F and H on any collection of the loops. Every
vertex still has one edge of each matching. The common edge has
not moved.

To keep the new first matching off a specified path, circle each
path edge of F and put a square on each path edge of H. A loop with a
circle must be exchanged. A loop with a square must stay unchanged.
Thus the path can be cleared exactly when **no component has both
signs**. This includes the case where the path wrongly asks for the
mark itself. [Exchange](../MettapediaFourColor/LocalPortRegionExchange.lean)
proves the test for an arbitrary subgraph. If the cleared path joins
x and y, the ready-matching criterion gives a colouring.

On a hexagon take the path x–a–b–c–d–y around the other side. Neither
end edge can be in either matching. At a and d the two matchings
must use different edges, so ab and cd both belong to the union.
Suppose they are on different components. Then bc is outside the
union. On each component put the required edge into the second
matching. This clears the whole path for the first. The proof uses
the actual loop extending into the exterior, however far it goes.

[Detour](../MettapediaFourColor/LocalPortRegionDetour.lean) proves
the exchange. [HexExchange](../MettapediaFourColor/LocalPortRegionHexExchange.lean)
reads the detour from the facial rotation and gives a strict
improvement of a narrow state. Consequently in a residual state,
at **every** marked hexagon and for **every** partner pair there,
all four internal vertices are on a single component. A common
component can still allow other repairs.

In [three examples](../../../tools/fourcolor/micromath/embedded/phase_hex_exchange.py)
the new mark is the chord of a nine-cycle. These tests choose the
pair afresh. They do not transport the previous pair to the chord.
It remains to show that some opening must admit a successful choice.

### Two paths can absorb two odd circuits

Consider a six-cycle in a cubic graph. Label it in cyclic order
`x a b c d y`. Delete x and y, cover the remaining vertices by disjoint
circuits Z and require ab and cd to be present and bc absent.
The two removed vertices are recorded as isolated vertices of Z.

```
    a --- b               a     b
   /       \             /       \
  x         c   ---->   x         c
   \       /             \
    y --- d               y --- d
```

The left drawing shows the six-cycle of the host. Of these six edges
Z uses only ab and cd. Cut both. Insert the path a-x-y-d and the edge
bc. In the right drawing those are the only four edges of the new
circuit cover on the hexagon.

**Exact test before insertion.** Every untouched circuit must be
even. If b and c are ends of the same cut path, count its vertices,
including both ends. That number must also be even. No further test
is needed.

Each cut path has two ends. If b and c belong to different paths,
the insertion closes one circuit from both paths and x and y. If b
and c belong to one path, bc closes it on its own. In either case
only the circuit through x remains to be tested. The graph has even
order since its edges outside the new cover form a perfect matching.
Subtracting the orders of the other circuits proves the last one
even. Alternate two colours on every circuit and use the third on
the matching. Conversely an odd circuit cannot be alternated.

In particular, cutting **different** circuits removes any need for
either to have even order. The order of their union is what counts.
The criterion is exact for extending this particular matching.
Another matching could work even if this one fails.

* [Last component](../MettapediaFourColor/LocalPortRegionLastComponent.lean)
  proves the parity and matching argument.
* [Insertion](../MettapediaFourColor/LocalPortRegionInsert.lean)
  proves the degree equations and pairing of ends.
* [Closing the paths](../MettapediaFourColor/LocalPortRegionJoinCircuits.lean)
  proves the equivalence and derives `Better` for the supplied narrow
  state. The proof uses no favourable initial colouring or choice of
  component phases.

[Finite replays](../../../tools/fourcolor/micromath/embedded/README.md#choosing-the-phases-of-two-paths)
include two 30-vertex spheres differing by one diagonal flip in the
dual. At one contact two odd circuits succeed where all even covers
keep the arms together. At the other, every separated cover fails,
but one long circuit splits successfully. It remains open whether
an appropriate cover or other repair can always be found somewhere
in the residual geometry. Some cubic spheres have no hexagons.

### Geometry supplies the two paths at every hexagon

Use a finite simple connected cubic graph with a bridgeless spherical
rotation, no triangles or squares, more than ten vertices and the
internal six-connectivity hypothesis of the residual theorem. Mark
**any** facial hexagon and any edge yx on it. Write its vertices
in order as x a b c d y.

**Supply theorem.** Delete x and y. There is a cover of the remaining
vertices by disjoint circuits that uses ab and cd and omits bc.
Consequently the preceding two-path test has at least one actual
input at every mark. No initial colouring or pair of matchings is
required.

Here is the counting argument. Write W for the neighbours of x and y
together with b and c. The two neighbourhoods are disjoint, contain
x and y between them and miss b and c. This uses the exclusions of
triangles and squares. Thus W has eight vertices. At most eight edges
leave W. The two marked vertices contribute none, the other four rim
vertices at most one each, and the two extra vertices at most two each.

Suppose the graph outside W has no perfect matching. By
Tutte's matching theorem (Mathlib's `SimpleGraph.tutte`)
some set of s more vertices leaves more than s odd components.
The original order n is even by cubicity, so there are at least
s + 2 odd components. Call the remaining vertex set B. Write k for
the number of **all** its components. Write t(C) for the number of
edges from a set C to its complement in the original graph.

```
|B| = n − 8 − s      k ≥ s + 2
Σ t(C) = t(B) ≤ 8 + 3s ≤ 3k + 2
```

Every component has at least three exits. More precisely it has at
least min(5, |C| + 2) exits by the small-cut bound. Thus none can have
more than five. Internal six-connectivity now gives |C| ≤ 5, since
at least eight vertices lie outside it.

In each component choose vertices J(C) with

```
2 t(J(C)) + 2 t(C) ≥ 3 |C| + 9.
```

For one to three vertices take the whole component. Otherwise choose
a vertex with an exit. It has at most two neighbours inside. For four
vertices add one non-neighbour and for five add two. The chosen set
then has at least six or seven exits respectively. This proves the
inequality in all five cases.

No edges run between components. Sum the inequalities for the union J
of the choices. Substituting the bounds above gives

```
2 t(J) ≥ 3 |B| + 9k − 2 t(B) ≥ 3n − 22.
```

Paint J together with x and y black and all other vertices white.
There is no edge from J to x or y. Adding this pair increases the
cut by four edges, so at most **14 directed edges** have ends of the
same colour. But the marked hexagon contributes four of these along
ab, bc, cd and yx. Euler supplies at least twelve pentagons. Each
needs at least one such directed edge because an odd circuit cannot
alternate. These are disjoint facial incidences even where two faces
share an edge. That requires **at least 16**, a contradiction.

Take the exterior matching just proved to exist. Omit it and bc after
deleting x and y. Every surviving vertex has lost exactly one edge,
so the remaining edges give the required circuit cover.

* [Small cuts](../MettapediaFourColor/LocalPortBarrierWidth.lean),
  [component choices](../MettapediaFourColor/LocalPortBarrierScore.lean),
  [summation](../MettapediaFourColor/LocalPortBarrierPack.lean) and
  [Tutte's obstruction](../MettapediaFourColor/LocalPortBarrierTutte.lean)
  prove the upper bound on same-colour incidences.
* [Pentagons](../MettapediaFourColor/LocalPortBarrierPentagons.lean),
  [the eight vertices](../MettapediaFourColor/LocalPortBarrierHex.lean),
  [their exits](../MettapediaFourColor/LocalPortBarrierBudget.lean) and
  [the contradiction](../MettapediaFourColor/LocalPortBarrierForce.lean)
  prove the matching exists.
* [Omitted edges](../MettapediaFourColor/LocalPortBarrierOmit.lean),
  [the cover](../MettapediaFourColor/LocalPortBarrierFactor.lean),
  [the facial rotation](../MettapediaFourColor/LocalPortBarrierFrame.lean)
  and [the consumer](../MettapediaFourColor/LocalPortBarrierSupply.lean)
  use one matching throughout.

**What could still go wrong?** Without an improvement, every choice
at every such mark leaves an odd untouched circuit or an odd path
return from b to c. The inserted cover would have at least two odd
components. Among the 47 or more directed short contacts supplied by
the incidence count, each then either joins two pentagons or has this
failure on its hexagonal side. The count alone permits all contacts
to be between pentagons. Neither a successful parity choice nor a
universal alternative for those contacts follows from this theorem.

### Opening one circuit and locating every parity failure

Keep the same hexagon. Start with **any** two perfect matchings
meeting only at xy. Their symmetric difference A leaves x and y
isolated and covers the other vertices by even circuits. At a and d
there are just two remaining edges, so A contains ab and cd.
If bc is already absent, only the possible odd b-to-c return from the
two-path test can fail.

Otherwise compare A with any opening B from the preceding construction.
At each changed vertex one edge disappears and one arrives. Indeed the
two covers have the same degrees, and four distinct edges would exceed
the available three. Their disagreement therefore consists of disjoint
alternating circuits. Take just the one through bc. Copy B on that
circuit and A elsewhere. Common edges agree at both ends and the result
C is an opening. Choices on different circuits commute.

Which new loops must we check after inserting x and y? Keep track of
the original matching J containing bc. The insertion restores xy and
bc, and neither ab nor cd belongs to J. Thus **every lost edge of J
is on that single change circuit**. Mark the two ends of each lost
edge. The other edges of J pair vertices within each new loop. As in
the earlier dot test, a loop has even length exactly when it has an
even number of marks. Each odd loop must even have a lost edge to
a different loop, since a perfect matching cannot pair it internally.

[Choice](../MettapediaFourColor/LocalPortBridgeChoice.lean) and
[Cycle](../MettapediaFourColor/LocalPortBridgeCycle.lean) prove the
exchange. [Partner](../MettapediaFourColor/LocalPortBridgePartner.lean),
[Loss](../MettapediaFourColor/LocalPortBridgeLoss.lean) and
[Parity](../MettapediaFourColor/LocalPortBridgeParity.lean) localize
the tests. [Supply](../MettapediaFourColor/LocalPortBridgeSupply.lean)
obtains the alternatives at an actual facial hexagon of a residual
sphere. If the test succeeds, the resulting colouring gives strict
progress. Circuit exchange here concerns two covers. It does not
require or establish an edge-colouring Kempe sequence.

**Why allow a second exchange?** On the first 30-vertex example,
from two of the six even starts the only successful opening differs
on two disjoint circuits. The first change, of length twelve, gives
loops of lengths 8, 9 and 13 after insertion. A further change of
length eight joins them into a single loop of length 30. Preserving
a whole starting matching would miss every success at this mark.
These are [finite program checks](../../../tools/fourcolor/micromath/embedded/phase_bridge.py).
It remains open how to choose simultaneous changes that pass all the
parity tests somewhere in every residual map.

### Two fillings at every short contact

Under the same spherical and connectivity hypotheses we can work
even when there are no hexagons. For a pentagon next to a hexagon
take the hexagon. For two neighbouring pentagons take the outside
octagon of their union, with central edge xy. Call the boundary
vertex set W. In both cases **the graph outside W has a perfect
matching**. Append either set of alternating boundary edges to the
same exterior matching. This supplies two full matchings at each of
at least 47 directed contacts. Contacts can overlap and several can
use the same W.

**Why a matching exists.** Write t for the edge cut size as above.
The preceding Tutte argument with w = |W| even, w ≥ 6 and t(W) ≤ 8
shows that failure would give a set J outside W with

```
2 t(J) ≥ 3n + 18 − 3w − 2 t(W).
```

Indeed the component count is still at least s + 2, the sum of exit
counts is at most 3s + t(W), and at least six vertices are outside
each component. The earlier component estimate applies unchanged.
For the hexagon, w = 6 and t(W) ≤ 6. At most twelve directed edges
have both ends on the same side of J. The pentagons need at least
twelve and the hexagon contributes six more. For the octagon,
w = 8 and t(W) ≤ 6. Add x and y to J. All their neighbours are in W,
so this raises the cut size by four. At most ten directed edges now
have both ends on the same side, again impossible.

**Exactly how the two choices can fail.** Remove a full matching.
The remaining circuits must all be even to alternate the other two
colours. In the hexagon number its six ports in cyclic order. In
the octagon x a b c y d e f use the order **a b c f e d**. In these
coordinates the two fillings connect

```
0–1   2–3   4–5
3–4   5–0   1–2
```

Each column gives opposite connections. An octagon connection through
xy takes three edges. Every other connection takes one. For a fixed
exterior matching **both choices fail exactly when** one of these
events occurs.

* An odd circuit misses the entire boundary.
* In one column each connection closes an odd circuit using only
  that connection and its outside return path.

For the forward implication remove the first possibility. Each
failed filling has at least two odd circuits since the total order is
even. Only three connections are available, so some odd circuit uses
just one. Choose one such return in each filling. If their connections
belonged to different columns they would share a port. At least one
would be a single edge. Going around its circuit the other way gives
a path that survives the other filling. The second circuit would
therefore also reach the far end of that edge and use a second
connection, a contradiction. Conversely the stated odd circuits
prevent alternation in both fillings.

Lean proves [the criterion](../MettapediaFourColor/LocalPortBarrierCriterion.lean)
and [the geometric alternative](../MettapediaFourColor/LocalPortBarrierContacts.lean).
A successful choice yields strict progress for a narrow state.
The remaining problem is to avoid both events at once for **some**
matching at **some** supplied contact, or to obtain progress another
way. A failure at a fixed matching cannot settle this. In
[four explicit examples](../../../tools/fourcolor/micromath/embedded/phase_opposite.py)
a single exterior alternating cycle changes the answer.

### An exact distance from a bad start

A matching can be easy to **choose** and expensive to **reach**.
Keep one octagon fixed. A state is a perfect matching of the graph
outside it. In one move the changed edges form a single alternating
circuit of arbitrary length. A finish extends the final
state to a perfect matching of the whole graph with a second, disjoint
perfect matching. In a cubic graph this colours all edges.

**Theorem.** For every positive n there is a graph on 36n + 8
vertices and a starting exterior matching whose minimum distance to
a finish is exactly n. Both boundary choices work after n moves.
The lower bound allows arbitrary intermediate exterior matchings,
including moves which undo earlier ones. It also allows **any** full
extension at the end. The bound concerns this prescribed
start and a fixed hole. Choosing a good start directly costs zero
moves. General Kempe moves are a different operation.

**Drawing the family.** Take two rings of length r = 9n + 2, with
vertices uᵢ and vᵢ, and a distinct pole at each end. Cap each ring
by joining it to its pole. Triangulate the band with triangles
Aᵢ = (uᵢ,uᵢ₊₁,vᵢ) and Bᵢ = (uᵢ,vᵢ₋₁,vᵢ), reading indices modulo r.
Write Pᵢ for the upper cap triangle on uᵢ,uᵢ₊₁, and Qᵢ for the lower
one on vᵢ₋₁,vᵢ. Across each shared side join its two triangles.
The pentagons around u₀ and v₀ have outside octagon

```
A₀  P₀  Pᵣ₋₁  Aᵣ₋₁  B₀  Q₀  Q₁  B₁
```

with central edge A₀B₀. Reading the remaining triangles gives
9n columns (Pᵢ,Aᵢ,Bᵢ₊₁,Qᵢ₊₁), i = 1 through 9n. Each column
is a path P-A-B-Q. Across a seam the three edges are P-P, B-A
and Q-Q. The first column attaches to octagon positions 1, 7, 6
at P, A, Q and the last to 2, 3, 5 at P, B, Q, numbering from zero.

**A good choice by inspection.** Divide the strip into blocks of
nine columns. In each block number vertices from 0 to 35 down
successive columns. Three circuits partition its vertices.

```
 0  1  2  3  7  6  5  4
 8 12 13 14 17 16 20 24 25 26 27 23 22 21 18 19 15 11 10  9
28 29 30 31 35 34 33 32
```

Take consecutive pairs in each row. Shifting each row by one gives
a disjoint second matching. Do the same on the octagon. Give all
remaining edges the third colour. To obtain the difficult start
exchange the first matching on the circuit 8 9 10 13 14 17 16 12 in
every block. Reversing this once per block gives the upper bound.

**Why n moves are necessary.** The start leaves the pentagon
16 17 18 21 20 untouched by the matching. Its five vertices have
partners outside the pentagon. If these partners persist, a disjoint
second matching must pair all five vertices among themselves.

Now look at two consecutive columns matched vertically by P-A and
B-Q. A change crossing the cut just before one column has to enter
at least twice. The old matching closes the entire prefix and the
new one cannot leave just one prefix vertex unpaired inside.
Entry is possible at P, A and Q. If the change misses Q it must
enter at P and A. Those two are old partners, so the prefix enlarged
by that pair is closed under both matchings. The change cannot
continue. Thus passage requires the Q-Q edge. Two consecutive columns
would require the shared Q to take two different new partners.

Count two overlapping zones per block. One consists of the five
central columns and the two on their left, the other of the same
centre and the two on their right. Each intact zone has its own
pair of vertical columns. A connected change cannot disturb three
intact zones because the middle pair would separate the other two.
The intact boundary of a zone can be lost even if its centre stays
unchanged. Counting both zones handles that possibility. To finish,
all 2n zones must differ from the start. At most two are lost per move.

Lean proves the [arbitrary-length lower bound](../MettapediaFourColor/LocalPortBridgeObstruction.lean),
[explicit route](../MettapediaFourColor/LocalPortBridgeRoute.lean),
[distance and colouring consumer](../MettapediaFourColor/LocalPortBridgeDistance.lean)
and [unconditional distance for the explicit adjacency](../MettapediaFourColor/LocalPortBridgeExample.lean).
The spherical identification above is a hand argument. The
[graph replay](../../../tools/fourcolor/micromath/embedded/phase_block.py)
checks three instances against the triangle construction. Micromath
checks the local crossing rule. The existence of a suitable layout
or an alternative operation in **every** residual map remains open.

### One circuit through the entire boundary

Choose a facial hexagon. If there are no hexagons, choose two
pentagons sharing an edge and take their outer octagon. Such a choice
always exists by the short-face count. For **every** permitted choice
there is a perfect matching whose complement has all the chosen
vertices on a single circuit. The circuit can leave the boundary.
This holds for the cubic spheres of `ResidualGain` with internal
six-connectivity, `Geometry` and at least twenty vertices. It needs
neither a colouring nor even a starting pair of matchings.

Here is the argument for
[`window` and `Window.supply`](../MettapediaFourColor/LocalPortBarrierWindow.lean).
Write W for the rim. It has six edges going out, called spokes. Indeed
both shores have at least six vertices, so at least six edges cross,
and the visible rim edges and possible chord leave room for just six.
The six outside tips are distinct. Adding a repeated tip to W would
give a cut of at most five edges with both shores still large.

**Choose partners.** Set T aside by removing W and all six tips
from the vertex set. For each tip z, contract W and the five *other*
tips into one vertex. This contracts an odd set P. The resulting
even graph has a perfect matching, by the cut argument below.
Restore the one matching edge at the contracted vertex. If that
edge runs from W to z, the rest matches T. Otherwise the lifted
matching matches T together with z and one other tip, leaving the
rest of P unused. This includes the case of an edge between tips.

**Use exchange.** Suppose T alone cannot be matched. Call a pair
allowed if it can be matched together with T. Every tip belongs to
some allowed pair. Put the tips in a line, following the hexagon,
or in the order a,b,c,f,e,d for octagon x,a,b,c,y,d,e,f with chord xy.
Some consecutive pair must be allowed. Start with a pair i,j at
the left end and assume i+1 < j. Take a pair at i+1. If this gives
i or j we are done or can advance. Otherwise superpose the two
matchings. A path from i+1 ends at i or j, since a path to its own
partner would allow removal of that pair and match T alone. Exchange
along a whole path to obtain a pair joining i+1 to i or j. Repeating
towards j proves the claim. [The line argument](../MettapediaFourColor/LocalPortBarrierLine.lean)
works for any finite length.

**Close the rim.** If T is matched, add all spokes and the chord
when present. Otherwise take the matching for the consecutive pair,
the four unused spokes, the rim edge between the two bases and the
chord when present. The exception is c,f on the octagon. Use cy and
fx in place of that rim edge and chord. The complementary path then
runs c,b,a,x,y,d,e,f. In all cases a connected part of the complementary
two-factor visits W. [The finite checks](../MettapediaFourColor/LocalPortBarrierPlans.lean)
just list the mates and distances to a root for these two rims.

**Why contraction works.** Write d(U) for the number of edges leaving
U. Each added tip increases the cut by at most one, so d(P) ≤ 11.
If Tutte's condition fails, deleting s vertices leaves at least s+2
odd components by parity. If the contracted vertex survives, at least
s+1 components miss it. Each needs at least three exits to the s
vertices, an impossibility. Thus the deleted set consists of the
contracted vertex and, renaming the count, s ordinary vertices.
The remaining components number at least s+3. Their exits total
at most 3s+11. Each has at least three exits, hence at most five,
so each has at most five vertices by internal six-connectivity.

In each component C choose B inside it with
`3|C| + 9 ≤ 2d(B) + 2d(C)`. Through size three take the whole
component. For sizes four and five take a vertex with an exit
and respectively one or two of its non-neighbours in C. The cut
of B has size at least six or seven respectively, and d(C) ≥ 5.
Summing, with U the union of the chosen sets, gives

```
3|V| + 27 ≤ 2d(U) + 3|P| + 2d(P).
```

Choose A in W avoiding the base of z. There are no edges between A
and U. Cut the graph into A ∪ U and its complement. The number of
directed edges staying on one side is at most
`3|P| + 2d(P) − 27 − 2d(A)`. Each pentagonal face needs at least
one such dart. Euler gives at least twelve. On a hexagon take three
alternate vertices avoiding the base, giving d(A) = 9 and an upper
bound of ten. On the octagon number the vertices 0 through 7 from x.
For the six possible omitted tips in line order the sets of indices
02357, 1357, 12467, 02356, 1357, 13467 give d(A) ≥ 11, hence an
upper bound of twelve. A face longer than six forces at least
thirteen pentagons. Otherwise all faces are pentagons. The third
faces at x and y then join the tips at a,f and at c,d respectively.
One of those edges survives among the five included tips, lowering
d(P) to at most nine. This too gives a contradiction.

**What remains.** For a matching obtained here the only possible
obstruction is an odd circuit disjoint from W. If all such circuits
are even, the circuit through W is even as well, since the total order
is even. Alternating the other two colours gives a complete Tait
colouring. [`Around.clear`, `Around.gain` and `remote_alternative`](../MettapediaFourColor/LocalPortBarrierWindow.lean)
give the exact test and the improvement for any narrow state.
The proof guarantees the common circuit. It does not yet select
a matching with all the remote circuits even. The same hexagon
can admit both outcomes.

### Four exposed pairs from one opening

Number the spokes of a hexagon cyclically from 0 to 5. Start from
a single zero on any rim edge and integrate on the sphere. Work with
one Kempe class of the dual with the centre isolated. If any rim
colouring omits a colour, put it at the centre. Otherwise **two
opposite sides of the hexagon of spoke positions give four choices**.
Choose one end of each side. Some field reachable from this start
has one common colour on the two chosen spokes and a different common
colour on the other four. Each choice gets its own entire field.
The opening may move along the rim.

**Why four?** Write the colours as two bits. Record the six
successive differences, naming the three nonzero values 1, 2 and 3
in order of appearance. Successive partial sums recover the corners
up to translation. Retain the words summing to zero that use all
four corner colours. The multiplicities of these words among the
named colourings of our class have the following form.

```
111212  112112  112121  112233  112323
  a      a+b      b       d       d
121112  121121  121211  121222  121233
  b      b+c      c       a       d
121323  121332  122122  122212  122313
 b+c      e      a+c      c       e
122331  123132  123213  123231  123312
  e      a+c     a+b      e       d

a+b+c = d+e,    size of the class = 10(a+b+c).
```

Here is a way to check the arithmetic by hand. Split the four
colours into two pairs. For each choice of four change positions,
take those colourings whose pair changes exactly there. Test the
four corners just before the changes, in order. Score +1 for equality
and −1 for inequality on each opposite pair of test corners, then
multiply the scores. The sum is zero. Indeed, one opposite pair is
disconnected in its two-colour subgraph by planarity. Choose the
first disconnected pair, and swap the colours on the component of
its first corner. Connectivity is unchanged and the score reverses.
Use the same test at corners 0123 when the pair changes six times.

Sum over the three splits. For example, changes 0123 require the
last two differences to be alike and the first four different from
that value. The surviving words are 112233 and 121233. Their signs
are opposite, so their frequencies coincide. The
[other fifteen rows](../MettapediaFourColor/LocalPortSixProbes.lean)
give the [displayed distribution](../MettapediaFourColor/LocalPortSixProfile.lean)
by elimination. Lean checks the finite identities after fixing the
first two corner colours, then proves the integer equations for a
class of arbitrary size.

Take the largest of a, b and c. For a the sides are 50 and 23,
for b they are 12 and 45, and for c they are 01 and 34.
Each of the four entries occurs at least once per thirty class
members. For example, for a the four multiplicities are a+b, a,
a and a+c. [The class argument](../MettapediaFourColor/LocalPortSixClass.lean)
and [transport to actual fields](../MettapediaFourColor/LocalPortSixField.lean)
retain a whole route for every entry.

**An exchange with a different choice of inputs.** Keep the
matching in the colour of the four spokes, omitting all rim edges.
It covers every vertex except the two chosen bases. Any complementary
circuit missing the rim is even, since another colour pairs it.
Call such an exposed pair clean. A clean adjacent pair can be
[closed with one edge](../MettapediaFourColor/LocalPortSixJoin.lean).
The other five rim edges still connect all six positions.

The four choices supply two opposite middle positions whose two
neighbours form a clean pair. Suppose another clean pair exposes
one of those middle positions and some fourth position. In the
symmetric difference start at the fourth position. Switch its entire
path. If it ends in the middle, there are no gaps left. If it ends
at a neighbour, that neighbour and the middle are the new gaps.
Thus the [path exchange](../MettapediaFourColor/LocalPortSixSwitch.lean)
always gives a matching that can be completed. The only possible
obstruction to colouring by this matching is a remote odd circuit.
Every such circuit uses a discarded edge of each input, one on the
path and one off it. Otherwise it would already have been a remote
odd circuit for one input. These are the
[mixed circuit test](../MettapediaFourColor/LocalPortSixMixed.lean)
and its [geometric consumer](../MettapediaFourColor/LocalPortSixSelection.lean).

**Scope.** The two exposed pairs used in the path exchange need
not belong to the same four choices. The
[36-vertex replay](../../../tools/fourcolor/micromath/embedded/phase_rectangle.py)
shows why this matters. Even arbitrary component mixing between
disjoint entries within any one rectangle fails there. The second
selection rule succeeds. The open implication is that some supplied
position has a second input and an exchange avoiding the mixed odd
circuit, or that another operation succeeds. If there are no
hexagons the double-pentagon alternative still needs its own
parity argument.

### When two pentagons touch the same hexagon

An exposed pair records two gaps. It forgets *which matching of
the exterior* let us make those gaps. Here is an instance where
we can prove both sharing and a limit on sharing.

Work in a graph-backed vertex-minimal Tait counterexample. Suppose
a hexagon sees pentagons at consecutive **dual** positions 0 and 1.
Count all proper colourings with the centre isolated. Write Oᵢ
for the count in which neighbour i has a unique colour on the rim.
The pentagon and triangle identities give

    O₀ = O₁ = T,     O₂ + O₅ = 3T.

The [six-position distribution](../MettapediaFourColor/LocalPortSixSlack.lean)
above gives an exact identity

    3(O₀ + O₁) − 2(O₂ + O₅) = 21b.

Thus b vanishes. The two words 112121 and 121112 are absent.
Substitution gives d = c, e = a, O₃ = 6c and O₄ = 6a.
Both counts are positive because an opening exists on every
edge. Hence [both remaining rectangles occur](../MettapediaFourColor/LocalPortSixFives.lean).
Here we used all exterior colourings. Membership in one common
Kempe class is not required.

**What stays fixed?** Use the [primal order](../MettapediaFourColor/LocalPortSixRead.lean)
in which corner i sees dual neighbour −i. The spoke corresponding
to dual change i is at −i−1. In this order the two rectangles are

    exterior matching B     {5,0} × {2,3}
    exterior matching C     {1,2} × {4,5}

Each row uses *one* perfect matching outside the six bases. For every
pair in its row, that matching avoids a complete witness exposing
exactly those two gaps. The rows have seven distinct pairs in all.
The common pair is {2,5}. It can have different witnesses in the
two rows.

Here is the [path argument](../MettapediaFourColor/LocalPortSixRoutes.lean).
Start with gaps 0 and 2. On the spokes one colour occurs four
times, another twice and one is absent. Hold the absent colour's
exterior matching B fixed. The first two colours give alternating
paths between the six bases, plus possible cycles. If 0 reaches 2,
switch the path and fill all gaps. Otherwise let 0 reach k and 2
reach l. By switching neither path, either path or both we get

    {0,2}     {k,2}     {0,l}     {k,l}.

B still pairs every remote circuit, making it even. Adjacent gaps
finish by adding the edge between them. To avoid a finish the first
two single switches require k in {4,5} and l in {3,4}. The endpoints
are distinct. Switching both rules out neighbouring endpoints, so
**k = 5 and l = 3**. Start at 2 and 4 for the second row.

**Why two different matchings?** If the same exterior matching
worked for {0,2} and {1,5}, switch along the disagreement path
from 5. This leaves either no gap or two adjacent gaps. The
retained matching still pairs every remote circuit. That gives
a colouring, a contradiction. Thus [B and C must differ](../MettapediaFourColor/LocalPortSixBoxes.lean).
More generally there are [four forced positions](../MettapediaFourColor/LocalPortSixForced.lean)
at this contact. For each, the neighbours of the middle position
and the diameter through it are available. Every such exchange
would have to create a mixed odd circuit in a counterexample.

**Scope and computational steps.** The count uses the earlier finite
word identities and Lean checks the six-position arithmetic. The
path argument can be checked directly from the four displayed pairs.
The [Micromath replay](../../../tools/fourcolor/micromath/embedded/phase_returns_law.py)
checks the endpoint implications. A [separate graph test](../../../tools/fourcolor/micromath/embedded/phase_returns.py)
shows that a successful exchange may require an exterior edge
outside the union of both initial exterior matchings. The open
selection problem is to avoid all remote odd circuits somewhere,
allowing this exterior matching to change. These results place
conditions on a hypothetical contact. They do not prove that
every map has this contact or eliminate a classical certificate.
### Two different interiors behind the same six colours

Consider two pentagonal faces sharing an edge. In the dual, erase
their two centres. Starting at an end of their common edge, read
the six surrounding colours in order. To [restore both centres](../MettapediaFourColor/LocalPortChamberFill.lean),
choose a colour absent from positions 0123 and one absent from
3450. They must be **different**. The equivalence keeps the whole
exterior fixed. It uses the actual [order of the spokes](../MettapediaFourColor/LocalPortChamberFrame.lean)
in the spherical rotation.

Suppose that every colouring reachable from a given exterior by
vertex Kempe exchanges fails this test. Count colourings in this
class by boundary word up to relabelling. The same sixteen
four-point probes used at a hexagon give [linear equations](../MettapediaFourColor/LocalPortChamberBalance.lean)
on the eighteen possible failing words. [Solving them](../MettapediaFourColor/LocalPortChamberProfile.lean)
leaves two parameters, one the count of 010123. This count is zero.
Indeed, in a word ABABCD the AC chain from 0 to 4 and the BD chain
from 3 to 5 would cross. If the first is absent, switch AC at 0 and
fill with D,A. If the second is absent, switch BD at 3 and fill with
C,B. Consequently [sixteen types survive](../MettapediaFourColor/LocalPortChamberCross.lean).
The words 012312 and 012321 each occur twice as often as any of
the other fourteen. All occur.

In particular, read the six differences between consecutive colours
using bitwise XOR. There are [seven choices](../MettapediaFourColor/LocalPortChamberCells.lean)
for a minority pair of equal differences with a second value on
the other four spokes. Use 04 and 24. By [renaming colours](../MettapediaFourColor/LocalPortChamberNames.lean)
these give 012123 and 030123. Start at spoke 0 in the first case
and 2 in the second. Follow the return for difference 2. In each
case toggle 2 on the interval strictly after the smaller endpoint
through the larger endpoint. Both starts give the same three rows.

| Return | Word | Possible ordered centre colours |
| --- | --- | --- |
| 1 | 032123 | none |
| 3 | 030323 | 2,1 |
| 5 | 030301 | 1,2 |

Only [return 1](../MettapediaFourColor/LocalPortChamberReturn.lean) can
persist. The two resulting colourings agree on all six corners.
But one contains a chain joining 0 to 2 on the even colours and
the other contains a chain joining 1 to 3 on the odd colours.
Their endpoints alternate. The chains [meet strictly inside](../MettapediaFourColor/LocalPortChamberConflict.lean)
the exterior disk at a vertex where the two colourings have
different parity. Repeated exchanges with difference 2 alone
cannot take one to the other.

In the spherical residual problem with no hexagonal faces,
[Chamber.many](../MettapediaFourColor/LocalPortChamberNative.lean)
gives an improvement or at least 47 directed contacts with this
property. For each initial single-edge matching overlap at such
a contact the two witnesses belong to the same reachable class.
The contacts may overlap. The finite word checks and the linear
elimination are kernel checked. [Micromath](../../../tools/fourcolor/micromath/embedded/phase_chamber_law.py)
checks the displayed switch and filling law. It remains to turn the
forced interior disagreement into an improvement at some contact.

### Let the second bit change everywhere

Keep the same six corners. Write each of the four colours as a
pair of bits. Fix the low bit on the whole exterior, alternating
0,1,0,1,0,1 at the corners. The low bit is **viable** exactly when
the edges joining equal low bits [form a bipartite graph](../MettapediaFourColor/LocalPortChamberLayer.lean).
A two-colouring of this graph supplies the high bit.

Say that a pair of like-bit corners is forced apart if every
high-bit assignment gives them different colours. This happens
exactly when an odd path joins them in their layer. Disconnected
components can be reversed independently.

There are [two ways to fill](../MettapediaFourColor/LocalPortChamberSides.lean).
The first centre sees corners 0,1,2,3 and the second sees 3,4,5,0.
Both see 0 and 3. Thus the only possible centre colours are the
other two colours, one even and one odd.

| First centre | Second centre | Equal colours required |
| --- | --- | --- |
| even | odd | 0 with 2, and 3 with 5 |
| odd | even | 0 with 4, and 1 with 3 |

Each row asks for one equality **in each layer**, so the two
choices can be made together. If both rows fail, the obstructions
must belong to the same layer. Paths forcing 02 and 13 apart
would cross. So would paths forcing 04 and 35 apart. This leaves
only a left obstruction (02 and 04) or a right one (13 and 35).

Suppose the two centres can never be restored, even allowing a
new exterior colouring. The two returns above [supply both kinds](../MettapediaFourColor/LocalPortChamberOpposite.lean).
Choose opposite assignments differing at the [fewest low bits](../MettapediaFourColor/LocalPortChamberTight.lean).
Change any nonempty proper subset of those differing sites.
If the result were viable it would either permit filling or give
an obstruction closer to the opposite one. Thus it has a
[monochromatic odd closed walk](../MettapediaFourColor/LocalPortChamberOdd.lean)
in the low bit. Every such walk must use both a changed site and
a still unchanged site. Their intended changes have opposite signs.

At the crossing, a vertex x changes from 0 to 1. If no neighbour
changes from 1 to 0, consecutive neighbours must alternate bits.
Indeed, two consecutive zeros would give a monochromatic triangle
before the change and two consecutive ones would do so after it.
The [rotation argument](../MettapediaFourColor/LocalPortChamberEven.lean)
shows that x is an interior face of even size in the cubic map.
Without hexagons this means size at least eight. Otherwise an edge
at x has opposite changes. Trying either change alone produces
an odd walk through the attempted site.

[Layer.many](../MettapediaFourColor/LocalPortChamberBlock.lean)
gives an improvement or at least 47 directed contacts carrying
this alternative in the no-hexagon residual problem. The
minimization uses **all** viable assignments. It does not assert
that the minimizing assignments lie in one Kempe class.

**Where to change the map.** A [52-vertex replay](../../../tools/fourcolor/micromath/embedded/phase_layer_pivot.py)
has two witnesses differing by a single Kempe exchange on vertices
2 and 5 of the dual. Even allowing every renaming of one palette,
no pointwise mixture permits filling. Each single low-bit change
in the interior fails even with every high bit free. Changing
the pair 1,2 or 5,9 from the first witness works. Both choices
reach beyond the original disagreement. This finite graph test
uses Python. [Micromath](../../../tools/fourcolor/micromath/embedded/phase_layer_fill.py)
checks the table with the actual ordered centre colours. The
open step is to supply an escape from the opposite obstructions
somewhere on every residual sphere.

### Turning the exchange through a pentagon

Here is a situation where we can break both obstructions. Call a
change from 0 to 1 *forward*. Take a left-blocked assignment b
and a right-blocked assignment c. Suppose just one vertex x moves
forward. Any number may move backwards. Suppose x is a heptagon,
a neighbour y moves back, and the third face k at either endpoint
of the shared edge is a pentagon off the six boundary positions.

**Conclusion.** The opening can be filled. We may change just
x and k in one of the two low-bit assignments, allowing the high
bit to change throughout the exterior. The proof uses all viable
assignments. It gives no bound on Kempe switches from a fixed start.

**Count the paths.** The even triple 0,2,4 is connected in b and
pairwise separated in c. Indeed, the connected odd triple 3,5,1
in c separates the even positions by the disk cut property.
The [cut argument](../MettapediaFourColor/LocalPortBendTriples.lean)
also works with the roles interchanged. Follow the three even
terminals towards each other in b. Until they reach x the paths
also exist in c. Hence they must approach x at three different
unchanged neighbours. The odd triple in c needs three more.
This [count](../MettapediaFourColor/LocalPortBendCount.lean) rules
out a pentagon as the only forward change and leaves precisely
one changing neighbour at the heptagon. For a nearest pair we can
[discard all remote changes](../MettapediaFourColor/LocalPortBendLocalize.lean)
by aligning the three incoming components. Thus there were none.

**Turn at the common edge.** Interchanging the roles of the
assignments and the bits if necessary, take k to have bit 1. Read
the two actual [face rotations](../MettapediaFourColor/LocalPortBendSupply.lean).

```text
around x     y   k   s   u   m   o   w
in b         1   1   0   1   0   1   0
in c         0   1   0   1   0   1   0

around k     x   y   t   l   s
in c         1   0   0   1   0
```

Consecutive unchanged neighbours of x must alternate, since
a triangle of one bit cannot be two-coloured. The triangle k,y,t
in b forces t to be zero. In c the sites s,m,w are in separate
zero components and t reaches w by y. Thus s and t are separate,
which forces l to be one. In b the sites k,u,o are in separate
one components, and y reaches k.

[Flip components](../MettapediaFourColor/LocalPortBendSync.lean)
in c to make the colours at s and t equal, and in b to make those
at y,u,o equal. Use c on the surviving zeros and b on the surviving
ones. Give x the old colour of k in b. Give k the other zero colour
from the one at s and t. These assignments respect every edge,
including all edges outside the two wheels.

**Why the centres can now be filled.** Relative to c the new
zero layer gains k and loses vertices. Three separated terminals
cannot all join through its two zero neighbours. For the other
triple compare high bits along the three common paths ending at
k,u,o. The difference is constant along each path. The three
ends shared one colour in c, since they all saw x in that layer.
In the aligned b colouring just k differs. Hence just one of the
three paths carries a different phase to the boundary. The root
cannot still differ from both leaves. [Neither obstruction survives](../MettapediaFourColor/LocalPortBendEscape.lean),
so the alternating-boundary criterion supplies a complete lift.

[Bend.gain and Bend.many](../MettapediaFourColor/LocalPortBendNative.lean)
give strict improvement in the first case and the following
necessary condition for failure on a residual sphere without
hexagons. At least 47 directed contacts each admit a nearest
pair with at least two forward changes, a crossing of size at
least eight, or a heptagon exchange with no off-boundary pentagon
at either endpoint. Excluding all these possibilities remains open.
These contacts may overlap. The classical coverage and certificate
counts are unchanged.

### Why the pentagon needs no location test

Now suppose the two assignments differ just at the adjacent
vertices x and y, with x a heptagon. This is the exchange obtained
in the nearest-pair argument above. A boundary pentagon might seem
to be an exception. In fact **it cannot be a flank of this exchange**.

Call the shared boundary positions 0 and 3 the roots of their
respective triples. Look at one triple, say 0,2,4. The six stable
neighbours of x alternate, so one common neighbour w of x and y
has the bit of this triple. In the first assignment every terminal
of this triple touching x has the colour of w. Both see x and
have only two colours available between them and x.

What if a terminal touches y? In the second assignment this
connects it to w through y in its own layer. One terminal reaches
w along a path common to the two assignments, by the three-path
count. As all three terminals are now separate, this must be the
very same terminal. It has the colour of w in the second assignment.
The parity of the common path transfers that equality back to the
first. Hence [the root and a leaf cannot both touch the pair](../MettapediaFourColor/LocalPortBendTouch.lean).
Their colours were forced apart. Reverse the exchange for the
other triple.

A pentagonal flank on the boundary needs four surviving neighbours,
namely x, y and the preceding and following corners. It cannot
be a root, since deleting the two centres costs a root two edges.
At a non-root it loses one edge. The [rotation of its five edges](../MettapediaFourColor/LocalPortBendIncident.lean)
puts x and y in the two places away from the deleted edge. Each
adjacent corner then touches x or y by triangular incidence. But
these corners are a root and a leaf of the other triple, a
[contradiction](../MettapediaFourColor/LocalPortBendBoundary.lean).

Thus [Bend.progress](../MettapediaFourColor/LocalPortBendBoth.lean)
uses the interior repair whenever either flank is a pentagon.
[Bend.supply_survivors](../MettapediaFourColor/LocalPortBendSurvivors.lean)
strengthens the last alternative at the 47 directed contacts.
The two flanks have opposite bits, each has size at least seven,
and in neither triple can both the root and a leaf touch the
exchange. The alternatives with multiple forward changes or
a crossing of size at least eight remain open.

There is a useful distinction here. On a less constrained disk,
a boundary leaf adjacent to x and y with all its remaining
neighbours on the rim [can itself be changed](../MettapediaFourColor/LocalPortBendPeripheral.lean).
Align the separated triple in the second assignment. In the
first, align the other three arms, then reverse the component at
the leaf. Give x the old leaf colour after alignment and give
the leaf the partner of the aligned triple. This [example with
one quadrilateral](../../../tools/fourcolor/micromath/embedded/phase_layer_disk.py)
realizes that law. The spherical theorem does not count this as an
additional occurrence.

### How far can a change propagate?

The nearest opposite partitions have a useful feature even when
both directions change at many sites. Take **any** two proper
colourings p,q lifting the partitions b,c. Draw an arrow from i
to j if they are adjacent and q(i) equals p(j). Taking q at i
then requires taking q at j. Conversely these are all the rules
for taking q on a set and p elsewhere.

Every site changing its low bit has a [directed path to every
other such site](../MettapediaFourColor/LocalPortSeamRequire.lean).
Otherwise take q on just the sites reachable from the first site.
This gives a proper colouring whose low bit is strictly between
the two chosen ones, contradicting minimal distance.

Call an edge *common* if its two ends have equal low bits in b
and also equal low bits in c. We can make p and q agree at all
six terminals. The three odd terminals are separate in b, so
reverse their components there as necessary. Do the same for
the even terminals in c. [Agreement propagates](../MettapediaFourColor/LocalPortSeamAlign.lean)
along every common edge. No arrow can even touch an agreement.
Thus the changing sites stay [connected after removing all the
common components meeting the terminals](../MettapediaFourColor/LocalPortSeamInward.lean).

**A bound from two different disks.** Suppose x is the only
forward change, from 0 to 1. Its degree is n. Call a reverse
change distant if it is not adjacent to x.

| n | Adjacent reverse changes if none are distant | If any are distant |
| --- | --- | --- |
| 7 | at most one | impossible |
| 8 | at most two | one distant, none adjacent |
| 9 | at most three | one distant, one adjacent |

Here is the argument for the last column.

1. Take a distant reverse change y. On an arrow path from x to y,
   after the last departure from x and until y, only unchanged
   vertices of bit 1 occur. Indeed an arrow takes the arriving
   bit at its tail to the original bit at its head. After a reverse
   change it would take another forward change to get back to 1.
   Only x can do that. The interior sites have p different from q.
2. Now reverse every high bit in p. The same argument supplies
   a path whose interior sites have the original p **equal** to q.
   These two paths therefore start through [distinct common
   components](../MettapediaFourColor/LocalPortSeamCable.lean).
   Exchanging the two fields gives two more paths in bit 0.
3. In the first disk, the six terminals already require three
   stable neighbours of each bit lying in three separate components
   of the field where that triple is disconnected. For bit 1 this
   field is b. The two paths just found join two bit-1 neighbours
   in b through y, so there must be a fourth. Likewise for bit 0.
   The eight stable neighbours exhaust an octagon. With nine
   neighbours at least one must change, since otherwise the
   neighbours would alternate all the way around an odd cycle.
4. Four neighbours in at least three components allow [only one
   pair in the same component](../MettapediaFourColor/LocalPortSeamRoom.lean).
   Hence every distant change uses the same four positions,
   two per bit. Each of the four common components meets the wheel
   only at its [designated position](../MettapediaFourColor/LocalPortSeamPin.lean).
5. In the second disk, delete just x. Read the four positions
   in cyclic order. If there were two distant changes, use the
   first to join positions one and three, and the second to join
   two and four. The paths use disjoint common components, so they
   cannot meet. This [contradicts the disk cut](../MettapediaFourColor/LocalPortSeamCross.lean).

[Seam.on_sphere](../MettapediaFourColor/LocalPortSeamSphere.lean)
constructs both disks in the original map.
[Seam.many](../MettapediaFourColor/LocalPortSeamNative.lean)
carries the restrictions into the 47-contact alternative.
A [small example](../../../tools/fourcolor/micromath/embedded/phase_layer_remote.py)
realizes one distant change. Its triangulation has vertices of
degree four. It tests the disk argument only. Finding a successful
recolouring in the residual cases, including arbitrarily many
forward changes, is still open.

### Let the two pieces share the corners

Open two adjacent pentagons as above. There is a sufficient condition
for restoring them which mentions no colouring of the original map.
Cover the exterior by **two induced bipartite graphs**. Require both
graphs to include corners 0 and 3. Corners 2 and 4 belong only to
the first graph, and 1 and 5 only to the second. Interior vertices
can belong to both. The [Lean formulation](../MettapediaFourColor/LocalPortOverlapJoint.lean)
uses two partitions. This is equivalent since the complement of
either piece lies in the other, so is bipartite too.

**Why it works.** Give the first piece the even palette and its
complement the odd palette. The six bits read 010001. Try to make
0 and 2 agree.

* If that fails, an odd path joins 0 to 2 in the first piece.
  The two odd-palette vertices 1 and 5 therefore lie in separate
  components by [disk separation](../MettapediaFourColor/LocalPortOverlapCut.lean).
  Reverse one component if necessary to make them different.
  Along 234 the colours alternate, so 0 and 3 agree. Put the
  colour at 5 on the first centre and the colour at 1 on the
  second. This restores everything.
* Otherwise save the whole first piece with 0 and 2 equal.
  Do the same for the second piece using the odd palette. The
  bits now read 110101. Require 3 and 5 equal, or finish early
  using the colours at 4 and 2.

When both equalities succeed, take 0 from the first piece and 3
from the second. At each remaining shared vertex choose either
piece. Edges within a chosen piece are proper and edges between
choices have disjoint palettes. The equalities allow the two
centres in the order even, odd. [The spherical consumer](../MettapediaFourColor/LocalPortOverlapNative.lean)
returns a Tait colouring.

**Supply and the exact local obstruction.** In a hypothetical failure,
the earlier returns give 032123. Group 1 and 2 together and 0 and 3
together, obtaining the bit pattern 110001. Now try adding each
root to the other piece, starting both tests from this same partition.
An addition fails [exactly when](../MettapediaFourColor/LocalPortOverlapMove.lean)
two neighbours there are joined by an odd path. Otherwise every
component touching the root can be oriented so those neighbours
agree. This works even if the two neighbourhoods intersect.

Such a path needs two different neighbours in addition to the two
rim neighbours already on the root's own side. A pentagonal end
has lost at least two incidences and has at most three left. Thus
**two pentagonal ends always give a repair** under the spherical
hypotheses and the initial single-edge witness. This recovers a
small classical diamond case within the exchange argument. It
removes no further certificate from the classical assembly.

**One end suffices for a reversal.** Start with 032123 blocking
on the left. Suppose just the addition of 0 succeeds. By the
first-piece argument, unless we finish, we can colour the enlarged
piece with 0 and 2 equal. Hence each old 1/2 component containing
a neighbour of 0 coloured 2 [misses the rim](../MettapediaFourColor/LocalPortOverlapAvoid.lean).
Indeed if it reached 2, the equal colours of the neighbour and
corner 2 would remain equal, conflicting at 0. Positions 234
are connected. The other three positions use a different palette.

Exchange one such component. Every neighbour of 0 on it was
coloured 2, so the [count strictly drops](../MettapediaFourColor/LocalPortOverlapDecrease.lean).
While the left obstruction persists there is always a neighbour
of colour 2. Hence [one step in this sequence](../MettapediaFourColor/LocalPortOverlapSwitch.lean)
reverses the obstruction with all six colours fixed. For a pentagon
at 0 there is room for only one such neighbour and the reversal
is [immediate](../MettapediaFourColor/LocalPortOverlapChoice.lean).
Without hexagons a failure then needs size at least seven at the
other end. [Overlap.many](../MettapediaFourColor/LocalPortOverlapSites.lean)
applies this test at the 47 directed contacts in the no-six case.

**The choice of opening matters.** A neighbour path around a shared
corner must alternate pieces since each edge makes a triangle
with the corner. An odd path from 1 to 5 there forbids the cover.
A [replay on the same 52-vertex sphere](../../../tools/fourcolor/micromath/embedded/phase_overlap_disk.py)
gives both a successful new cover and an opening with this
obstruction. This rules out demanding a cover at every opening.
Finding a suitable opening or escaping the odd paths elsewhere
remains open.
### A common palette for every pentagon

Work under the geometry and single-zero hypotheses of
[ResidualGain](../MettapediaFourColor/LocalGeometric.lean), with
or without hexagons. If every edge borders a pentagon we now
[obtain a Tait colouring](../MettapediaFourColor/LocalPortLowReserve.lean).
The proof uses the actual face orbits. It needs no choice of an
opening with a successful exchange.

1. If three consecutive neighbours of a pentagon are pentagons,
   open the middle edge. Both [end faces](../MettapediaFourColor/LocalPortLowFaces.lean)
   are pentagons. The overlap repair applies at once.
2. Otherwise the pentagons have
   [at most three pentagonal neighbours each](../MettapediaFourColor/LocalPortLowDegree.lean).
   There is a gap and a second gap in the next three places.
   Any mutual neighbour of two adjacent pentagons
   [lies at an end of their common edge](../MettapediaFourColor/LocalPortLowTriangle.lean)
   by the cyclic five-edge cut condition. Two distinct pentagonal
   mutual neighbours would put us back in case 1.
3. The pentagon graph thus has no four-clique. Apply the
   [subcubic Brooks theorem](../../mettapedia/Mettapedia/GraphTheory/SubcubicThreeColouring.lean)
   in the form derived from Zając's proof. This gives
   [one three-colouring](../MettapediaFourColor/LocalPortLowColour.lean)
   for the whole pentagon graph, including disconnected pieces.
   Reserve the fourth colour for every other face. This works exactly
   when no two of those faces touch along an edge. Take the difference
   across each edge to recover the cubic edge colouring.

Step 3 supplies the pentagon colouring even without the separation
hypothesis. A residual failure must now contain an edge between
faces of size at least six, or at least seven if hexagons are absent.
Such an edge blocks the constant fourth-colour extension. Other
choices for those faces remain possible.

**A contrast with choosing openings.** Replace every face of a
triangulated octahedron or icosahedron by a triangle of three new
vertices, one incident to each old edge's two endpoints. Join the
corresponding new vertices across each old edge and drop that edge.
The old vertices are independent with twice their old degrees.
The new ones have degree five. Each edge joining new vertices has
at least one even corner. There the exterior neighbour path has
odd length, blocking every overlap cover at that opening. The
[replay](../../../tools/fourcolor/micromath/embedded/phase_low_spheres.py)
checks all 36 and 90 undirected openings respectively, the small
cuts, the single-zero witnesses and two complete colourings.
These are program checks. The palette theorem is uniform and
independent of these examples and of the classical catalogue.

### When large faces touch

Call faces larger than pentagons large. Use the same hypotheses as
[ResidualGain](../MettapediaFourColor/LocalGeometric.lean). If a
pentagon has three consecutive pentagonal neighbours, use the
overlap repair. Otherwise fix any prescription of two colours
on **all** the large faces. The [decision theorem](../MettapediaFourColor/LocalPortSideDecision.lean)
says exactly when it extends to the whole map with four colours.
The pentagons can use any of the four. The proof does not assume
that every map admits such a prescription.

**One bit makes chains alternate.** Think of the four colours as
two pairs. First colour some faces using the first pair, including
all the large faces. The requirement for filling the rest with the
second pair is simple. The first colouring must be proper and meet
every vertex of the cubic map.

To see why this suffices, look at any remaining pentagon. Two
remaining neighbours cannot be consecutive. If there are two,
the gaps between them consist of one assigned face and two assigned
faces. Label each link between remaining pentagons by whether the
assigned colours at its two ends differ. At the one-face gap the
two links see the same colour. At the two-face gap they see
opposite colours. Hence the [link bit flips](../MettapediaFourColor/LocalPortSideFlip.lean).
Every closed chain is even, however long it is. Alternating the
second pair works everywhere. Conversely three mutually touching
faces cannot share just two colours. This proves the
[exact extension criterion](../MettapediaFourColor/LocalPortSideSeed.lean).

**Which pentagons should join the first pair?** The pentagon graph
is subcubic and no edge lies in two triangles. Its
[triangles are disjoint](../MettapediaFourColor/LocalPortSideTiles.lean).
Each triangle needs one corner in the first pair. List a corner
if at least one of the first two colours avoids all its large
neighbours. Chosen corners on different triangles cannot touch.
Their common neighbour on a side of that link would be large,
[requiring three colours in the pair](../MettapediaFourColor/LocalPortSideNecessity.lean).
Conversely a nonconflicting selection
[installs the required first part](../MettapediaFourColor/LocalPortSideSufficiency.lean).

* Reject an improper prescription. Repeatedly strike out any
  corner with no compatible answer on some other triangle.
  Each [strict pass](../MettapediaFourColor/LocalPortSidePrune.lean)
  drops the total list size. An empty list means no extension.
* When the lists stop changing, each singleton is forced.
  No other surviving choice can touch it. Each other list
  has at least two corners. Give a corner one slot, shared
  with the opposite corner if an edge joins the two triangles.
  Each corner has at most one edge leaving its triangle.
* Any group of k nonforced lists has at least 2k corners and
  [at least k slots](../MettapediaFourColor/LocalPortSideCount.lean).
  Forced slots are private. Hall's marriage theorem gives
  [one simultaneous choice](../MettapediaFourColor/LocalPortSideHall.lean).
  This is why pairwise support suffices here. In general it need
  not imply a joint choice.

**A geometric supplier.** Take centres among the large faces
meeting every large-large edge exactly once. Mark pentagons that
touch a centre. Suppose every pentagon triangle has zero or two
marked corners. In the latter case call the third corner a tip.
In the graph of unmarked pentagons require that no two distinct
tips be joined by a walk of length one or three. Assign centres
one colour and other large faces the other. Retain the tips and
on untouched triangles drop corners touching a tip. The
[spacing rule](../MettapediaFourColor/LocalPortSideSpacing.lean)
leaves at least two choices per untouched triangle and supplies
the support condition. The [native theorem](../MettapediaFourColor/LocalPortSideCentres.lean)
gives a Tait colouring, including when a single large face meets
all large-large contacts and its shadow satisfies this test.

A [program replay](../../../tools/fourcolor/micromath/embedded/phase_side_centres.py)
splits one pole or both poles of two examples. It checks full
colourings of the 62- and 124-vertex cubic maps. The first also
has a proper prescription forcing two adjacent corners, 12 and 15,
beside large faces 0 and 3. Changing the prescription matters.
The matching theorem is uniform. Finding a successful assignment
without the spacing hypotheses remains open. A triangle of large
faces itself requires a different allocation of the palettes.

### When large faces use both pairs of colours

A triangle of three large faces defeats any attempt to put
all large faces in one pair. Here is a broader test. Assign
the first pair to some faces, with different bits at neighbours,
and touch every primal vertex. Call any remaining large faces
junctions. The other unassigned faces are pentagons.

**Eliminate chains.** On an edge between two remaining faces,
read the first-pair bit at each end of the edge. The side bit
is their sum modulo two. At a pentagon two such edges have
opposite bits by the [turn rule](../MettapediaFourColor/LocalPortSideFlip.lean).
Deleting the junctions leaves paths, isolated vertices and even
circuits. Along a path both the edge bit and a tentative vertex
colour alternate. For two distinct contacts with the same
interior component, let s,t be the two side bits and x,y the
requested colours of the junctions. The required equation is

```text
x + y = 1 + s + t   (mod 2).
```

This includes two contacts with the same junction. A direct
junction edge requires x + y = 1. Each component can be
[flipped once](../MettapediaFourColor/LocalPortJunctionFlip.lean)
to meet all its requests exactly when the equations hold.
Even the junction colours can be left open. The
[exact test](../MettapediaFourColor/LocalPortJunctionDecision.lean)
is that every closed walk of requests has sum zero. To solve
it, transport a bit from one root in each connected component.

**Count instead.** Draw just the edges bounding at least one
first-pair face. Keep all primal vertices, even isolated ones.
The second pair can finish exactly when every connected component
of this drawing has even order. To see why, put a one on every
primal edge. At a cubic vertex the sum is one. On the drawn
edges we may correct it by sending a one along a path between
paired vertices. Pairing is possible precisely in even components.
Integrate the corrected field on the sphere. The untouched ones
make adjacent second-pair faces different. Conversely the
difference field of any successful second bit has zero sum at
each vertex, and differs from the initial field only on drawn
edges. This proves [necessity as well](../MettapediaFourColor/LocalPortJunctionTrace.lean).
The count test works with no face-length restriction.

In particular, take **two disjoint sets of faces**, each with
even components in its drawing. Every allocation of the other
faces to these two sets works. Adding edges only merges even
components. Apply the test in both directions for that allocation
and [assemble the colours](../MettapediaFourColor/LocalPortJunctionAllocation.lean).

**A local supplier.** Reserve the first part around separate
junctions, covering all triangles containing large faces. At each
junction let all but at most one arm terminate without reaching
another contact. For example, two pentagons in a row ending at a
leaf suffice. On each remaining pentagon triangle keep a nonempty
list of corners compatible with the reserve, each supported in
every other list. The [joint matching](../MettapediaFourColor/LocalPortSideHall.lean)
chooses the corners simultaneously. Deleting these corners from
the unassigned part cannot create a return. Each junction now has
at most one contact capable of carrying a request to another junction.
[The supply theorem](../MettapediaFourColor/LocalPortJunctionSupply.lean)
gives actual progress in the narrow state under the residual
sphere hypotheses.

[Two program examples](../../../tools/fourcolor/micromath/embedded/phase_junction_spheres.py)
contain one and two triangles of large faces. Each junction
starts with three arms, two of which terminate after two pentagons.
The 94-vertex example has twelve pentagon triangles. The
132-vertex example has sixteen. These are checks on specific
maps. A universal way to select the two sets or supply the
junction conditions remains open.

### Which gaps can we open together?

Start with a conserved edge field on the cubic sphere, zero on
one edge m and nonzero everywhere else. Read it on the dual as
face colours, with just the two faces at m equal. A change in one
direction adds a fixed nonzero two-bit value to selected faces.
On the original edges this adds the value around closed curves.
Keep one actual colouring throughout.

**Moving m.** Translate the common face colour to zero and
name the direction 10. Let A consist of the faces with second
bit one. Keep their colours. On the primal graph draw the rims
of all faces in A, including every vertex even if it is isolated.

In the [component count](../MettapediaFourColor/LocalPortOddBoundary.lean),
each component has the parity of the number of endpoints of m in it.
If the two endpoints lie together the missing colour bit can be
restored everywhere. Otherwise precisely two components are odd.
We can move the zero to another edge n exactly when n joins
these two components.

Why does this give a real exchange? Suppress m and n on the dual,
then follow the two colours 00 and 10 from one face of m.
If we reach the other face, every recolouring retaining A and
proper on these comparisons must still give both faces the same
colour. Otherwise change the entire reached component. This
separates the faces at m and leaves only n to check. The
[cut equivalence](../MettapediaFourColor/LocalPortOddReturn.lean)
proves that this test reads the same boundary. This operation
changes the marked edge. It allows a different move from a
fixed four-port exchange.

**Opening more gaps.** Now keep m. Choose a nonzero direction t.
The free edges carry the two values other than zero and t.
Call a t-edge a chord when its endpoints are joined by free edges.
A specified set of t-edges can be opened in **every subset**
if and only if all its members are chords.

* For one chord, toggle t on it and a free return path.
* For many, add all these changes modulo two. Shared stretches
  cancel. No return can interfere with a requested edge, and
  toggling a free edge only exchanges its two possible values.
* Conversely, request one edge alone. Its endpoints are the only
  two places where the changed free edges have odd incidence.
  They must lie in the same component.

The [equivalence](../MettapediaFourColor/LocalPortOddRequests.lean)
allows some non-chords to work together even though they fail alone.

**Guaranteed supply.** Leave out the faces incident to either
endpoint of m. This costs at most four of at least twelve
pentagons. Each remaining pentagon has distinct consecutive
edge colours, so the multiplicities are 2, 2, 1. Its unique
edge of the third colour is a chord using the other four as
its return. An edge belongs to at most two pentagons. Thus for
P remaining pentagons some direction supplies at least P/6
different chords, in particular at least two. The
[supply proof](../MettapediaFourColor/LocalPortOddChords.lean)
works on the new field after any allowed move of m.

**Which subsets work?** Keep m and allow a second distinct
direction. A [necessary and sufficient test](../MettapediaFourColor/LocalPortOddFinish.lean)
is a perfect matching containing m whose complement has only
even components and whose original t-edges are precisely the
requested openings. The matching is the final second colour
class. Conversely alternate the remaining colours on its
complement, taking the first bit of the final field and the
second bit of the old one in the basis of the two directions.
The intermediate zeros are exactly the requested ones and m.

[Four physical replays](../../../tools/fourcolor/micromath/embedded/phase_odd_moves.py)
show the distinction. On the 54-vertex sphere marked 28–34,
even allowing every first change opening only offered pentagon
edges gives no finish in a second direction. Allowing all
chords gives one using 3–4 and 19–26. On the locked four-port
example we can instead move 1–3 to 39–40 and finish by changing
direction. These finite checks supply examples. A proof that
some choice always works remains open. Under failure the
[residual consequence](../MettapediaFourColor/LocalPortOddGain.lean)
forces nonzero demand on a component after every such move and
every joint subset, for every possible second direction.

### Can several gaps request different port patterns?

**Yes, after reducing the set of gaps with a fixed perfect
matching.** This is an existence theorem for every perfect
matching on the cubic sphere. It includes a rule for choosing
which gaps remain. It does not assert that every matching
admits a gap-free field.

Name the three nonzero colours 10, 01 and 11. Keep one perfect
matching M. Its edges carry 10 or zero. All other edges carry
01 or 11. At a zero the other two edges at each end agree.
Ask for the same colour on all four ports or a different
colour at the two ends. These are binary requests. They do
not prescribe an absolute colour.

The [reduction](../MettapediaFourColor/LocalPortMeshControl.lean)
starts from any conserved field of this kind. One always exists,
for example put zero on M and 01 elsewhere. Use changes by 10
to shrink the set of zeros by inclusion until no further
nonempty subset can be cleared without creating a new zero.
One reduced set suffices for **every** binary request vector.
The matching values can now stay fixed throughout. Each switch
exchanges 01 and 11 on a whole component of the complement
of M, which is a cycle.

**Hand proof.** Contract those cycles and draw only the remaining
zeros as edges, keeping loops and parallel edges. A circuit of zeros
would give a repair. In each visited component join its two used
ends along the cycle. Adding 10 around the resulting closed route
clears the circuit of zeros. The traversed cycle edges stay nonzero.
Thus we have a forest. Choose a root in each tree. At a tree edge,
the parent's choice and the desired equality determine whether
to switch the child. No second parent can conflict. The changes
also work together when an entire branch must change.

**Face version proved in Lean.** A second description is useful
when two patches share faces. Integrate the matching into two
palettes. An edge belongs to M exactly when its incident faces
use the same palette. At each end its third face, the tip, has
the other palette. Choose gaps whose incident faces belong to B
and draw the rims of A as a trace. Add the chosen gaps.

* If the ends of a chosen gap are joined even with that gap
  removed, toggle the first bit around a return. Integrate the
  change and use it only on B. It closes that gap and possibly
  other chosen gaps. No other comparison of equality changes.
* Otherwise each chosen edge separates the trace with these edges
  added. For each desired change, take the cut on one side of
  that edge. Add the cuts modulo two. The result is constant
  around every A face, and changes just the requested differences
  at the tips. Reversing the argument gives the
  [exact alternative](../MettapediaFourColor/LocalPortMeshChoice.lean).
  Its two outcomes are mutually exclusive.

Take an inclusion minimum on the entire map. The two sets of
requests act on different palettes, so they give one full field.
[Conservation](../MettapediaFourColor/LocalPortMeshPlay.lean)
forces the change on every complementary cycle to be constant.
A hypothetical failure of residual gain now requires a nonempty
reduced set on **each** perfect matching, with a blocked further
phase even after **any** simultaneous choice. Finding a matching
or a change of direction which avoids this remains open.

**A long dependency with a short solution.** Take 2n rings of
length six. Join successive rings by vertical edges and one
consistent diagonal per square, and cap each end by a pole.
Truncate every vertex to a polygon. Match the polygons along
the old edges. There are 72n vertices in the cubic graph.
Use as zeros the vertical paths in columns 0 and 3, and edges
12 and 45 on both end rings, with indices from 0. This forest
has 4n+2 edges. Alternate on each polygon but repeat at a zero.
This closes up since the number of repetitions has the parity
of the polygon length. A subset repair keeping this matching
would have even incidence at every polygon, impossible in a
forest. Inclusion minimality allows smaller sets elsewhere.

Make all requests equal, then reverse only the middle request
on the first path. The changes on the 2n polygons of that path
must be constant on each of the two halves and opposite across
the middle. Exactly n whole polygon switches suffice and are
necessary. This counts single complementary-cycle switches
with the matching values fixed. It gives no lower bound for
unrestricted recolouring or proof length.

In fact the whole graph has a short independent colouring.
Give the old polygons 0. On the faces from old triangles,
assign 3 to each band triangle touching a horizontal edge above
and 1 to each touching one below. On the top cap alternate
1 and 2, and on the bottom cap alternate 2 and 3.
Take differences across the edges. This family argument is
by hand with [finite replays](../../../tools/fourcolor/micromath/embedded/phase_mesh.py).
The general control theorem is kernel checked.

### Escaping a matching that cannot finish

Work in the cubic spherical geometry of `ResidualGain`, with cyclic
five-edge connectivity. For each edge, join the two faces at its tips
that do not contain the edge. Call this new graph on faces the jump
graph. The following test uses only the embedding.

* The jump graph is disconnected.
* From an odd face one can reach every even face of length at least
  eight by jumps. This is automatic if all lengths are at most seven.

Then the sphere has a Tait colouring. At the same time it supplies
a perfect matching for which **every** conserved field keeping the
matching bit has at least six zero edges.

Here is the argument. Mark the jump component of an odd face.
On crossing an edge, two incident faces are shared and the third
has unchanged membership. The number of marks at a vertex is
therefore constant. It is one or two since some faces are marked
and some are unmarked. In a system with exactly one mark per vertex
the neighbours of an unmarked face alternate, so all odd faces
must be marked. This rules out two marks by taking the complement.
In fact the one-mark system, if it exists, is unique.

Reserve one colour for the marks. An unmarked face has half its
neighbours unmarked and hence at most three by the second test.
These remaining adjacencies have no triangle. A triangle in the
dual bounds a three-edge cut, so one shore is a vertex by cyclic
connectivity and cubicity. That vertex needs a mark. Apply the
[subcubic case of Brooks' theorem](../../mettapedia/Mettapedia/GraphTheory/SubcubicThreeColouring.lean)
to the remainder. Differences across edges of the resulting four
face colours give the required nonzero conserved field.

Why did we need to change the matching? Take the edges between
two unmarked faces. Exactly one is incident at each vertex.
Fix the coordinate that vanishes on this matching and is one off
it. If all the matching edges leaving an odd marked rim were
nonzero, conservation would make the other bit alternate around
that rim. Thus each odd face demands a zero. There are at least
twelve pentagons and each edge serves at most two demands.
Even joint control of every tip comparison at an inclusion-minimal
set of gaps does not suffice in this fixed coordinate.

[Opposite.escape and Opposite.gain](../MettapediaFourColor/LocalPortOppositeGain.lean)
construct the new field and give strict progress. From any conserved
field one can replace the two coordinates in turn. Each replacement
is a whole layer, potentially many cycles, and intermediate zeros
are allowed. This does not give a two-switch bound for Kempe moves.
The [examples and Boolean proofs](../../../tools/fourcolor/micromath/embedded/README.md#recognizing-the-opposite-faces)
separate the roles of the two geometric tests.

### When large faces need their own colours

Keep the disconnected jump graph test. Mark the component containing
an odd face. Now **up to two unmarked faces of any length at least
eight are allowed**, even if they share an edge. More generally the
number can be arbitrary if distinct large unmarked faces are never
adjacent or joined by a path of length three in the unmarked graph.
In particular distance at least four suffices.

Here is a hand argument. The remaining graph has no triangles.
It also has no squares. A dual four-cycle cuts off two adjacent
vertices in the cubic graph, by cyclic five-edge connectivity and
the cubic degree count. Their common edge gives a diagonal, which
would create a triangle. All remaining vertices except the large
ones have degree at most three.

1. Pin a colour at each large vertex. With at most two pins, give
   adjacent pins different colours and otherwise use one colour.
   Two adjacent pins have no common neighbour. Thus each unpinned
   vertex sees at most one pin colour. With many separated pins
   one common colour works.
2. Remove the pins and delete the colour seen at each neighbour.
   Each list has at least two colours and at least as many colours
   as remaining neighbours. Ignoring the lists, Brooks' theorem
   gives an ordinary three-colouring.
3. Suppose some smallest set T cannot use its lists. Every vertex
   in T has exactly as many neighbours in T as names on its list.
   Otherwise colour the others first. Choose a smallest nonempty
   piece C of T with only one allowed attachment vertex b outside C.
   Start, for instance, with all but one vertex.
4. Lists agree throughout C. If x in C can use a colour unavailable
   at its neighbour y in C, give x that colour. A new minimal failure
   would exclude y, which lost a neighbour without losing a name.
   It is closed under adjacency apart from x, by tightness.
   It also touches x, since otherwise it was already a smaller
   failure. The side away from b would cut off a smaller nonempty
   piece inside C attached only at x. This is impossible.
   The same minimality makes C connected.
5. A common list of three suffices. Colour C together with b using
   the ordinary three-colouring. Permute the names throughout the
   piece to match the colour at b in a colouring of T minus C.
   For a common list of two, every vertex of C has degree two
   in T. There must be three consecutive vertices inside C,
   since a shorter piece would need a triangle through b.
   Their identical lists mean each is next to a pin of the same
   colour. The three pins are distinct, since a repeated pin
   gives a triangle or square.

The last step excludes failure for two pins. It also excludes it
for the separated case, since two consecutive vertices give a
length-three path between pins. More generally
[`EndPiece.fill_pins`](../MettapediaFourColor/LocalPortEndSmall.lean)
only needs a proper assignment with no conflicting readings at
a low vertex and no monochromatic triple in that arrangement.
[`gain_two` and `necessary`](../MettapediaFourColor/LocalPortEndGain.lean)
use the actual rotation. If strict gain fails, either the jump
graph is connected or at least three even faces of length at
least eight are unreachable from every odd face.

The [replays](../../../tools/fourcolor/micromath/embedded/README.md#joining-an-end-piece)
check four actual repairs. They illustrate the argument and are
not needed by the Lean proof.

### When ordinary jumps connect every face

A jump normally connects the two tip faces at an edge of the
cubic sphere. Ignore the jump if either endpoint meets three
odd faces. Start from the odd faces having no such corner and
mark everything reachable by the remaining jumps.
[This selection](../MettapediaFourColor/LocalPortIslandPropagation.lean)
uses just lengths and incidences. In particular it can work when
the ordinary jump graph has only one component.

**What forces these marks?** Consider any independent marking.
A corner is blank when none of its three faces is marked.
For an unmarked face let d be its length, b the number of unmarked
neighbour positions around it, and u its number of blank corners.
Two marked neighbours cannot be consecutive. The unmarked
positions and their one-step shift cover the rim. They overlap
in exactly the blank corners. Thus

    d + u = 2b.

If each unmarked face has at most one blank, every face at a
blank corner is odd. An odd face without an all-odd corner must
be marked. At either end of a retained jump exactly one face
is marked, so the two tips agree. This proves that every marking
of this kind must contain the selected set.

**How to colour.** Use the selected set, or any independent set
of marks. The following sufficient test allows multiple blanks
on a face. It does not assume the one-blank condition.

1. Delete the marks from the adjacency graph of faces. Pin every
   remaining vertex on a triangle or with original length at least
   eight. Require the graph on the pins to have maximum degree
   at most three and no four-clique. Colour it by Brooks' theorem.
2. Require each unpinned vertex to see at most one pin. For each
   three-vertex path of unpinned vertices touching three distinct
   pins in order, require two of these pins to be adjacent.
   This last test holds automatically if the pins form at most
   two cliques, and also for many separated triangles.
3. An unpinned and unmarked face has alternating neighbours, hence
   at most three remaining neighbours. Set aside edges joining
   two pins. The outside graph has no triangles. A square would
   have a diagonal in the original dual, giving a triangle with
   an unpinned vertex. The end-piece argument now applies. Its
   only possible failing triple would ask for the same colour
   at three pins, two of which are adjacent.
4. Restore the edges between pins with the same colours. Give
   the marks the fourth colour and take differences. In fact
   [every proper pin colouring extends](../MettapediaFourColor/LocalPortIslandRestore.lean).

[`Islands.canonical_gain`](../MettapediaFourColor/LocalPortIslandGain.lean)
concludes strict gain from this test on the canonical marks.
The same module proves a limit. When ordinary jumps connect
all faces and no vertex meets three odd faces, **every** independent
marking leaves at least two blank corners on some unmarked even
face. Otherwise exact coverage would disconnect the jumps.
This rules out universal selection by isolated blank corners.
The [physical examples](../../../tools/fourcolor/micromath/embedded/README.md#allowing-blank-corners)
include an 80-vertex instance of this obstruction.

### When blank triangles touch

The 80-vertex example above has a useful feature. Each unmarked
face belongs to two blank triangles. The two triangles need the
same name there. The way to arrange that agreement is to read
the name from **one edge of a smaller graph**.

Start in the facial dual. Choose an independent set A of marks.
Call the vertices on triangles outside A pins. For each such
triangle look across its three edges. Require three distinct
opposite marks, one per edge. A pin collects the marks across
the two incident sides. Require at most two labels altogether
at that pin, even when it belongs to several triangles.
[These pairs are forced](../MettapediaFourColor/LocalPortLabelCorner.lean).

The smaller graph has vertex set A. Put an edge between the
two labels of each pin. Read their colour difference in the
two-bit group as the name of the pin. Give every mark zero.

    smaller triangle      pin names

         a                 ab = p(a) + p(b)
        / \                ac = p(a) + p(c)
       b---c               ab + ac = p(b) + p(c) ≠ 0

Each name is nonzero. Two pins on the same triangle have
different names by the third edge. At a contact between pins
that lie on no common blank triangle, test that the two pairs
share one label and their other labels form a smaller edge.
That edge may be supplied by a distant pin.

There are two ways to fill the rest.

* [Rings and paths](../MettapediaFourColor/LocalPortLabelRim.lean).
  Each remaining vertex outside A borrows a pair from a neighbouring
  pin. All neighbouring pins must offer the same pair. Adjacent
  borrowers share exactly one label, and consecutive contacts use
  different labels at the middle vertex. This bounds the number
  of such neighbours by two. Each borrower has two available
  names after excluding zero and the borrowed difference.
* [Branching regions](../MettapediaFourColor/LocalPortLabelSupply.lean).
  Use the outside test of the preceding section, allowing three
  neighbours. In a three-pin obstruction two of the three pin
  readings must be separated by the third-edge test. The pins
  themselves can have arbitrarily many neighbours.

Why do the rings close? A failure with two-element lists on a
graph of maximum degree two requires a critical piece with
identical lists. This follows by fixing a name across an edge
where the lists differ, then going around the cycle. With identical
lists the excluded nonzero difference d is constant. Choose a bit
in which d is one. Read this bit of the smaller colouring at the
common label of each consecutive pair. The two ends of each
borrowed edge have opposite bits, so those readings alternate.
[No odd cycle can survive](../MettapediaFourColor/LocalPortLabelCycle.lean).
No orientation or starting point is needed.

[Reconstruction](../MettapediaFourColor/LocalPortLabelCoarse.lean)
works for every colouring of the smaller graph. Any pin witnesses
strict decrease in vertex count. The tests can be iterated down
to a subgraph of a capped antiprism, whose independent fan proof
supplies a colouring. [Strict gain](../MettapediaFourColor/LocalPortLabelGain.lean)
for these layers uses no minimality hypothesis. The two changes
are whole coordinate layers and may involve many components.

There is a separate [minimal-counterexample argument](../MettapediaFourColor/LocalPortLabelNative.lean).
Contract each pin to either of its labels, simultaneously. The
fibres are partial stars. Each other endpoint remains across a
surviving edge. The disk quotient theorem gives a planar smaller
map with strictly fewer darts as soon as there is a pin. Its
colouring therefore supplies all required differences together.
This argument uses minimality once.

The tests can fail. Every pin must have at least two marked
neighbours. In particular the method still needs a suitable
choice of A, or a different operation on the remaining maps.
The [examples and Boolean proofs](../../../tools/fourcolor/micromath/embedded/README.md#reading-pins-from-a-smaller-graph)
separate recognition on individual inputs from the general lifting law.

### When the largest independent set cannot be a colour class

A tempting way to pick one of the four colours is to mark as many
pairwise nonadjacent vertices as possible, then three-colour the rest.
This can fail by an arbitrarily large margin, even though the same
short construction colours the whole family.

Take a belt of two staggered rings of length `n ≥ 5`. In zigzag order
each vertex sees its neighbours one and two places away. Put a disk
on each side. From its boundary U inwards the rows are

```
U_i      U_{i+1}
Y_i  X_i Y_{i+1}
R_i  Q_i R_{i+1}
     C_i
     pole
```

Indices wrap around. Join consecutive vertices in each row. Between
rows, X touches both U above it and Y touches its own U. Q touches
both Y above it and X, R touches its own Y. C touches both R above it
and Q. The pole touches every C. See [the edge list](../MettapediaFourColor/LocalPortHaloDisk.lean).
To join blocks, omit the two poles at the join and make the two
exposed C rings a staggered belt. Keep just the two outside poles.

**Counting by hand.** In a block with its poles omitted, X and R
give an independent set of size `4n`. Give each X and R position
four units. For any independent set, pay each chosen X or R its own
four units. Otherwise pay the following amounts per chosen neighbour.

| Paying position | U | Y | Q | C |
|---|---:|---:|---:|---:|
| X | 2 | 2 | 2 | – |
| R | – | 0 | 1 | 2 |

Each chosen vertex receives four. The neighbours of each payer form
a pentagon, so at most two collect. An unchosen R pays strictly less
than four since its two C neighbours are adjacent. Equality thus
forces every R, excluding all Y, Q and C. Then every X is required
since the two U above it are adjacent. Thus the optimum misses the
belt. The extra edges at joins do not disturb this optimum.

On a single capped block even maximizing the number of incident
triangles gives the same answer. Use twenty units at X and R, and
`4n` at each pole. Change the X row to `14,6,6,–`, the R row to
`–,12,9,8` and pay eight per chosen C from an unchosen pole. Each
chosen vertex gets four times its degree. A tight omitted R now
requires a Y and a C. Choosing a C forces both neighbouring R to
be omitted, hence both Y above it to be chosen. Their common X
then pays only twelve. Equality again forces R, X and the poles.

**Why the colour fails.** On a belt missing any colour, each three
consecutive positions must use the other three. The fourth repeats
the first. This word closes only if three divides `2n`. Otherwise
every colour meets each central belt, losing at least one position
per block. With `b ≥ 1` blocks the maximum independent size is
`4nb + 2` and each colour class has size at most `4nb + 2 − b`.
[The deficit](../MettapediaFourColor/LocalPortHaloDeficit.lean) and
[the converse](../MettapediaFourColor/LocalPortHaloSharp.lean)
hold for the indexed graphs in Lean.

**What works.** Start with a coloured star, rim word `w` and centre
`h`. Keep U and the pole. Put `h` at X and R, copy `w(i+1)` to
Y and C, and use the fourth colour beside `h, w(i+1), w(i+2)`
at Q. This checks every edge. Both new outer words shift by one,
so the same two words fit the next belt. Start with the capped
antiprism colouring. When three divides `n`, use the three-periodic
word and give both poles the omitted colour, attaining the optimum.

[Pack](../MettapediaFourColor/LocalPortHaloPack.lean) allows different
disk sizes and shared rim vertices. The interiors are embedded,
disjoint from the other disks and have exactly the stated incident
edges. Contract each interior to a centre. Every proper colouring
of the quotient lifts with the same exterior. Lean proves connectivity
of the required shores and strict descent, with the native planar
reduction used separately under reference minimality. [The direct
gain](../MettapediaFourColor/LocalPortHaloGain.lean) needs only a
graph map into a chain or the stated construction. It supplies
a complete field through two coordinate layers. The general chain
argument is on adjacency, with [embedding checks](../../../tools/fourcolor/micromath/embedded/README.md#an-independent-set-that-is-too-large)
on particular inputs. The obstruction concerns the choice of a
colour class. It places no lower bound on the length of a proof.

### When six independent tests give one common colouring

Choose an independent set A of vertices on the triangulated sphere
and reserve the fourth colour for it. The remaining names are
residues modulo three. Here is a sufficient condition that tests
one edge at a time after a linear calculation.

**Write the differences.** Give the directed edge from i to j the
value `w(j) − w(i)` when both ends are unmarked and zero otherwise.
Call the former edges free. Reversing an edge negates the value.
On a triangle missing A all three differences in cyclic order must
agree, since three distinct residues have sum zero. Around each
mark the differences along its link must add to zero. Call any
solution of these homogeneous equations a motion. The extra demand
for a colouring is that every free edge be nonzero.

These rules are exact, including the zero values of intermediate
motions. On the sphere one can integrate along the unmarked edges.
The blank triangles and the holes around marks give the closed
walk equations. [Lean](../MettapediaFourColor/LocalPortResidueCoordinates.lean)
uses the spherical edge-to-corner exactness theorem on the actual
darts and recovers the *same* differences. Equivalently one can work
on vertex variables with just the sum-zero rows of the blank
triangles, allowing all three names to coincide in an intermediate
motion.

**Tighten the equations.** Whenever three demanded evaluations,
with either choice of sign on each, always sum to zero, require
these three signed evaluations to be equal. Indeed three nonzero
residues sum to zero only if they agree. This preserves every
successful assignment. Each strict change lowers dimension. Stop
when all these equalities already hold. If a demanded evaluation
now vanishes identically this choice of A fails.

**Remove easy groups.** Group edges that vanish together on the
entire current space. Reversals and turns through blank triangles
are examples. Proportional functions have the same zero set.
If a direction hits only one or two groups among those still
required, remove them. In reverse order add a multiple of that
direction. Each group forbids just one of the three multiples
and every edge still required at removal keeps its value.
[Schedule.lift](../MettapediaFourColor/LocalPortResidueSweep.lean)
works for every solution of the last set.

**Six groups suffice.** Suppose each remaining group can be made
nonzero individually, yet simultaneous success is impossible.
Choose a smallest impossible subset of demands, one representative
per group. Pick one demand i. Some motion p vanishes at i and
nowhere else on this subset. Restrict attention to motions x
taking one fixed nonzero value at i. There are m other demands.
The ratios `x(j)/p(j)` must run through all three residues. If one
is missing, subtract that multiple of p and finish.

Any pair of these ratios agrees exactly one time in three over
this slice. Otherwise their difference would be constant on the
slice, hence proportional to evaluation at i on the whole space.
A zero constant would put them in the same group. A nonzero
constant would give a three-term relation, so tightening would
already have grouped the demands. Thus there is a direction
preserving i and varying the difference. Its three translates
give exactly one agreement.

| Other demands m | Most agreeing unordered pairs if all residues occur | Mean required |
|---:|---:|---:|
| 3 | 0 | 1 |
| 4 | 1 | 2 |
| 5 | 3 | 10/3 |

Fewer than three cannot display three residues. This proves the
[lower bound of seven](../MettapediaFourColor/LocalPortResidueSeven.lean).
The formal count includes the diagonal and both orders.
For at most six remaining groups, individual nonvanishing is
therefore **equivalent** to a common solution. This conclusion
about individual tests depends on the forced equations and the
width bound. It gives no general permission to paste marginal
colouring witnesses.

**Geometric use.** Count one group per side-connected component
of blank triangles and one per free edge in no blank triangle.
This upper bound is independent of component sizes. It can drop
further through the linear equations. [Native gain and the residual
obstruction](../MettapediaFourColor/LocalPortResidueSupply.lean)
use a single field for both coordinate layers. Under failure, for
every marking and every completed tightening and deletion sequence,
either a remaining demand vanishes identically or at least seven
projectively different demands obstruct success. Each motion hitting
one of that set must hit two others. The unresolved supply problem
is to find a successful marking or a way through a larger obstruction.
[Finite replays](../../../tools/fourcolor/micromath/embedded/README.md#residue-motions)
supply examples independently of this universal question.

### Eight groups and the choice of a neighbourhood

The counting argument extends from six groups to eight. Use the same
slice with the distinguished coordinate i fixed and nonzero. Any three
different remaining ratios agree at most one time in nine. To see why,
take a point of triple agreement if one exists. The three evaluations
are linearly independent. A dependence would either duplicate a group
or force an equality during tightening. Hence a motion can leave the
first two unchanged while varying the third. Subtract a multiple of
the point of agreement to make the motion zero at i. This preserves the
effect on differences of the three ratios. Among points where the first
two agree, translation by this motion gives triples with just one full
agreement.

Let a,b,c count the three residues among the m other demands. Set
P = a²+b²+c² and Q = a³+b³+c³. Counting ordered pairs and triples,
including repetitions, gives

```
E P = m(m+2)/3
E Q ≤ m + m(m−1) + m(m−1)(m−2)/9.
```

If all three counts are positive, expanding (a−1)(b−1)(c−1) ≥ 0 gives

```
2Q ≥ −m³ + (3m−3)P + 3m² − 6m + 6.
```

At m = 6 and 7 the lower bound on 2 E Q exceeds its upper bound
by 30/9 and 12/9 respectively. This excludes both possible new sizes
of a smallest blocking set. See [the count](../MettapediaFourColor/LocalPortResidueNine.lean)
and [the eight-group criterion](../MettapediaFourColor/LocalPortResidueEight.lean).

**Which set should receive the fourth name?** Integrate one actual
single-gap flow. On the triangulation the two ends of the gap have
equal names and every other edge is proper. At a pentagonal end,
a name missing on the link gives an immediate filling. Otherwise
the four multiplicities are 2,1,1,1. Any of the three singletons
can move to the centre, vacating its old place. This gives
[three independent sets](../MettapediaFourColor/LocalPortResidueDisplace.lean),
each a separate candidate for the residue test.

More generally, preserve just the membership of one class outside
a chosen region. Inside, allow that class to change freely. Check
only its maximal independent extensions there. Enlarging the class
only deletes vertices from the graph needing three colours. Thus
[the test is exact](../MettapediaFourColor/LocalPortResidueProjection.lean).
Under failure, after every tightening to stability and every valid
deletion schedule, each candidate has a forced zero or a live
blocking set of size at least nine. [All these alternatives](../MettapediaFourColor/LocalPortResidueAlternatives.lean)
apply to the same integrated flow.

**A pentagon can be the wrong end.** On [this 28-vertex triangulation](../MettapediaFourColor/LocalPortResidueWindow.lean)
the gap joins 19 and 27. The pentagon around 19 has cyclic order
27,20,11,18,25 and names 0,3,1,2,3. There is no proper colouring
preserving even one class beyond the closed neighbourhood of 19,
even allowing the preserved class to change its name. Here are all
the maximal choices inside that neighbourhood.

| Outside class | Maximal additions | Diamond steps to a loop, in order |
|---|---|---|
| 0 | {19}, {25}, {27} | 8, 6, 11 |
| 1 | {11}, {19} | 11, 2 |
| 2 | {18}, {19} | 6, 6 |
| 3 | {19}, {20,25} | 4, 11 |

Each row uses the same [short rule](../MettapediaFourColor/LocalPortResidueDiamonds.lean).
In the remaining graph both tips across an edge must take the third
colour. Identify them. For example, reserve name 1 at 19 with its
outside class. Vertices 3 and 5 see both ends of edge 1–4, so
identify 5 with 3. Now 9 and 11 see both ends of edge 3–4 but are
adjacent, a contradiction. All nine lists of identifications are
given in the linked file. Lean checks the finite coverage, the
individual steps and the resulting contradiction.

Use the hexagon around 27 instead. Moving membership of class 1
from 21 to 24 permits a complete colouring. The other three names
can change far away. The [embedded replay](../../../tools/fourcolor/micromath/embedded/README.md#which-end-of-a-contact)
checks the spherical embedding, the matching pair and a route to
the very same colouring. Whether one can always find a successful
region or contact remains open.

### When the starting choice costs an entire tube

Open one fixed edge. Count a port as one edge, and omit the open
edge itself. The width of a walk is the most edges changed by any one
whole two-colour component switch. For every L ≥ 2 the following three
minima hold on the **same graph at the same opening**.

| Choice | Minimum | Attained by |
|---|---:|---|
| Edges differing from the specified start at a finish | 4L+3 | One path |
| Width from that start, unlimited switches | 4L | A circuit and a short path, with an optional cap flip |
| Width with a free choice of equal-arm start | 5 | The short path |

**Construction.** Use a 5-cycle P and an 11-cycle T. Spoke i joins
P[i] to T[2i] for i = 0,…,4. Open spoke 0, keeping both other
arms at each end. The six remaining outlets of T are 1,3,5,7,9,10
in that order. Run six parallel wires to a 6-cycle Q, interposing
L−1 polygons of length twelve. Around each polygon, incoming and
outgoing positions alternate. Call them D[i], U[i], in order, and
join U[i] to D[i] of the next polygon. The first six wires start at
the six outlets. The last six end at Q in order. This gives L joins.

```
   P ---- four spokes ---- T == six wires == (D,U) == ... == Q
   5                      11                   12             6
```

All suffixes on a cycle are cyclic, starting at zero. The specified
start has red spokes and wires. Colour every circumference edge
from position i to i+1 blue for even i and purple for odd i. The
four open arms are blue.

**Why a long move is compulsory.** If the six wires at any join
are red, the edges meeting them on the next polygon must be blue
or purple. This accounts for the whole circumference, so every wire
out is red too. The implication works in reverse. At T the outlets
meet every circumference edge, so all four spokes are red. On P
the colours alternate along the open path and the two arms agree.
They cannot be filled.

Look at the first step leaving this condition. It changes wires on
every join. The sum of the six wire colours in the Klein group is
zero by conservation on the cap side. So at least two wires change
per join. On each intermediate polygon the two altered incoming
wires require changes to at least two distinct circumference edges.
At least one edge changes on T and one on Q. This gives

```
2L + 2(L−1) + 1 + 1 = 4L.
```

A direct comparison with any finish costs three more. An edge of P
and a spoke must change. T needs at least two changes because one
edge touching its open end cannot account for two changed outlets.

**How to attain the bounds.** For the direct exit exchange red and
blue, starting along the arm to P[1]. The path takes spoke 1, goes
out on column 1, crosses Q and comes back on column 0 to the other
open end. It has 4L+3 edges.

For the narrower walk start at the edge between outlets 4 and 5
of T, namely T[9]–T[10]. Exchange red and purple. The two tracks
both lose one column per intermediate polygon. Flip the blue and
purple edges of Q first if necessary so the tracks join there.
The circuit uses exactly 4L edges. All four arms are still blue.
Exchange red and blue on

```
P[0] — P[4] — T[8] — T[9] — T[10] — T[0].
```

This last five-edge path works immediately if we choose the
post-circuit field as our equal-arm start. To see optimality,
consider a first change touching any arm with a budget of four.
Changing a wire on the first join would use at least two wires and
two edges of the next polygon, leaving no room for an arm.
With those wires unchanged the edges of T must change in blocks
of lengths 2,2,2,2,3 between successive spokes. If no spoke changes,
a change on P or T would require the whole cycle. Otherwise at least
one spoke, one P edge and a T block change. Only the detour
P[0]–P[1]–T[2]–T[1]–T[0] fits. Four alternating edges have different
end colours, whereas the starting arms agree.

**Verification.** Lean proves the [physical graph](../MettapediaFourColor/LocalPortPipeGraph.lean),
[edge count and cubicity](../MettapediaFourColor/LocalPortPipeCubic.lean),
[whole-component exchanges](../MettapediaFourColor/LocalPortPipeNative.lean),
[both specified-start minima](../MettapediaFourColor/LocalPortPipeOptimal.lean),
[best-start minimum](../MettapediaFourColor/LocalPortPipeBest.lean)
and [complete Tait colouring](../MettapediaFourColor/LocalPortPipeColour.lean).
A two-colour change is checked by extracting the component of a
specified changed edge. The resulting legal subchange already forces
the entire proposed change. Thus a shortcut through disconnected
components cannot explain the upper bounds.

The cycle layout gives a drawing by concentric polygons. Embedding and
short-separator tests on [four instances](../../../tools/fourcolor/micromath/embedded/README.md#two-starts-at-the-same-opening)
are program checks. The Lean results use the explicit abstract cubic
graphs. They do not assume a spherical embedding or certify internal
six-connectivity for every length. The free choice is among equal-arm
fields. A maximum-cut constraint would be a different question.
The proof gives a starting choice on these strips. A general selection
law for other contacts remains open.

### Ten paths and six protected openings

One set of edges plays two roles. It gives a way to colour the entire
graph and it can make a change at **any one** of those edges expensive.
For the spherical results assume the simple cubic geometry of
`Local.Geometry` and a bridgeless spherical rotation. Mark a matching
$C$ such that every face has an even number of unmarked boundary edges.
Give the vertices signs, changing sign across each unmarked edge and
retaining it across each mark. The facial condition makes this consistent
by the spherical potential theorem. Call the ends of marks pins.

**A sufficient test.** With $m$ marks, draw $2m-2$ edge-disjoint odd
paths in the unmarked graph between pins, allowing shared endpoints.
When the lower bound is negative the empty collection suffices.
[The path criterion](../MettapediaFourColor/LocalPortHeightLines.lean)
and [its spherical application](../MettapediaFourColor/LocalPortHeightTen.lean)
give a perfect matching containing the marks. All remaining circuits
alternate signs. Colour the matching red and alternate the other two
colours on each circuit. This supplies strict gain for every narrow input.

Here is why two missing paths are affordable. For a chosen sign let
$P$ be its pin count. A shore contains precisely the pins of that sign
and any free vertices, subject to all edges leaving from the chosen sign.
If it contains $A$ vertices of that sign and $B$ of the other, edge
counting gives

$$ |\partial R|+3B+P=3A. $$

The free bipartite graph has a perfect matching exactly when
$A-P\ge B$ on every such shore for both signs. Indeed every opposite
vertex in the shore needs its own free neighbour there. Conversely a
Hall-deficient set of free opposite vertices, its free neighbours and
the chosen pins give a violating shore. So [the exact test](../MettapediaFourColor/LocalPortHeightCompletion.lean)
is $|\partial R|\ge 2P$. Each odd path crosses each shore. Applying this
to just the pins gives $2P\ge 2m-2$ for either sign. The two counts
sum to $2m$ and their difference is divisible by three, by counting
unmarked incidences across the whole graph. Thus both are $m$.
A violation would now have at most $2m-3$ edges by the displayed
identity. The paths rule it out.

If the faces are pentagons and hexagons and the marks pair the
pentagons, [Euler gives six marks](../MettapediaFourColor/LocalPortHeightEuler.lean).
Ten paths suffice. With six pins per sign and internal six-connectivity,
failure at these prescribed signs would require a directed shore
of exactly six or nine edges. Neither the pairing nor the ten paths
are assumed in the general Four Colour problem.

**A necessary cost.** Open a mark $xy$ with all four arms of colour $c$.
Suppose both ends are at distance at least $d$ from all other pins.
Even with arbitrary disconnected edits through legal open fields, one
edit must change at least $2d+1$ edges to obtain a split. Assign a weight
of magnitude $1+2\max(0,d-\operatorname{dist}(v,\{x,y\}))$ at each
vertex, positive on the sign of $x$ and negative on the other. The
weights at the ends of every edge except $xy$ sum to at most two in
absolute value. Consider the first edit changing an arm. The number of
incident copies of $c$ stays one at every interior vertex. The total
loss at the ends is positive and even by double counting. Hence the
weighted loss is at least $2(2d+1)$, while each changed edge pays at
most two. This [argument](../MettapediaFourColor/LocalPortHeightWalk.lean)
allows arbitrarily many preparatory edits. More generally the greatest
possible common positive end weight with this slope constraint is the
shortest odd walk from either end to either end avoiding the opened edge,
when one exists. [The converse](../MettapediaFourColor/LocalPortHeightDistance.lean)
uses the difference of the two parity distances truncated at the desired
weight.

**A drawing by hand.** Take two disks, $a=0,1$, each with rings of
length $8k$ for $1\le k\le n$, $n\ge3$. Number a ring from zero.
Repeat the following instructions in both halves, adding $4k$ to
positions in the second half. Join the initial zeros of the two halves
of the innermost ring by a chord. Outward positions in each half are

$$1,\quad 2,4,\ldots,2k,\quad 2k+1,2k+3,\ldots,4k-1.$$

Send these three groups to positions shifted by $-1,+1,+3$ respectively
in the corresponding half of the next ring. At the seam join each
outward position of disk zero to the next outward position of disk one
in cyclic order. Draw the disks with opposite orientations. The radial
wires match the unused positions in order. The two ring gaps along
each intermediate face sum to four. At the seam the consecutive gaps
are one or two, with isolated ones following positions $1,2n$ in each
half, hence the four wires there and the two chords pair the pentagons.
An independent colouring uses red wires and chords and alternating
blue and purple around the rings.

The ten paths have a short description. Use both halves separately,
always taking local indices modulo the **whole** ring, so $-1$ is the
last position of the preceding half.

* In each disk take the outer arc from $1+a$ to $2n+a$.
* In disk zero ascend through positions $(0,1)$ at each level.
* Also ascend there through $(0,-1)$ at level one and $(-2,-1)$
  at every later level. Cross the seam to positions $(1,2)$ of disk one.
* Descend in disk one through $(2k+1,2k+2)$.

These lists use disjoint edges and have $2n$ or $2n+2$ vertices each.
To check spacing, shift the whole circular index by $-a$, then take
its half index $j$ in $[0,4k)$. Clip $j-k$ and $j-3k$ to $[1-k,k]$.
In the second half replace each clipped coordinate $b$ by $1-b$.
Use a third coordinate $(-1)^a(2(n-k)+t)$ where $t$ is zero at
outward positions and one elsewhere. Each coordinate changes by at
most one per edge. For the first two coordinates the ordinary radial
shifts follow the two slopes, the exceptional wire goes between flat
ends and the seam shifts the adjusted index by zero or one.
The third coordinate alternates two consecutive levels on each ring
where a wire goes inward. The four seam marks sit at distinct corners
of a square of side $2n-1$, while the chords have third coordinate
$\pm(2n-1)$. Thus $d=2n-1$ works at every mark, giving width at least
$4n-1$ for any successful equal-arm start there.

The ring formulas above are a hand argument. Lean proves the general
criteria. The [finite replays](../../../tools/fourcolor/micromath/embedded/README.md#ten-paths-and-six-openings)
check the charts, short separators and successful starts on three
spheres. The all-length width implication does not by itself produce
an equal-arm start. Other openings, including pentagon–hexagon
contacts, remain available. No assertion about a universal switch
count or all possible local proof methods follows.

### When a best cut must give way

A **successful sign field** on the cubic graph has its same-sign
edges inside a perfect matching. Off that matching all circuits
alternate, so a successful field yields a Tait colouring. A maximum
cut minimizes the number of same-sign edges without requiring a
matching that contains them.

**A distance penalty.** Take a bridgeless cubic sphere with the
simple geometry of `Local.Geometry`. Suppose the same-sign edges of
a field $p$ form a matching $C$. Measure distance between different
edges of $C$ in the dual, taking the minimum over their incident
faces. If this distance exceeds $2r$, then $p$ gives a maximum
cut. With cyclic five-edge-connectivity and $r>0$, all maximum cuts
have [the same compulsory edges](../MettapediaFourColor/LocalPortSpreadUnique.lean).
For any successful $q$ witnessed by $M$, its same-sign edges $C_q$ satisfy

$$
 |C_q| \ge |C| + 2r |C \setminus M|.
$$

Here is the [counting argument](../MettapediaFourColor/LocalPortSpreadPrice.lean).
Count directed edges by the face on the left. In any set of faces
the parity of the number of marked darts is independent of the
sign field. Each facial walk changes sign an even number of times.
Consequently any set containing just one old marked dart has a new
marked edge leaving it. Internal edges contribute twice. Apply this
first to each incident face individually. They are all distinct.
This proves maximality. At equality the same faces must be paired
again. With distance greater than one the two ends of each old
dual edge can only pair with each other, and uniqueness of the common
edge gives the claim.

Give faces a bit that stays fixed across $M$ and changes elsewhere.
This integrates on the sphere since the complement of $M$ has
degree two at each vertex. Around each end of a missed dual edge
grow a ball of radius $r$, keeping just the faces with the centre's
bit. At a retained edge use radius zero. These regions are disjoint.
Different old edges are separated by distance, and opposite ends of
a missed edge have different bits. At every radius a new marked edge
must leave the region. It lies in $M$, so its far end joins the next
ball. The next radius gains both the reverse dart and another exit.
Thus a ball of radius $t$ accounts for at least $2t+1$ new marked
darts. Add and divide by two.

If exactly twelve pentagons are paired by six marks, the other faces
are hexagons and all marks have the same sign, every perfect matching
uses exactly two marks. Indeed, subtract the degree sums on the two
signs. The difference is twelve, so the two vertex counts differ by
four. In a perfect matching this difference counts twice the number
of retained marks. The [lower bound is therefore $6+8r$](../MettapediaFourColor/LocalPortSpreadPole.lean).
It applies even with the best starting maximum cut and arbitrarily
many intermediate changes. It measures the final number of compulsory
edges. It gives no lower bound on the size of an individual move.

### Two partitions colour all the triangles together

In the dual, select independent vertices to receive zero. Call them
old. There are two purely geometric checks.

* Every vertex sees an even number of incident edges touching old
  vertices. At an old vertex this is its full degree.
* At every other vertex the non-old neighbours form two short runs
  in cyclic order. Each run has one or two entries, with a single
  old neighbour between runs. The [formal test](../MettapediaFourColor/LocalPortSpreadRuns.lean)
  only needs containment in the indicated two intervals.

Typical cyclic lists, with a dot for each non-old neighbour, are
`0 . 0 . .` and `0 . . 0 . .`. The two neighbours in a length-two run
form a triangle with the centre. The following construction coordinates all
these choices.

Give triangles a bit that flips across each edge touching an old
vertex and stays fixed elsewhere. The first check makes this
consistent on the sphere. Each edge between two non-old vertices
now has a well-defined bit. At a vertex all such edges of one bit
lie in one run. If two meet, their other ends are consecutive and
the third edge of that triangle has the same bit. Hence each bit
gives a partition into singletons, pairs and triangles.
[The partitions](../MettapediaFourColor/LocalPortSpreadCells.lean)
share at most one vertex per pair of cells, since in our cyclically
five-edge-connected setting a dual link has just one bit.

Make a bipartite graph with one partition on the left and one on the
right. Each non-old vertex gives one edge between its two cells.
The degrees are at most three. Apply the bipartite edge-colouring
theorem of Kőnig. Each vertex receives the colour of **its one edge**,
so neighbours in either partition differ. The
[matching proof](../MettapediaFourColor/LocalPortSpreadPaint.lean)
uses Hall's theorem. For maximum degree $k$, take a reversed copy
of the graph and join each vertex to its copy with as many edges
as it lacks to reach $k$. A perfect matching of this regular
bipartite graph hits every original vertex of degree $k$ using an
original edge. Remove these matching edges and repeat at degree
$k-1$.

**Finding the old vertices.** Take the two triangle tips at each
edge joining degree-five vertices. From any vertex already found,
cross each neighbouring six-star to its opposite neighbour.
[This closure](../MettapediaFourColor/LocalPortSpreadSupply.lean)
is the unique marking in the aligned subclass. Alignment requires
a seed, all seeds old, opposite old neighbours on any six-star
meeting an old neighbour, and only seed neighbours among the old
neighbours of any other star. To see completeness, every edge
has a common old vertex in the closed neighbourhoods of its two
ends. Otherwise an end has three consecutive non-old neighbours.
All old vertices in any one closed neighbourhood are recovered as
soon as one is found. Propagate across the connected dual.
The weaker two-run test already suffices on the recovered set,
even without alignment. Both routes give [strict gain](../MettapediaFourColor/LocalPortSpreadGain.lean)
using a single complete field.

**An unbounded construction.** In a simple spherical triangulation with simple cubic dual, give
the triangles arbitrary signs. Refine each triangle into four at
its side midpoints. Share a midpoint on a change of sign. On an
unchanged sign, keep two midpoints and join them, filling the lens
by a triangle at each end. Old vertices have even new degrees
because the number of sign changes around them is even. Each
ordinary midpoint has the six-star list above and each split one
has the five-star list. There is also a [direct proof](../MettapediaFourColor/LocalPortSpreadFill.lean)
without any connectivity assumption on the refined graph. Subdivide
each same-sign edge of the old cubic graph once. This makes the
graph bipartite. Apply the same matching argument and read the
edge colours at the midpoints. The two halves of a subdivided
edge receive different colours, precisely what the lens needs.

Start with six one-sided marks pairing the pentagons and all other
faces hexagonal. Repeat the refinement. Each old pentagon gains
one neighbour, each old hexagon retains six, and only the twelve
new split midpoints have degree five. Signs on the corner triangles
are inherited. Flip them on each central triangle and on both
triangles of each lens. This puts all six new marks on one side
again. Starting from the 38-vertex crown, the cubic orders obey
$N' = 4N+12$, hence $N_k=42\cdot 4^k-4$.

The minimum dual distance between different marked edges grows
by a factor of at least two. Fix the two ends of one old dual mark and give each old
vertex twice its old distance to this pair. Give every midpoint
the average of its endpoints' values. The difference along any
new edge is at most one, including zero across each split. The new
mark has value zero and every other new mark has at least twice
the original separation. Thus the price of a successful sign field
grows without bound even as one short colouring rule continues
to work.

The recursive geometry and distance estimate in the preceding
two paragraphs are hand arguments. The [finite replays](../../../tools/fourcolor/micromath/embedded/README.md#two-partitions-and-split-midpoints)
check rotations, contacts and short cuts on individual spheres.
Lean proves the distance penalty from its stated separation, the
refinement colouring, the intrinsic recognition and the native
gain. General supply of a successful marking is open.

### When two defects force a cut

Consider the simple cubic graphs of `Local.Geometry`. For signs $p$
call the same-sign edges marks. Suppose they lie in a matching and the
best such matching leaves exactly two vertices free. Write $m$ for the
number of marks. A pin is an end of a mark. A directed shore $R$ contains
all the plus pins, no minus pins, and every edge out goes from plus to
minus. Choose either sign as plus.

**Finding the cut.** [Counting the two signs](../MettapediaFourColor/LocalPortShoreTight.lean)
gives one defect of each sign and equal numbers of plus and minus
vertices. There are $m$ pins of each sign. If $R$ contains $A$ plus and
$D$ minus vertices, count the three incidences at each vertex with
opposite signs. Interior edges cancel except for the marks. Counting
again with just a best matching $M$ gives

$$
 3(A-D) = |\partial R|+m,\qquad
 A-D = m+|\partial_M R| + f_+ - f_- ,
$$

where $f_+,f_-$ count free vertices of each sign inside. Therefore
$|\partial R| \ge 2m-3$. Hall's theorem on the unpinned vertices
gives a shore of width at most $2m-3$ since the marks cannot be
completed. At equality $M$ never crosses, and the minus defect is
inside, the plus defect outside. This holds for **every** optimal
$M$ at these signs on **every** tight shore. In particular every
[exposable vertex](../MettapediaFourColor/LocalPortShoreSites.lean)
has a prescribed side.

**The gates.** For any perfect matching $B$ its crossings plus the
number of plus pins paired on marked edges of $B$ total $m-1$.
If $B$ avoids $M$ it uses $m-1$ crossing edges. There are $m-2$
left in $E=G\setminus B$. In a union of components of $E$ restricted
to $R$, the [number of pins](../MettapediaFourColor/LocalPortShorePiece.lean)
equals the number of outgoing $E$ edges plus twice the number of
defects there. Indeed the signed incidence calculation on that piece
applies to $M$ and $E$, of degrees one except at the defect, and two
everywhere, respectively. Thus an ordinary path from gate to gate has
one mark, a path through the defect two. A closed circuit has one
mark if it contains the defect and zero otherwise.

**What to send across the cut.** Specify the exact set of crossing
edges used by $B$. Each side chooses its own matching covering its own
vertices and agreeing with that set. A remaining gate is offered if its
local end belongs to the unique odd component on that side after removing
the chosen matching. Equivalently a union of local components has odd
size exactly when it contains that end. In the disjoint case one can
[walk there from the defect](../MettapediaFourColor/LocalPortShoreRead.lean).
Take the union of offers over the local choices, retaining a witness for
each offer. One common gate suffices. Select its two witnessing matchings,
[combine their rows](../MettapediaFourColor/LocalPortShoreJoin.lean)
and reserve that gate as the only crossing of a second colour. With all
other crossings removed, every component has even order since the two
ends of the reserved gate lie together. Alternation gives the second
matching. The remaining edges give the third. The converse follows by
reading the colour with [just one crossing](../MettapediaFourColor/LocalPortShoreUnique.lean).

When $m=6$, the cut has nine edges. This includes the case where every
face length plus its number of marked edges is six. Each colour crosses
an odd number of times, at most five, so the only distributions up to
permutation are $1,3,5$ and $3,3,3$. A colour with five crossings misses
all six marks. Thus [one common gate is equivalent](../MettapediaFourColor/LocalPortShoreOmission.lean)
to some colouring omitting a colour on the marks. The tests can range
over all perfect matchings avoiding the marks, even those overlapping
the optional part of $M$. For each such mask there are just four live
gates. A nonempty offer set contains at least two gates since its odd
component has even boundary in $E$. Hence a third offer on either side
and any offer opposite suffice. [Failure of this test](../MettapediaFourColor/LocalPortShoreSupply.lean)
forces, at each mask, a silent side or exactly two complementary
pairs of offers. This leaves the balanced distribution available.
For arbitrary $m$ the count still holds, but more gates may be needed.

**A family with interchangeable caps.** Draw a 15-cycle numbered
from zero. For $i=0,1,2$ attach vertex $15+i$ to $5i-1,5i+2$
modulo 15 and to a central vertex 18. The nine outlets in order are
$0,1,3,5,6,8,10,11,13$. Their slot numbers start at zero. Use two
copies and any positive number of rings of 18 vertices. At each ring
wire slot $i$ to $2i$ and use $2i+1$ as the next outlet. At the far cap
connect $i$ to slot $t-i$ modulo nine. Rotation by three slots preserves
the cap, so $t=0,1,2$ suffice. The drawing has three pentagons and three
hexagons inside each cap, three pentagons and six hexagons at each end
join, and nine hexagons at each ring join.

Mark the three edges $(5i,5i+1)$ at each end. Give the first cap's
outlets and vertices 15 through 17 plus signs, the other vertices minus
signs. Alternate along the wires and rings and reverse signs at the
far cap. These are exactly the six marks. The first cap has seven
minus vertices with just six unpinned neighbours. To expose both
centres, keep the marks, match $15+i$ to $5i+2$ and $5i+3$ to $5i+4$
at both ends, and pair $2i$ with $2i+1$ in the rings. This proves
deficiency two. The cap itself is a tight shore.

Leave slots $2,4,6,8$ live. Use the other five wires in the first
colour and pair $2i$ with $2i+1$ in that colour at each live slot.
The remaining paths through one ring have even order and carry each
live slot to the preceding live slot. The cap choices for the first
colour can be checked by tracing the unused edges.

| Internal pairs | Live slots | Offers |
|---|---|---|
| 2–3, 4–16, 6–7, 9–10, 12–13, 14–15, 17–18 | 2,4,6,8 | 6,8 |
| 1–2, 4–5, 7–8, 9–17, 11–12, 14–15, 16–18 | 1,3,5,7 | 1,3 |

Reflect by $j\mapsto 1-j$ on the 15-cycle and $i\mapsto-i$ on
the three central spokes. This sends slot $s$ to $1-s$. The first
row and its reflection offer all four live slots between them.
At the far end use the second row, the first row, or the reflection
of the second row for $t=0,1,2$, respectively. Carry one offer back
through the rings and select the corresponding first cap. The same
rule works at every length.

The general counting, gluing and obstruction theorems are in Lean.
The ring and cap construction here is a hand proof with
[finite graph checks](../../../tools/fourcolor/micromath/embedded/README.md#matching-offers-across-a-cut).
Universal supply of a successful mask or an alternative balanced
repair remains open.

### Sorting through hexagonal rings

Long zigzag belts can join **arbitrary caps**. Here is a sufficient
geometric test for the cubic graphs of `Local.Geometry`. A belt of
width $k$ has $k$ input wires and $k$ output wires per ring. The ring
itself has $2k$ vertices. Walk around it and meet an input, an output,
an input, an output, and so on. The output of one ring feeds the
corresponding input of the next. There are no other edges through
the belt.

**Theorem.** Take $k\ge 5$ and at least $k(k-1)$ rings. A proper
three-edge-colouring on each cap, including its dangling wires, suffices
to colour the whole graph. The choices on the caps may change. In
particular, a conserved field with just one zero edge internal to the
belt [suffices](../MettapediaFourColor/LocalPortZigzagEscape.lean).
In the domain of `ResidualGain` such a field is available on every
edge. [The result gives strict gain](../MettapediaFourColor/LocalPortZigzagRecognize.lean).
The bound is sufficient. No optimality is claimed.

**First balance the counts.** The two ends together form one
[frame](../MettapediaFourColor/LocalShoreInk.lean) with two banks.
Each colour occurs equally often modulo two on the banks by counting
incidences. If colour A is in excess on the left and B in deficit,
some two-colour path has two A ends on the left or two B ends on
the right. Otherwise the A ends on the left and B ends on the right
could be injected into the remaining ends. Exchange along the whole
path. This is the earlier [balance argument](../MettapediaFourColor/LocalShoreBalance.lean).
It ends with identical counts on the two banks.

If a colour is now missing, some other colour occurs at least three
times on each bank. On each cap a path of those two colours connects
two occurrences of the abundant colour. Switch it on each side.
Both counts change in the same way, and at least one occurrence of
the abundant colour survives. Repeat until
[all three occur](../MettapediaFourColor/LocalPortZigzagPrepare.lean).

**A ring as a carry.** Read pairs of consecutive vertices in order.
The colour $a$ arriving round the ring must differ from the input
$x$. Their shared edge gets the third colour. At the second vertex
we can send $a,x$ out in either order, one onto the output wire and
one along the ring as the new carry. The last carry must equal the
first. Every ring preserves the colour counts.

**A swap costs two rings.** Compare two input words that differ
only in an adjacent pair AB versus BA. Begin there with carry C.
Output C on the first wire in both cases. The next vertex pair sees
A and B in some order. We can emit the same colour in both cases
and leave either A or B as the common carry. From here on the two
inputs agree. With two possible carries we keep both and gain
every encountered colour. For a requested carry different from the
input, pass it through. For a requested carry equal to the input,
arrive with another colour. C occurs somewhere in the rest of the
word, so we can [close the ring](../MettapediaFourColor/LocalPortZigzagSwap.lean)
with C. Every choice keeps the two witnesses for the same output.

Reverse the second realization of that common output. Its old output
vertices now come first in the pairs. The new outputs are the old
inputs shifted by one place. Thus two rings perform the swap followed
by one known shift. They can also perform the shift alone. With an
odd number of rings, take one legal step first. Such a step always
exists by starting with a carry different from the first input and
retaining both options after that input. Compensate for all remaining
shifts in the target order and [sort by insertion](../MettapediaFourColor/LocalPortZigzagSorting.lean).
At most $k(k-1)/2$ adjacent swaps suffice. Use the spare pairs of rings
for shifts alone.

The third colour matters. With only A and B on the wires, a carry of
C cannot leave the ring since counts are preserved. It forces the
identity. Otherwise each carry must be the opposite of the current
input, so each output equals the next input. Across arbitrarily many
rings only rotations are possible. Thus AABB cannot reach ABAB.
[The exact reachability test](../MettapediaFourColor/LocalPortZigzagEscape.lean)
is equal counts and either all three colours present or a rotation.

**How the geometry supplies the rings.** An alternative to exhibiting
the belt is to give integer levels from $0$ to $2m+1$ for $m$ rings
and an ordering of the first level. Check the following
[profile](../MettapediaFourColor/LocalPortZigzagFront.lean).

* Edges change level by at most one. Every interior vertex has
  neighbours one level below and one above. Each odd interior
  level has at least $k$ vertices.
* The first level has exactly $k$ vertices. Consecutive ones in
  cyclic order share a neighbour at level two.
* Whenever two distinct upward neighbours of an odd-level vertex
  have two more interior levels available, they each have an upward
  neighbour and these share a further upward neighbour. This is the
  local hexagon condition.

The shared neighbours of consecutive pairs are distinct. Each already
has two predecessors and must have a successor, so identifying two
would identify the pairs. Cubicity now accounts for every neighbour
of each first-level vertex. This accounts for the whole second level,
since every vertex there has a predecessor. Its $k$ successors exhaust
the next odd level and [cannot merge](../MettapediaFourColor/LocalPortZigzagHex.lean)
by the lower bound on its size. The hexagons restore the same cyclic
order. Induction supplies the whole belt. The proof derives the
[intermediate cuts](../MettapediaFourColor/LocalPortZigzagCut.lean),
[installs the edge colours](../MettapediaFourColor/LocalPortZigzagFill.lean)
and retains one field on all previously coloured vertices.

The [two executable examples](../../../tools/fourcolor/micromath/embedded/README.md#zigzag-ring-transfer)
also check the individual output edges. The general proof needs no
catalogue or search over boundary words. A short belt, a merging
front or a failure of the local hexagon condition can prevent this
test from applying. No universal supply of these levels is known.

### What changes when the two ends are free?

There is a **constant** depth at which the zigzag ring construction
works for every width. In contrast, if we fix the two end colourings
beforehand, even an arbitrarily large constant can fail.

**Statement.** Use the cubic geometry and alternating rings described
above. For width $k\ge 5$, suppose the exterior including its wires
has a proper three-edge-colouring. The banks can belong to the same
exterior component. At least
$\min\{k(k-1),17172\}$ rings suffice to colour the whole graph. The
number is a convenient upper bound. [One internal zero suffices](../MettapediaFourColor/LocalPortLevelingGain.lean)
to supply the exterior. In particular this gives strict gain on a
[geometric level profile](../MettapediaFourColor/LocalPortZigzagFront.lean)
in the domain of `ResidualGain`. We have no proof that an arbitrary
residual graph contains these rings.

**Why a fixed pair can take arbitrarily long.** Use cycles of size
$8n+4$ as the caps. Consider the following wire colours, in the
specified order, for positive $n$.

```text
left      A^(4n+2) C B^(4n) C
right     (AABB)^n ACCA (AABB)^n
```

These words really are legal. On the left cycle begin with B on the
edge entering the first vertex. At each vertex use the third colour
on the outgoing edge. The A run returns to B, C leads to A, the B run
returns to A and C restores B. On the right begin with C. Each AABB
and the central ACCA return to C. Both words have the same counts
and thus [can eventually be joined](../MettapediaFourColor/LocalPortLevelingCaps.lean).
But a ring can [change the number of As](../MettapediaFourColor/LocalPortLevelingLimit.lean)
in any prefix by at most one. Only the carry enters or leaves that
prefix. On the first $4n$ wires the counts are $4n$ and $2n$. Hence
at least $2n$ rings are necessary. If we choose both ends together,
use A on every wire and alternate B and C on the cycles and rings.
That works at every positive length. The lower bound concerns fixed
words and their alignment. It gives no lower bound for free choices.

**Step 1. Balance every prefix.** First equalize total colour counts
on the two banks by the earlier path exchanges. List the first bank in
order and the second in reverse, after applying any desired cyclic
offset to the second. Give occurrences on the second bank negative
weight. We will make the count of each colour in each ordinary prefix
of either bank differ from one third of the prefix length by at most
three. All prefixes must use the same colouring.

Choose two colours A and B. Ignore all other positions. Record $+1$
at A and $-1$ at B, reversing the signs on the second bank. Give each
position the name of its two-colour component. Each name occurs an
even number of times, by [incidence parity](../MettapediaFourColor/LocalPortLevelingRoots.lean).
We can assign signs freely subject to preserving the parity of the
number of negatives for each name. Indeed, for each changed position
carry the difference of the two colours along a walk to a common
vertex of that component. Add the changes modulo two. Ends there
cancel, repeated edges cancel, and only the two chosen colours
can be exchanged. This [constructs a full witness](../MettapediaFourColor/LocalPortLevelingField.lean).

Here is the [sign rule](../MettapediaFourColor/LocalPortLevelingSign.lean).
At the end of each consecutive pair keep the sum at zero or two.
For equal names, meet their outstanding parity immediately. Use
opposite signs for odd parity. For even parity use two plus signs
at zero and two minus signs at two. For different names, combine
the names in the remaining list and ask for their two parities added
modulo two **plus one**. Both names occurred evenly often, so their
combination still occurs at least twice. Solve the shorter list
starting at the same sum. On return the two outstanding parities
differ, so opposite signs restore both. This proves the running
sum always lies between $-1$ and $3$, even halfway through a pair.

At the end the sum is a multiple of four. In fact the two bank
excesses are even and opposite. So the sum is zero, the totals still
agree, and the same prefix bound applies on the second bank by reading
the omitted suffix. To handle **all three** colours, define the
deviation of C on a prefix as three times its signed count minus the
signed length. The three deviations sum to zero. If C has absolute
deviation at most $M$ everywhere, averaging A and B as above leaves C
unchanged and makes both other bounds at most $\lfloor(M+9)/2\rfloor$.
Choose one of those two as the next untouched colour. This decreases
the integer bound whenever it exceeds nine. One last averaging step
[puts all three within nine](../MettapediaFourColor/LocalPortLevelingSupply.lean)
in these units.

**Step 2. Stagger the cuts.** Build a common intermediate word.
At column 18 take the left prefix counts, at 36 the right prefix
counts, at 54 the left counts again, and continue alternating.
Each colour gains an expected six places between cuts. Each endpoint
can be off by three, so the count never decreases. Fill the intervening
positions with exactly the differences. Finish with the shared total.
The [precise stopping rule](../MettapediaFourColor/LocalPortLevelingWeave.lean)
takes the next cut when the bank with the longer unprocessed suffix
still has more than 54 positions. Thus the last two suffixes have
length at least 19 when we started at width at least 19. Every block
between cuts on one bank has length at most 54 and contains all three
colours. Indeed an interval of length at least 19 has positive count
of each, and a first prefix of length 18 already suffices. For widths
10 through 18 just use the whole word.

**Step 3. Sort in parallel.** In each block use adjacent exchanges.
For each active block reserve the following untouched block as a
buffer. A swap can start with the needed carry since we may choose
the incoming carry to the segment. After the swap there are two
possible carries. The buffer contains every colour, so we can end
with any requested carry. Thus consecutive segments can
[choose their joining colours consistently](../MettapediaFourColor/LocalPortLevelingFlexible.lean),
including the last join back to the start. First sort alternate
blocks, then the others, leaving the last block as a buffer. Finish
that last block separately. This takes at most three passes, each of
$\binom{54}{2}$ exchanges in parallel. Do this for both tilings,
going to and from the intermediate word. Each exchange uses two
rings including the known shift. This gives
$2\cdot 2\cdot 3\binom{54}{2}=17172$ rings. Choose the initial offset
to compensate for the shifts and pad with idle pairs. For odd depth
use a legal first ring and apply the result to the enlarged exterior.

At smaller widths the earlier quadratic schedule suffices. To add
a missing colour when the banks interact, choose a colour occurring
at least three times per bank. In the corresponding two-colour graph
a path joining the banks permits one change on each. Otherwise use
one returning path per bank and make two changes on each. The
[simultaneous choice](../MettapediaFourColor/LocalPortLevelingPair.lean)
keeps the existing palette and adds the missing colour.

The argument above can be checked by hand. The general theorems use
no table of words. [Executable constructions and local Micromath laws](../../../tools/fourcolor/micromath/embedded/README.md#balanced-prefixes)
are separate checks.

### When identifying the anchors leaves a colourable exterior

A wheel repair can ask several vertices outside the hole to share
one colour. Where does that colouring come from? The following
argument constructs it. It makes no appeal to colourability of a
smaller planar graph.

**Restore one vertex.** Give the four colours two bits each. Retain
a label even at deleted vertices. Require the whole connected region
consisting of the hole and its selected neighbours (the anchors) to
have one label. Only live edges have to be properly coloured.

Delete an ordinary vertex if its live neighbours have at most four
positions after counting all adjacent anchors as one. Work backwards.
If all four colours occur on restoration, read one representative of
each position in circular order. The two opposite pairs have the
same nonzero XOR difference. Partition the palette into pairs with
that difference. The [disk cut](../MettapediaFourColor/LocalPortFloodShift.lean)
separates the first two representatives, taking one interval on the
rim and never splitting an edge whose ends belong to the same pair.
If neither opposite pair were split, the four marks would alternate.
An interval cannot do that. Adding the difference on the selected
side therefore makes two representatives equal. A colour is free.

This move preserves both equality and inequality along every edge
of the punctured graph. In particular it keeps the anchors equal
through the deleted hole. This is why a single colouring works even
when several anchors occur around the vertex being restored.

**Why deletion finishes.** In a connected spherical triangulation
let the hole be connected, contain an edge and touch each of the
independent anchors. Require degree at most six only for ordinary
vertices outside the hole. Suppose every ordinary neighbour of the
hole peels. Order the anchors so that each has at most one neighbour
outside the hole through which it can reach a later anchor in two
steps. Several later anchors reached through the same vertex count
once.

Suppose ordinary survivors remain after all possible deletions.
Each has at most one deleted neighbour. Call any vertex exposed
if it touches an ordinary survivor.

1. An exposed deletion touching another deletion must touch two
   exposed anchors. Walk round it from the deleted neighbour to a
   survivor, avoiding any one proposed anchor. At the first
   transition to a survivor the preceding vertex cannot be deleted,
   since this would give the survivor two losses. It must be an
   exposed anchor. The same argument works after skipping the first
   such anchor.
2. Some anchor is exposed. Otherwise the anchors and deletions
   touching another deletion form a nonempty closed set. Indeed all
   neighbours of an anchor are deleted and touch another deletion
   round its link. An ordinary survivor next to the set contradicts
   step 1 or exposes an anchor. Connectedness rules this out.
3. At an exposed anchor walk from the hole to a survivor in both
   directions. The neighbours immediately before the first survivors
   are exposed deletions, each touching a deletion. They are distinct
   since the starting neighbour in the hole is unexposed. By step 1
   both lead to other exposed anchors. For the earliest exposed anchor
   both lead forward, contradicting the order condition.

The [general lemma](../MettapediaFourColor/LocalPortFloodFill.lean)
includes this deletion argument and reconstruction.

**Two applications.** Delete a degree-five centre and its five
neighbours. In the two rows below the neighbouring degrees are in
cyclic order. Each petal of degree five contributes one step,
each six contributes two. Position zero is the first seam.

| Petals | Rim length | Anchors in order of elimination |
| --- | ---: | --- |
| 56666 | 9 | 3, 5, 7, 0 |
| 55566 | 7 | 3, 5, 0 |

An unmarked seam loses two petals. Each remaining unmarked position
loses a petal and either such a seam or one position because two
anchors count as one. Every unmarked position touches an anchor,
so the common colour occurs exactly at the marks.

The [short-path argument](../MettapediaFourColor/LocalPortFloodShort.lean)
explains the order. For anchors sharing a petal, a common exterior
neighbour must touch that petal by the four-cycle chord condition.
Facial triangles put it between the anchors on the rim. Each other
pair touches adjacent petals and has no two-step rim path. An
exterior shortcut would form a five-cycle through the petals.
A chord or the centre of an induced pentagon would again force a
two-step rim path. Thus the possible contacts run along the paths
in the table.

[The native application](../MettapediaFourColor/LocalPortFloodTait.lean)
uses the actual spherical exterior and the earlier finite rim repairs.
For these two profiles it suffices to have the short-cycle hypotheses
of `WheelGeometricDomain.Data` and all dual degrees at most six.
The finite position checks and the existing short-word classifications
remain computer checked. The proof gives a complete Tait colouring
and hence [strict gain](../MettapediaFourColor/LocalPortFloodGain.lean)
on a narrow state. No assertion that every sphere supplies one of
these profiles is used.

### Obtaining the short-cycle hypotheses on the original map

The [facial run theorem](../MettapediaFourColor/LocalPortFloodImprove.lean)
starts with a bridgeless cubic sphere in the geometric domain of
`ResidualGain`. In particular the graph is simple, connected, has
girth at least five and is cyclically five-edge-connected. Every
cyclic five-edge cut has a shore of at most five vertices. All faces
have length at most six. Starting at an actual dart of a pentagon,
read the neighbours across its edges in reverse boundary order.
Either 56666 or 55566 suffices for a Tait colouring and thus strict
improvement from any narrow state. No information about the colours
is needed to find the run.

Here is why the dual meets the [wheel conditions](../MettapediaFourColor/LocalPortFloodGeometry.lean).
Cyclic connectivity gives unique shared edges and facial triangles.
A four-cycle cuts off an adjacent pair of cubic vertices, giving a
diagonal. For an induced pentagon the five crossed edges must be
disjoint. Two meeting at a vertex would use three incident faces,
forming a triangle in the pentagon. Thus either shore contains at
least five vertices. A cubic forest on that many vertices would
have at least seven outgoing edges. Both shores contain cycles,
so one has exactly five vertices.

On that shore each vertex has one outgoing edge. The internal
edges form a five-cycle. Connected-side Euler counting gives one
whole face on the shore. Its length is at least five and its
boundary visits each shore vertex only once, so it is pentagonal.
Each crossed edge meets it, giving the required common dual neighbour.
The [dart equivalence](../MettapediaFourColor/LocalPortFloodDegree.lean)
counts the full face lengths, and the rotation carries the same
successive darts to the petal indices. This specializes the earlier
induced-cycle arguments to the geometric cut hypothesis directly.
The proof never needs a vertex-minimal counterexample.

### A pentagon without a triple

Suppose a pentagon touches another pentagon, but at none of its
corners do three pentagons meet. With all faces of size five or
six the neighbours then read 56666 or 56566, up to orientation
and starting edge. Indeed the two neighbours on either side of
the marked one must be hexagons, and at most one of the last two
can be pentagonal. The [dart proof](../MettapediaFourColor/LocalPortFloodCluster.lean)
makes this choice on the embedded map.

For 56566, number the outside ring from 0 to 7, with seams
0, 1, 3, 4, 6. Give 4, 6, 0 a common name in this order. The
only possible short contacts between them go through 5 and 7.
They form a path, so the preceding construction gives an exterior
colouring. Every other position except 2 already sees a marked
position. What if 2 received the common name too?

Temporarily put back the petal facing 1, 2, 3 with the common
name. To make room, [remove 1 and 3, then 2](../MettapediaFourColor/LocalPortFloodGap.lean).
Each end loses one inward neighbour and sees the common name
twice. The middle loses both ends. This leaves at most four
effective neighbours at each removal. Restoring in reverse
order with the four-neighbour rule forces 2 to differ as well.
Withdraw the temporary petal. The exterior now has exactly the
required marked positions, and the 56566 exchanges and filling
give a complete colouring.

Consequently, in [the remaining problem](../MettapediaFourColor/LocalPortFloodResidual.lean)
with faces of size at most six, every pentagon touching another
must participate in a triple. The 55566 run is already excluded.
An isolated pentagon meets neither test. Larger faces remain
unrestricted.

### Two neighbouring hexagons can expose a repair

Stay in the same five/six geometry. Around a pentagon with only
hexagonal neighbours, call a neighbour free if it meets no other
pentagon. **Two consecutive free neighbours suffice for a complete
colouring.** In particular one pentagon with at most one other
pentagon at distance two suffices, provided it has none at distance
one. Distance counts steps between faces across common edges.

**Look out from a free hexagon.** Its petals have sizes 566666.
The eleven boundary sites have seams 0, 1, 3, 5, 7, 9. Use the
[ribbon repair](../MettapediaFourColor/LocalPortRibbonRule.lean)
with the five anchors 3, 5, 7, 9, 0. Reflecting across the short
sector replaces 0 by 1. In either orientation the short contacts
follow the displayed arc around the perimeter, so the deletion
argument works unless an extra contact joins opposite seams.
A contact means one exterior vertex adjacent to both sites.

| Choice | Possible extra contacts |
| --- | --- |
| Keep 0 | 3 to 9, or 0 to 5 |
| Keep 1 | 3 to 9, or 1 to 7 |

The paths from 0 to 5 and from 1 to 7 would cross. They can meet
only at their middle vertex because the perimeter is induced.
But that would also join 0 to 7 in two steps, forbidden by the
short-path argument. Thus [either a repair works or 3 and 9 have a common neighbour](../MettapediaFourColor/LocalPortFloodHexBridge.lean).

**Look out from the pentagon.** Its outer ring is a decagon with
seams at even positions. Each odd position belongs to just one
petal. Number the consecutive free petals 1 and 2, starting the
numbering at petal 0. From petal 1 the two opposite sites just
identified are positions 1 and 5 of the decagon. From petal 2
they are 3 and 7. The [orientation-independent reading](../MettapediaFourColor/LocalPortFloodWing.lean)
uses the two neighbours on each side of the short petal.

If both tests fail, the paths across the decagon again have a
common middle vertex. It sees 1, 3, 5, 7. For each consecutive
pair in that list a four-cycle forces it to see the intervening
site too. This gives [seven distinct neighbours](../MettapediaFourColor/LocalPortFloodCrowding.lean),
contradicting the degree bound. We choose one entire successful
repair. The two trials need never agree on a partial colouring.

**What remains.** Without a free corner, take a neighbour meeting
another pentagon. The two neighbours opposite it are consecutive,
so one of them also meets another pentagon. These other pentagons
are distinct, since otherwise the four-cycle through both would
lack a diagonal. The [remaining strict improvement problem](../MettapediaFourColor/LocalPortFloodDense.lean)
therefore allows only crowded isolated pentagons in the five/six
case, alongside the earlier triple condition. It still includes
maps with larger faces.

### Two pentagons sharing two hexagons

In the same geometric domain, take a pentagon surrounded by
hexagons. If a second pentagon shares two of those hexagons, the
map has a [complete Tait colouring](../MettapediaFourColor/LocalPortFloodPaired.lean).
The second pentagon is one of the five even sites, or seams, of
the decagon. Its two contacts determine that position.

**Tie four seams first.** Leave out the pentagonal seam. The other
four form an open chain, so the deletion argument gives a proper
exterior in which all four have the same colour. Tying the fifth
would close the chain and the order argument would fail.

**Insert the last seam.** Erase it, give it the common name, and
allow ordinary vertices to peel again. In any set stuck under
peeling, all five odd sites are absent. Each loses a petal and
sees two seams which count as one, or loses a seam too. Thus
the last seam loses two petals and its two rim neighbours.
It has degree five, leaving room for at most one survivor.

But if an ordinary neighbour survives, both triangles on the
edge to it supply distinct common neighbours. The survivor can
lose at most one neighbour, so at least one of those two must
also survive. This contradiction [allows the fifth seam to join](../MettapediaFourColor/LocalPortFloodFifth.lean).
Restore all ordinary vertices in reverse. The switches preserve
the common name through the hole.

**Fill the wheel.** Start reading one site later. This lands
exactly in the [five-hat repair](../MettapediaFourColor/LocalPortHats.lean).
A nonconstant list on the other sites permits a greedy fill.
The alternating case needs the existing whole-component exchanges.
The [change of origin](../MettapediaFourColor/LocalPortFloodOrigin.lean)
preserves every separator. The resulting colouring agrees with
the last field on the entire exterior.

In the [remaining problem](../MettapediaFourColor/LocalPortFloodDistinct.lean)
an isolated pentagon has at least three distinct pentagons at
distance two. Indeed at least three of the five sectors are
blocked, since two free ones cannot be consecutive. The same
pentagon can no longer block two sectors. In the decagon test
only the pattern containing odd sites 1, 3, 7 up to rotation,
with no marked seam, remains. Larger faces are unrestricted.

### From two free sectors to one

The degree bound gives a stronger argument on an induced perimeter.
Use independent anchors, each shared by two petals. Assume the
ordinary rim sites peel and each anchor has two distinct unmarked
rim neighbours. Put the anchors in an order so each has at most
one rim neighbour leading to a later anchor in two rim steps.
There is no condition on short paths through the rest of the map.

Suppose some ordinary vertices survive. As before, an exposed
anchor exists. It has lost both petals and both rim neighbours.
It needs two survivors, so [all six positions are accounted
for](../MettapediaFourColor/LocalPortFloodRimLoss.lean).
In particular, each exposed deletion next to it and outside the
hole lies on the rim. Take the earliest exposed anchor. Walking
in the two directions around it forces two distinct exposed
deletions, each leading to a later exposed anchor. The rim is
induced, so both contacts follow rim edges. That contradicts
the order. [Restoring the deletions](../MettapediaFourColor/LocalPortFloodChainRule.lean)
again gives one exterior for the entire repair.

Apply this to a hexagon with one pentagon and five hexagons around
it. Positions 3, 5, 7, 9, 0 form just such an open chain. This
[one free sector](../MettapediaFourColor/LocalPortFloodPlainGain.lean)
suffices even if the pentagon touches other pentagons.

**Consequence for an isolated pentagon.** Every adjacent hexagon
in an unresolved five/six map must see a second pentagon. It cannot
be next to the first, by isolation. It cannot be two positions
away either, because the intervening face would give a second
shared neighbour. Thus [all five hexagons must have opposite
pentagons](../MettapediaFourColor/LocalPortFloodAllOpposite.lean).
These are five distinct second pentagons. Of the 1,024 decagon
masks, the only one still possible has all five odd positions
marked and no even positions marked. This necessary condition
at an isolated pentagon says nothing about how many such maps exist.

### A complete constructive five/six argument

[The conclusion](../MettapediaFourColor/LocalPortFloodComplete.lean)
is a Tait colouring of a finite simple connected cubic graph with
a bridgeless spherical rotation, girth at least five, more than ten
vertices, the project's internal six-connectivity hypothesis and
no face larger than six. There is no smaller-map colouring premise,
starting matching or noncolourability assumption. The contribution
is the construction and its proof for this domain. Colourability
itself is already known from the Four Colour Theorem.

Euler supplies a pentagon. If it is isolated, the preceding argument
either colours the graph or finds a hexagon with cyclic neighbours
566566. In that last case keep four equal anchors at rim positions
0, 3, 5 and 8. The open chains allow the exterior to be coloured by
deletion and restoration. After renaming colours the word is

    0 1 2 0 a 0 b c 0 d

where the letters are nonzero and b differs from c. Of 54 starts,
33 fill directly. The others take at most four successive cuts.
The [response rule](../MettapediaFourColor/LocalPortFloodTurn.lean)
chooses a nonzero difference and a first change of pair. The disk
supplies a second change. For every possible return we can change
whole components on the resulting sides to reach a direct filling
or an earlier row. The next cut uses that same recoloured exterior.
A cut can affect arbitrarily many vertices and components.

If the pentagon touches another but belongs to no triple of mutually
adjacent pentagons, the earlier one-neighbour or separated-neighbour
repair applies. Otherwise start at a pair of consecutive pentagonal
neighbours. The [five flags](../MettapediaFourColor/LocalPortFloodFlags.lean)
give just five cyclic profiles. The old rules cover 55566, 56556 and
55555. The two remaining cases use the same response rule.

| Neighbours | Equal positions | Normalized words | Direct | Response rows including intermediate words | Maximum successive cuts |
| --- | --- | ---: | ---: | ---: | ---: |
| 566566 | 0, 3, 5, 8 | 54 | 33 | 30 | 4 |
| 56665 | 0, 3, 5 | 18 | 9 | 11 | 3 |
| 55556 | 0, 3 | 6 | 3 | 3 | 2 |

**Computer checks.** Lean checks the finite flag and word splits,
the rim positions, the response lists for all possible returns
and the indicated fillings. The three new sets of rows contain
98, 29 and 6 replies respectively. Each filling lists the hub
colour followed by the petals. The cut argument and the geometric
supply apply to arbitrarily large exteriors.

[The remaining gain problem](../MettapediaFourColor/LocalPortFloodHigh.lean)
is equivalent to its restriction to maps with a face of size at
least seven. Such a face can lose two neighbours and still have
five left. That is exactly where the deletion argument needs more
geometry. The classical coverage and repair ledger is unchanged.

### When larger faces can be present

Keep the same spherical, cubic and connectivity hypotheses. Call a
face **large** if it has size at least seven. Work in the simple
dual, so distance is measured by crossing edges between faces.

* In every nonempty selection of large faces, suppose one member
  has at most one neighbour shared with other members of that
  selection. [This condition](../MettapediaFourColor/LocalPortFloodThin.lean)
  holds, for example, if the large faces are pairwise at distance
  at least three. Neither their number nor their sizes are bounded.
* Suppose some pentagon sees no large face at distance at most
  four. If the pentagon touches another pentagon, three suffices.

[These two conditions give a complete Tait colouring](../MettapediaFourColor/LocalPortFloodFarTouching.lean).
The argument starts at one wheel. It needs no initial pair of
matchings. The following explains why distant large faces cannot
stop the deletion and restoration argument.

1. Suppose deletion stalls. For tracing the frontier only, ignore
   isolated deletions. Every remaining deletion now touches
   another deletion, and no isolated deletion could have touched
   them. The original hole stays deleted.
2. Watch the protected anchors and every other survivor that lost
   two or more neighbours. Each such additional survivor must be
   large. Otherwise it had at most four neighbours left and we
   could restore it. Call these additional vertices blockers.
3. At a blocker walk around the neighbours from a deletion to a
   survivor. At the change the deleted vertex gives a gateway. If
   the survivor is watched, it is the endpoint. Otherwise walk
   around the gateway, avoiding the starting blocker, from another
   deletion toward that survivor. An unwatched survivor can have
   only one deleted neighbour, so we meet another watched vertex.
   Cutting the first circle at the first gateway still leaves a
   deletion and a survivor. This gives
   [two different gateways](../MettapediaFourColor/LocalPortFloodBarricade.lean),
   possibly to the same endpoint.
4. A gateway to an anchor requires the blocker to touch the anchor
   or the wheel rim. Indeed an anchor exposed to an unwatched
   survivor has lost two petals and its two flanking rim sites.
   The triangles on the edge to that survivor force a second live
   neighbour. All six positions are accounted for. A blocker
   cannot touch the rim when there is no large face within three
   steps of the hub. Hence each blocker shares two neighbours with
   other blockers, contrary to the first condition.

The earlier ordered restoration now applies. A five-sided anchor
with four losses cannot be exposed in this way, so it can be left
out of the ordering. This permits a single pass through the five
seams when one of them is pentagonal. For an isolated pentagon with
no such seam, start at a neighbouring hexagon. The possible profiles
there are 566666 and 566566. Moving the hub costs the fourth step.

**Finite work.** For a nonisolated pentagon Lean checks the seven
nonempty cyclic flags and reuses the earlier filling and response
rules. [Micromath](../../../tools/fourcolor/micromath/embedded/README.md#cutting-a-link-at-one-proposed-exit)
checks the path summary calculations and the flag split.

[The remaining problem](../MettapediaFourColor/LocalPortFloodRestriction.lean)
is exactly residual gain restricted to either a selection violating
the first condition or the following situation. Every pentagon has
a large face within three steps, or is surrounded by hexagons each
of which has a large face within three steps. These are necessary
alternatives for failure. Neither one proves that a repair fails.

### When two gateways point to one face

The distance test still works if any nonempty selection of large
faces has a member with at most **one other member within two
steps**. This includes two large faces in arbitrary positions,
even if they touch. The [full condition](../MettapediaFourColor/LocalPortFloodCrowded.lean)
allows either test, on shared neighbours or on other members,
at each removal from the selection. For a failure, one and the
same nonempty selection must fail both tests at every member.

Why do the endpoints have to be different? For this argument
ignore all components of the deleted set of size one **or two**
when tracing the frontier. The hole of a wheel is larger and
connected. The erased sites we trace still have their original
surviving neighbours. A blocker has at least two erased
neighbours and more than one live neighbour.

Suppose a blocker A could reach only B. Walk round A from an
erased neighbour I to a live neighbour J, taking I and J at the
change. Skip B in this walk. There is still a start and an end.
J is unwatched. Walking round I from another deletion to J while
skipping A must encounter B. If A and B touch, we can skip both
as they are consecutive round I. That is a contradiction.

If they do not touch, find a second change with a different
erased endpoint K by skipping I instead. Both I and K touch A
and B. The four-cycle A, I, B, K must have a chord. That chord
is IK. Around I skip the consecutive sites A, K, B. Any further
deleted neighbour of I could still reach J, forcing a third
watched site. The same holds at K. Thus I and K would be an
isolated deleted pair, already ignored.

[Skipping consecutive sites](../MettapediaFourColor/LocalPortFloodPassage.lean)
uses just two facts. The link stays connected after skipping one
site, and an edge has at most two common neighbours. After skipping
one neighbour the next has at most one connection left in the link,
so it is never needed to connect two other sites.
[The two cases](../MettapediaFourColor/LocalPortFloodOppositeEscape.lean)
and [their colouring consequences](../MettapediaFourColor/LocalPortFloodTwoContacts.lean)
use no additional colouring tables.

### Keeping the colouring outside one wheel

[The residual problem](../MettapediaFourColor/LocalPortFloodNearGain.lean)
already supplies a field with one gap at any chosen edge. This
removes the restriction on clusters of large faces in the preceding
argument. Pick an edge incident with the hub. Integrating its field
gives [one proper colouring](../MettapediaFourColor/LocalPortFloodWheelFields.lean)
outside the wheel, with no agreement assumed at the anchors.

Suppose the exterior cannot be coloured with all the anchors alike.
Peel ordinary vertices whenever the four-neighbour restoration rule
allows. Failure persists after each removal. On the surviving set
some anchor must touch an ordinary survivor. Otherwise keep the
integrated colouring on the ordinary survivors and give every anchor
the same arbitrary colour. This works since the anchors are
independent.

For tracing the frontier only, also mark each ordinary survivor with
two or more lost neighbours. None of these extra marks can touch
the rim if every face within three steps of the hub has size at
most six. Such a neighbour would have at most four survivors next
to it and could still be peeled. Thus the
[walk along the rim](../MettapediaFourColor/LocalPortFloodTrusted.lean)
still reaches a real anchor at each step. The same ordering argument
rules out the exposed anchor. The remote marks never have to agree
on a colour.

It follows that in any unresolved case **every pentagon** satisfies
at least one of the following conditions.

* A face of size at least seven lies within three dual steps.
* All five neighbours are hexagons and each has a face of size at
  least seven within three dual steps.

In particular four steps suffice from any pentagon. For touching
pentagons three suffice. The equivalence `near_iff` keeps the
single-gap hypotheses throughout. Finding a gain in the remaining
geometry is open.

### Why a single contact cannot stop an open chain

Look at a pentagon touching a second pentagon. Suppose the faces
within two steps of the first have size at most six. Mark each face
at distance two that touches a face of size at least seven. If
**at most one position is marked**, the
[wheel can be repaired](../MettapediaFourColor/LocalPortFloodSplitCrowns.lean)
under the same single-gap hypotheses. Two marked positions could
touch the same large face.

Here is the argument on the rim. It works for any length with the
stated ordering of the anchors. Call an anchor active when it
survives peeling and touches an ordinary survivor.

1. With only one active anchor keep its original colour. Copy
   that colour to all the other anchors. No surviving edge can
   object. With none, use any common colour.
2. With two or more, [two different active anchors](../MettapediaFourColor/LocalPortFloodFreeSides.lean)
   each have a flank shared with no other active anchor. To see
   this remove the earliest active anchor. The order lets it share
   at most one flank with the remaining anchors. Putting it back
   can spoil at most one of their two ends and gives a new end of
   its own. A single remaining anchor starts with two free flanks.
3. For each such end, either its anchor or its free flank must
   be marked. Otherwise trace the frontier from the anchor. There
   are two exits, one through each flank, since four losses and
   two survivors fill all six places. The free flank would have
   to lead to another active anchor, contradicting its choice.

The two ends use disjoint pairs of positions. Thus failure forces
at least two marks. The [full local law](../MettapediaFourColor/LocalPortFloodOpenEnds.lean)
also allows large anchors when the two obstructed ends are still
impossible. The [Micromath path calculation](../../../tools/fourcolor/micromath/embedded/README.md#two-ends-of-an-open-chain)
checks the count on a linear chain.

For a pentagon with no large face within three steps, all five
neighbours in a failed case must be hexagons. No other pentagon
can share two of these neighbours with it. Centre the open-chain
argument at each of the five hexagons in turn. Each must have
two different second-layer positions touching large faces.
The [restricted problem](../MettapediaFourColor/LocalPortFloodSplitGain.lean)
is equivalent to residual gain. The restrictions are necessary
conditions for failure. They do not yet exclude it.

### When a single seven cannot hold the ends together

Suppose a pentagon touches another pentagon and sees only
pentagons and hexagons within two dual steps. Under the
single-gap assumptions, **one seven at distance three still
allows repair** if every other face there has size at most six.
Farther faces are unrestricted. For an isolated pentagon with no
large face within three steps, the same test can instead be made
from any one of its neighbouring hexagons.

Here is why. Call the seven V. A surviving ordinary vertex with
two deleted neighbours must be large. V can lose only two
neighbours. If it loses two, it cannot also touch two surviving
anchors, since those count as one position on restoration.

Consider the two ends from the open-chain argument. At each end
write A for the anchor and I for its private flank. Tracing the
frontier charges V in [one of two ways](../MettapediaFourColor/LocalPortFloodFreeLoss.lean).

* V touches A. Both common neighbours of this edge are deleted.
  This happens when every ordinary survivor touching A is already
  marked for two losses. Only V can be such a survivor.
* Otherwise the two exits at A are its flanks. Walk around I from
  a deletion to an ordinary survivor, skipping A. No other active
  anchor touches I. The transition therefore gives a survivor
  with two losses, I and a deletion adjacent to I. That survivor
  must be V.

The first alternative cannot happen twice. Nor can it combine
with the second, since the opposite private flank would have to
touch A. Hence the two private flanks are precisely the two losses
of V. They are consecutive, and every other unanchored rim
position is absent from the contacts of V. An end anchor must
share its other flank with another anchor, or we could repeat the
argument with a third private flank.

This [restriction](../MettapediaFourColor/LocalPortFloodClasp.lean)
settles the two eight-site rims. On one there is no possible
consecutive pair flanked by distinct anchors. On the other the
anchors are 0, 3, 5. Each possible pair uses anchor 0, which
shares neither flank. Three consecutive pentagonal neighbours
already admit the earlier overlap repair.

On the other four rims [reverse the anchors](../MettapediaFourColor/LocalPortFloodFlipTests.lean)
while keeping V and its neighbours fixed. For example, on nine
sites the anchors are 0, 3, 5, 7. The only possible losses are 1
and 2. After reflection the anchors are 1, 3, 5, 7 and the only
possible losses are 8 and 0. Contact at 2 is now forbidden.
Choose the unblocked orientation and reconstruct one whole
colouring. The two orientations need never supply compatible
intermediate colourings.

**Computer checks.** [Micromath](../../../tools/fourcolor/micromath/embedded/README.md#one-seven-seen-from-two-directions)
checks those four contact comparisons. Lean checks the finite
positions and the five flags, then reuses the earlier response
rows. The [remaining gain statement](../MettapediaFourColor/LocalPortFloodMultipleGain.lean)
retains both restrictions. Failure at a tested wheel requires
two distinct rim contacts and either two distinct large faces
beyond them or one face of size at least eight. The restrictions
do not by themselves ensure a repair when several large faces
are close to every pentagon.

### Letting the large face be an anchor

Here is a way to handle a neighbour of **arbitrary size**. Use
the same spherical, cubic and internal connectivity assumptions.
Work in the dual, and take a pentagon P next to a large face V.
Assume the following local conditions.

* V is the only large face within four steps of P.
* P touches no other pentagon. No other pentagon shares two
  neighbours with P.

For the starting colourings it suffices to have the single-gap
fields used in the gain problem. There is also a purely geometric
version. It suffices that [no cluster of large faces](../MettapediaFourColor/LocalPortFloodCrowded.lean)
satisfies both multiplicity tests above. This includes the case
where V is the only large face in the entire graph.

Walk two steps round the five neighbours of P from V to X.
The link has no chord, so X misses V and is a hexagon. In the
wheel about X, P is a petal. Any other pentagonal petal would
have to be opposite P. One step round would give adjacency,
and two would give the common neighbours X and the intervening
petal. This leaves 566666 and 566566.

V lies on the outer rim because it touches P. The pentagonal
petal meets exactly two rim positions, 0 and 1. The earlier
strategies mark 0. [Reflecting the wheel](../MettapediaFourColor/LocalPortFloodTurnAnchor.lean)
marks 1 instead, so choose the orientation that marks V.

All unmarked sites have degree at most six. For an open chain
to fail it needs two distinct rim sites that are large or
meet a large face outside the rim. Only the marked position V
qualifies. This gives the common colour and the earlier repairs
restore a complete colouring. The same argument applies when
X is a pentagon or hexagon with P its only pentagonal neighbour,
provided X misses V and no other large face lies within three
steps of X.

**Obtaining the exterior from geometry.** More generally, remove
a nonempty patch in which each removed vertex belongs to a
connected triple of removed vertices. Suppose the ordinary
remaining graph cannot be coloured. Apply deletion and
restoration with no prescribed equalities. As in the two-gateway
argument, ignore deleted components of size one or two when
tracing the frontier. The original hole survives this step.

With no anchors, intermediate sites can be anywhere. Every
blocking endpoint must belong to the surviving exterior.
If there is a blocker, the two-gateway argument gives a nonempty
set of large exterior faces, each reaching at least two others
within two steps and having at least two neighbours shared with
other members of that set. Otherwise every survivor loses at
most one neighbour. Walking from the hole to a survivor then
forces an exposed anchor, impossible since none were prescribed.
Thus [the exterior is colourable](../MettapediaFourColor/LocalPortFloodExteriorField.lean)
whenever such a set is absent, in particular when at most two
large faces remain outside the patch.

**Checks and scope.** The [native applications](../MettapediaFourColor/LocalPortFloodGeometryFields.lean)
use the existing finite rim replies. Lean checks the positions
and reflection on the three layouts. The remaining
[gain problem](../MettapediaFourColor/LocalPortFloodAnchoredGain.lean)
can assume every large neighbour of a pentagon has a second
large face nearby or one of the pentagon contacts excluded above.
There is no bound here on the number of such surviving contacts.

### When two pentagons have common neighbours

The restriction on common neighbours in the preceding argument
can be dropped. A pentagon P with no pentagonal neighbour,
touching a large face V with no other large face within four
steps, now suffices. The two alternatives for the starting
colouring are unchanged.

Start again at a hexagon X two steps around P from V. This time
look only at the two faces flanking P around X. They touch P,
so they are hexagons. The other three petals may each be a five
or a six. In fact the [pivot argument](../MettapediaFourColor/LocalPortFloodPivotColour.lean)
just needs these two hexagonal flanks, X missing V, and no
large face other than V within three steps of X. A pentagon
could even touch P elsewhere.

* The cases 566666 and 566566 were settled above.
* For 565566 and 566556 the rim starts with 56, then uses one
  pair 55 and two single sixes. The ribbon rule applies.
* Turning through two petals and three rim positions takes
  566656 to 565666. The other cases are 565556 and 565656.

[Reflection](../MettapediaFourColor/LocalPortFloodFlipOrder.lean)
takes a strategy with anchor 0 for the reversed profile to one
with anchor 1 in the original. This changes the numbering in
which the same exterior is read. The colouring, its changes on
whole components, and the filling are transported together.

On the alternating ring write the three blocks as 012, 0ab, 0cd.
The two letters in each block differ and are nonzero. Any block
may be put first. Rename its letters 1 and 2, using the same
permutation everywhere. The 36 starts reduce to 14 representatives.
Five fill directly. Nine have short exchange strategies, including
012023031 which takes five turns in this construction.

**Computer checks.** Lean checks the eight layouts, finite words,
fillings, and all returns in 11, 28 and 31 exchange rows for
565556, 565666 and 565656 respectively. The
[Micromath challenge](../../../tools/fourcolor/micromath/embedded/README.md#choosing-an-origin-on-a-hexagon)
checks the split between direct fillings and starts of exchanges.
The [new residual statement](../MettapediaFourColor/LocalPortFloodPivotGain.lean)
still allows nearby large faces or pentagons at the pivot or
its flanks. Their simultaneous exclusion is open.

### When a large face touches both a pentagon and a hexagon

Walk around the large face V. Somewhere the neighbours change from
a pentagon P to a hexagon Y. Assume there is no other large face
within four steps of P. As before we need exterior fields, supplied
either by the single gaps or by the absence of a crowded cluster.
In particular [one large face with mixed neighbours](../MettapediaFourColor/LocalPortFloodMixedLink.lean)
suffices with no colouring hypothesis.

Read the neighbours of P in order as V, Y, X, Z, W.
Neither X nor Z touches V. If either is a pentagon, take it
as centre with P as a petal. Otherwise they are hexagons.
Centre the wheel at X. The two flanks of P are Y and Z,
so the earlier hexagon argument applies.

**Why the pentagonal centre works.** The short petal P sees two
sites of the outer rim. V is one of them. We can now insist that
either site we specify receives the common colour, without
limiting the other four petals beyond their sizes five or six.
The key is to [allow the same colour at unmarked sites](../MettapediaFourColor/LocalPortFloodTie.lean).
For example on 55556, positions 0 and 2 can be marked together
even if position 4 also receives their colour. An extra occurrence
of the colour need not have been forced in the exterior.

[Seven cyclic patterns](../MettapediaFourColor/LocalPortFloodAllShort.lean)
suffice. Number rim sites starting just before the first petal.
An anchor string lists the marked sites. For each string also
allow the image under reflection sending i to s minus i, modulo
the rim length.

| Petals | Anchor strings | s |
| --- | --- | --- |
| 55555 | 03 | 1 or 2 |
| 55556 | 03, 02 | 4 |
| 55566 | 025 | 3 |
| 56556 | 035, 04 | 1 |
| 56665 | 035, 357 | 0 |
| 56566 | 036 | 4 |
| 56666 | 0357 | 1 |

A five advances one rim site and a six advances two. Thus one
can check coverage by marking the two ends of each five and
comparing with the union of the listed choices. Only one
choice is used at a time. Reflection carries the whole exterior
and the entire history of changes. The proof of
[reconstruction](../MettapediaFourColor/LocalPortFloodPentagonPivot.lean)
returns a complete colouring.

**Computer checks.** Lean checks the seven patterns, the open
chain conditions and all returns in 40 additional exchange rows.
The [Micromath tests](../../../tools/fourcolor/micromath/embedded/README.md#allowing-additional-occurrences-of-the-common-colour)
cover entry to those exchanges or a direct filling. In the
[residual problem](../MettapediaFourColor/LocalPortFloodTiedGain.lean)
a large face with no second large face within five steps must
therefore have all pentagonal or all hexagonal neighbours.

### When two pentagons touch the same large face and each other

Suppose a pentagon P touches a large face V with no other large
face within five steps of V. As above, take exterior fields from
the single gaps or from the absence of a crowded cluster.
Pick either common neighbour Y. If it is a hexagon, the previous
argument applies. Here is why the other case works.

* Let Y be a pentagon. On the other side of the P–Y edge is
  a face X. It misses V. If X has size five it serves as the
  pentagonal centre with P as a petal.
* Otherwise X has size six. Put P and Y at positions 0 and 5
  around X, in either order. The flanks in positions 1 and 4
  both miss V. Indeed, the [short cycle argument](../MettapediaFourColor/LocalPortFloodMissingFlank.lean)
  would force a chord among the six neighbours of X. A pentagonal
  flank can therefore serve as the centre in the same way.
* This leaves the pattern **56ab65** around X, where a and b
  independently have size five or six. V must occupy the shared
  end of petals 5 and 0. Start the new rim there. This is the
  one position where a large face could obstruct a chain, and
  [every choice marks it](../MettapediaFourColor/LocalPortFloodDoubleWheel.lean).

| Petals | Marked positions |
| --- | --- |
| 565565 | 035 |
| 565665 | 036 |
| 566665 | 0357 |

For 566565 read 565665 backwards from position 0. The reflection
moves every exchange on the same exterior. These three finite
plays use 75 exchange rows in Lean, including the later replies.
The [Micromath checks](../../../tools/fourcolor/micromath/embedded/README.md#two-pentagons-at-a-common-seam)
cover direct fillings and entry to a play.

Thus [a single large face touching any pentagon](../MettapediaFourColor/LocalPortFloodJoinedCrowns.lean)
suffices without a colouring hypothesis. More locally, the
two-pentagon case needs only that P and Y each have no other
large face within four steps. In the [remaining problem](../MettapediaFourColor/LocalPortFloodJoinedGain.lean)
every pentagon touching V must see another large face within four
steps, or both common neighbours must themselves be pentagons
which each see another large face within four steps. The other
large faces may differ.

### Two layers around a large face

Let V be a face of size at least seven. Suppose there is no
other large face within five dual steps of V. Use the same
source of exterior fields as above. If the repair fails, the
first two layers around V satisfy the [following restrictions](../MettapediaFourColor/LocalPortFloodBelt.lean).

* Every neighbour S is a hexagon, by the preceding contact law.
* At distance two, call a site X shared if there are two
  different two-step paths from V to X. Every neighbour of
  a shared site is a hexagon. X itself can still be a pentagon.
* Every other site at distance two is a hexagon.

To see the second assertion, suppose X touches a pentagon.
The two paths give two hexagons S and Y around X. They touch
by the chord condition on quadrilaterals. The rim of the wheel
at X therefore has V at a seam between two hexagonal petals.
All other large faces are too far away to interfere. Start
reading the petals with a five just before a run of at least
two sixes. Count rim positions from zero, advancing one step
for a five and two for a six. The [same marks](../MettapediaFourColor/LocalPortFloodThirdProfile.lean)
catch **every** seam between two sixes in the chosen row.

| Petals | Marks | Petals | Marks |
| --- | --- | --- | --- |
| 56655 | 035 | 566555 | 035 |
| 56656 | 035 | 566556 | 0357 |
| 56665 | 035 | 566565 | 036 |
| 56666 | 0357 | 566566 | 0358 |
| | | 566655 | 0357 |
| | | 566656 | 0357 |
| | | 566665 | 0357 |
| | | 566666 | 03579 |

Ten rows reuse earlier plays. For 566555 and 566655,
37 of the 45 normalized starts fill directly and each of
the other eight takes [one exchange](../MettapediaFourColor/LocalPortFloodThirdTurns.lean).
The finite layout checks and word checks use computation.
[Micromath](../../../tools/fourcolor/micromath/embedded/README.md#marking-the-seam-between-hexagons)
checks the entry cases of these two plays. Lean applies the
plays to [the actual wheel](../MettapediaFourColor/LocalPortFloodTwoHexagons.lean).

For the last assertion take a site P with only one path
V–S–P. V and P must be opposite around S, since a shorter
arc gives adjacency or a second path. Write one half of
the link as P–X–Y–V. Then X is shared via S and Y, so its
neighbour P has size six. In particular, if V is the sole
large face and [any restriction fails](../MettapediaFourColor/LocalPortFloodBeltCrowns.lean),
the graph admits a Tait colouring without a prior colouring
hypothesis.

### Two directions into a pentagon

In the same spherical domain, suppose any two large faces are
at least six steps apart. **Two touching pentagons suffice for
a complete Tait colouring.** This includes a single large face
of arbitrary size. The separation gives the exterior fields by
the thinness criterion. There is also a local version with the
exterior fields supplied. It suffices that every large face
within three steps of one of the pentagons has no second large
face within five steps of itself.

Here is the obstruction to a failed repair. Call the pentagon P.

1. If a large face V is within two steps, the belt forces P
   to be shared and every neighbour of P to be hexagonal.
2. Otherwise the earlier open-chain argument on P requires
   two distinct rim sites S and T each touching a large face.
   Follow one path V–S–X–P. X cannot be shared, since then
   P would be hexagonal. In the hexagon S, V and X therefore
   lie opposite. The neighbours common to X and S are shared
   sites of V.
3. S and P must also be opposite in the hexagon X. Otherwise
   another common neighbour of S and P touches X by the square
   condition, giving P a shared neighbour. Each of the two faces
   flanking X around P now touches one of those shared sites.
   Thus [X and both flanks](../MettapediaFourColor/LocalPortFloodRaySpread.lean)
   are hexagonal.
4. The path through T must enter P at a different neighbour
   Y, nonadjacent to X. For two different large faces, equality
   or adjacency would connect those faces in at most five steps.
   For the same V, equality contradicts uniqueness of the middle
   site. Adjacency produces a five-cycle V–S–X–Y–T. The
   [short-cycle condition](../MettapediaFourColor/LocalPortFloodPrivateRays.lean)
   forces another common neighbour of X and V.

On a pentagon the two triples of neighbours cover all five
positions. For example, entering at 0 and 2 forces 4,0,1 and
1,2,3. There is no place for the second pentagon.
[Micromath checks this last implication and its converse](../../../tools/fourcolor/micromath/embedded/README.md#which-directions-cover-a-pentagon).
Lean supplies the directions from the actual embedding and
[recovers the colouring](../MettapediaFourColor/LocalPortFloodLargePair.lean).

A separate count applies to **each** V with no other large
face within five steps. If V has size d, Euler gives at least
d + 6 pentagons. At most d can be shared. Indeed orient a
link edge of V for each shared site on its opposite side.
[The oriented edge determines the site](../MettapediaFourColor/LocalPortFloodSharedCapacity.lean).
Thus failure leaves [at least six pentagons beyond distance two](../MettapediaFourColor/LocalPortFloodSixBeyond.lean).
They need not be distinct across different choices of V.
The [remaining gain problem](../MettapediaFourColor/LocalPortFloodRayGain.lean)
retains both conclusions. It still allows isolated pentagons
and clusters of large faces.

### Two neighbouring wheels at a distant pentagon

Suppose large faces are at least six dual steps apart. A pentagon
P with **no large face within three steps** now gives a complete
colouring. In particular this covers a sole large face four steps
away. The argument compares the reasons two different repairs
would fail. It needs a successful colouring from just one of them.

If two pentagons touch, the preceding argument applies. If P
shares two neighbours with another pentagon, use the earlier
fifth-seam repair. Otherwise take two consecutive hexagons X
and Y around P. Across their common edge, opposite P, is another
hexagon A. Indeed, a pentagon there would share X and Y with P.

1. Around X start the link at P. Only the opposite petal could
   also be pentagonal, giving 566666 or 566566. On either rim
   failure requires two **nonadjacent** sites touching large
   faces. For if all such sites touch one another, at most two
   consecutive ones are available. The two blocked ends must
   then use the two unmarked flanks, since an anchor and the
   opposite flank cannot touch. Reflecting the anchors moves
   the gap away from those sites. [One orientation works](../MettapediaFourColor/LocalPortFloodCliqueWheel.lean).
2. Call a face lit if it touches a large face. Mark each face
   that touches a lit face. The two nonadjacent lit sites S,T
   have to reach two distinct, nonadjacent marked petals of X.
   Otherwise the large faces are joined in at most five steps.
   If they are the same face V, a meeting gives a square with
   no chord. Adjacency gives a five-cycle through V. A chord
   would give a shorter connection or make S and T adjacent.
   The [required pentagonal centre](../MettapediaFourColor/LocalPortFloodShortReturn.lean)
   would touch V, contrary to its hexagonal belt.
3. P and its neighbours are too far away to be marked. Of
   the six positions around X only 2,3,4 remain. Hence the
   marked petals include 2 and 4. Position 3 must be unmarked.
   Indeed, any lit site there must equal or touch each of S,T
   by the preceding separation argument. Equality is impossible.
   The two squares then make it touch both 2 and 4. Since those
   are nonadjacent, it must touch X, too close to P.
4. In the link of X, A is one of 2 and 4. The same holds for
   Y. Thus A is marked, and the two middle positions from X
   and Y are unmarked. Look around A, starting with X,Y.
   A lit neighbour of A cannot equal or touch either X or Y.
   Its only places are 3 and 4, touching position 2 or 5
   respectively. Those are exactly the two middle positions
   just proved unmarked. [This is impossible](../MettapediaFourColor/LocalPortFloodIndependentOpening.lean).

```text
around X       P  Y  A  middle  other seam  neighbour of P
around A       X  Y  middle of Y  ?  ?  middle of X
```

[Micromath checks the two six-position calculations](../../../tools/fourcolor/micromath/embedded/README.md#two-wheels-at-a-shared-hexagon).
Lean establishes their geometric hypotheses and reconstructs
the winning colouring. More locally, in the [remaining gain problem](../MettapediaFourColor/LocalPortFloodFourthGain.lean)
every pentagon either has a large face within three steps or
has one within four which has a second large face within five
steps of itself. Nearby pairs of large faces can still obstruct
the argument.

### One large face of arbitrary size

[At most one face larger than six](../MettapediaFourColor/LocalPortFloodSoleLargeColour.lean)
suffices for a Tait colouring under the spherical, cubic, internal
six-connectivity and geometry assumptions above. There is no input
colouring, minimal counterexample or upper bound on the size of
the large face. With no large face use the five/six result. Here
is the argument with a single large face V of size d.

Euler gives d + 6 pentagons. Suppose all repairs fail. The belt
around V and the two-wheel result put every pentagon in one of
two places.

* At distance two, it sits across an edge between successive
  neighbours of V. Charge it to the first end of that oriented
  edge. No two such pentagons can use the same end.
* At distance three, a path V–S–X–P goes straight through both
  hexagons S and X. At each turn the next face occupies the
  opposite place of a six-cycle, so S determines P uniquely.

There are only d positions around V. Thus at least six positions
carry **both** charges. One suffices. At such a position S, call
the first pentagon A. Reading around S, the seam puts A next
to X. Around X start at P. S is at 3 and A is at 2 or 4.
Both immediate neighbours of P are hexagons. Reflect if needed.

```text
  around X       P  ·  A  S  ·  ·     rim anchors
                 5  6  5  6  5  6     0  3  5  7
                 5  6  5  6  6  6     0  3  5  8
```

Why mark position 5? It is the private site of S, occupied by V.
Indeed S is the only common neighbour of X and V. In the proof
that a stalled chain would have two exposed ends, a marked site
needs two petal contacts only **when it has no large face at or
beyond it**. This follows by inspecting the [loss at a free flank](../MettapediaFourColor/LocalPortFloodFreeHot.lean).
All the other marks have those two contacts. V itself is the
only possible obstruction, so it cannot block two distinct ends.
We obtain one actual exterior colouring with the chosen sites
equal, then [play the exchanges and restore the whole wheel](../MettapediaFourColor/LocalPortFloodAxialWheel.lean).

**Computer checks.** Name the first three colours 012. Of 27
starts on the shorter rim, 17 fill directly. Of 54 on the longer
rim, 19 do. [Micromath checks these entry tests](../../../tools/fourcolor/micromath/embedded/README.md#an-anchor-opposite-a-pentagon).
Lean checks the 14 and 71 exchange rows, including intermediate
words, and proves that a reply for the actual exterior exists at
each step. The two word calculations remain finite obligations.

The [remaining gain statement](../MettapediaFourColor/LocalPortFloodTwoLargeGain.lean)
can consequently assume at least two distinct large faces.
The local exchange itself is still applicable when other large
faces are present, provided the displayed geometry and exterior
fields hold and there is no second large face within five steps
of V. The count that supplies the geometry uses the single large
face assumption.


### Counting directions around several large faces

Assume distinct large faces have dual distance at least six.
Write h for their number and f for the number of pentagons
whose distance from every large face exceeds two. The [direction
bound](../MettapediaFourColor/LocalPortFloodDistantLimit.lean)
gives a complete Tait colouring whenever

```text
                  f + 12 > 6h.
```

For example, with two such large faces a single distant
pentagon suffices. No bounds on the two perimeters are needed.

Suppose the map has no colouring. The two-wheel argument now
works when **at most one** of a pentagon's neighbours is two
steps from a large face. Put that neighbour at 0, or pick any
origin if there is none. Positions 2 and 3 have clear flanks.
The common seam opposite the pentagon can itself be pentagonal.
In a five-cycle its only remaining position touches both of
the flanks. In a six-cycle either remaining position touches
one of them. In either case the obstruction on both wheels would
put a large face too close to a clear flank.

Thus every distant pentagon needs two different straight
approaches. They start at distinct directed edges leaving large
faces, since two opposite moves along hexagonal links are
determined by the first edge. Each remaining pentagon needs
one place at a seam, as in the one-face argument. A place cannot
be claimed twice. Two straight claims or two seam claims identify
the same pentagon, and a mixed claim permits the axial repair.

Let p count all pentagons and d sum the perimeters of the large
faces. We just proved p + f ≤ d. [Euler's identity](../MettapediaFourColor/LocalPortFloodDirectionBalance.lean)
gives p + 6h = d + 12. Subtraction gives the stated threshold.
The argument applies the earlier finite exchange checks. It adds
no new colouring tables.

### A pentagon across a seam supplies its own repair

Assume distinct large faces have dual distance at least six.
The [new wheel repair](../MettapediaFourColor/LocalPortFloodFlankColour.lean)
handles any pentagon within two steps of a large face. For a
proof by contradiction the belt result leaves just a pentagon
A across a seam between two hexagonal neighbours S and T of a
large face V.

Look straight across S from V to X. Only S can be adjacent to
both V and X. A second common neighbour would complete a square
and force a chord or a common neighbour of opposite points
within the hexagonal link. The belt makes X a hexagon. In the
link of S the seam puts A next to X. In the link of X put A
first and read towards S, reflecting if necessary.

```text
    A S                 tied rim positions
    5 6 5 6 6 6            0 2   6 8
    5 6 6 5 6 6            0 2 5   8
    5 6 6 6 6 6            0 2 5 7 9
```

These three lines suffice. A pentagon opposite S gives the
previous axial repair. Pentagons cannot touch one another in
an uncoloured example. Position 2 is V itself in all three
lines. It is the only possible obstruction, so the two ends of
a stalled chain cannot both be obstructed. This supplies one
exterior field with the marked sites equal. Other sites are
allowed to have that same colour.

**Computer checks.** [The three entry tests](../../../tools/fourcolor/micromath/embedded/README.md#an-anchor-beside-a-pentagon)
cover 459 words after naming the first edge. Lean checks
41, 61 and 46 exchange rows respectively, including intermediate
steps, and transports each strategy to the reflected wheel.

Consequently every pentagon in a surviving case is distant.
If d is the sum of the large perimeters, the [direction bound
and Euler](../MettapediaFourColor/LocalPortFloodPerimeterLimit.lean)
give d + 24 ≤ 12h. Since d ≥ 7h, at least five large faces are
necessary. In particular **up to four pairwise separated large
faces of any sizes** are covered. [The residual gain problem](../MettapediaFourColor/LocalPortFloodPressureGain.lean)
still includes nearby large faces and the remaining separated
cases.

### Two sites can borrow one colour

**[Separated large faces](../MettapediaFourColor/LocalPortFloodClusteredGain.lean).**
In the bridgeless spherical cubic setting with the stated geometry
and internal six-connectivity, suppose any two distinct faces of
size at least seven have dual distance at least six. Then the edges
admit a Tait colouring. There is no bound on the number of large
faces or their sizes. The proof needs no starting matching.

Assume failure. Euler gives a pentagon P. The belt and seam
arguments above leave P isolated and more than two steps from
every large face. If at most one neighbour of P sees a large face
within two steps, the [opening argument](../MettapediaFourColor/LocalPortFloodOneSpokeColour.lean)
already works. Otherwise pick such a neighbour X. The belt
forces a straight path P–X–S–V, with X and S hexagons and V
large. The neighbours of X other than P are hexagons. Each is
either S, adjacent to P, or adjacent to S and thus at most two
steps from V. For the last group the same distance test excludes
a pentagon. No second large face lies within three steps of X.

Delete X and its petals. In the eleven-site rim the private
position 6 is V. To use the existing wheel rule we need a
single colour on the five starred positions.

```text
     0*  1  2  3*  4  5*  6  7*  8  9*  10   (cyclic)
     --->      ------>    V  <-------    <--- 0*
```

Try to remove ordinary sites with at most four remaining
neighbour colours, counting the starred sites together.
The earlier planar extension argument restores these deletions.
In a stalled remainder, call a star at risk if it still sees
an ordinary vertex. Every unstarred rim site except V has
already gone. It loses two neighbours, or loses one and sees
two stars required to agree.

* Look at an end of the chain of risks. Across its free flank,
  a surviving ordinary neighbour would force a second risk
  there by the [cyclic neighbour argument](../MettapediaFourColor/LocalPortFloodOrdinarySide.lean).
  Hence the exterior triangle on that flank has lost its tip.
* This star has lost two petals, the free flank and the tip.
  Of its at most six neighbours, at most **one** remains
  besides its other flank. Away from V that flank has gone
  too. An ordinary survivor there would force a second survivor
  by the two triangles on its edge, a contradiction.
* [Peel from the gap](../MettapediaFourColor/LocalPortFloodOutward.lean).
  Stars 0 and 3 cannot be at risk. This clears 9 through 0.
  Only 5 and 7 remain possible, each with at most one neighbour
  besides **the same V**.

Keep one proper exterior colouring on the ordinary survivors.
At most three actual colours now forbid a choice at the stars.
[Give them all one remaining colour](../MettapediaFourColor/LocalPortFloodSharedColour.lean)
and restore the deleted sites. The existing wheel strategy
then fills the patch with actual component exchanges.

**Computer checks.** Lean checks the small cyclic orders,
the earlier repair lists and the geometric implications.
[Micromath](../../../tools/fourcolor/micromath/embedded/README.md#two-sites-one-common-neighbour)
checks the last conflict implications and spare colour rule.
No new list of wheel replies is required. The argument leaves
open maps with two large faces at distance at most five.

### Every pentagon must approach a pair

Use the same geometry, allowing large faces to touch. Assume a
proper exterior field is available for each wheel. The single-gap
fields of the residual problem supply this. Alternatively the
[uncrowded condition](../MettapediaFourColor/LocalPortFloodCrowded.lean)
suffices without starting fields.

Suppose there is no Tait colouring. [Every pentagon P](../MettapediaFourColor/LocalPortFloodClusterCover.lean)
has a large face V within four steps and a **different** large
face within five steps of V. In fact **every** large face within
three steps of P has such a companion. Large means size at least
seven. All distances are in the dual graph.

To see why, place V more than five steps from every other large
face. The two-layer argument already excludes a pentagon next to V.
A pentagon at distance two must occupy a shared site. Pick one
of its approaches V–S–P. Straight across S from V lies X. Read
the six petals of X starting at S.

    Position       0   1   2   3   4   5
    Petal          S   P   6   ?   6   ?
    Size           6   5   6  5/6  6  5/6

We can reverse the reading to put P first after S. Both wings
1 and 5 are shared sites. **Their neighbours are hexagons**, so
2 and 4 are forced. If 3 is a pentagon, both its common neighbours
with X are hexagons and we have the axial repair. If 3 is a
hexagon, all pentagons on this wheel are separated, and the
flank repair works. [This argument](../MettapediaFourColor/LocalPortFloodBeltPentagon.lean)
uses no assumptions on other neighbours of P.

At distance three the [straight approach](../MettapediaFourColor/LocalPortFloodShortApproach.lean)
P–X–S–V now has only hexagons on the other five petals of X.
The petals next to S cannot be pentagons by the previous step.
The two petals next to P are forced by the hexagonal link at S
and the shared sites. Apply the common-colour repair above.

If P has no large face within three steps, the earlier
[fourth-step fork](../MettapediaFourColor/LocalPortFloodFourthFork.lean)
supplies the pair. This proves the claim without any induction
hypothesis. It permits arbitrary clusters elsewhere on the map.

There is also a [wheel consequence](../MettapediaFourColor/LocalPortFloodSpokeWheel.lean).
Opposite **each** neighbour S of a solitary V is a hexagon X
surrounded entirely by hexagons. Thus if every hexagon must
touch a large face, every large face must have a companion.
The latter implication uses the extra condition explicitly.
The residual theorem assumes no such condition. The remaining
problem is to obtain a gain when close pairs cover all pentagons.

### All original five/six spheres

The [source theorem](../MettapediaFourColor/LocalPortFloodOriginalSource.lean)
`FourColor.NativeFiveSixComplete.colourable` takes a finite connected
simple graph, a cyclic rotation at every vertex, Euler characteristic
two, triangular faces and vertex degrees in {5, 6}. It gives a proper
four-colouring for **every order**.

Pass to the actual cubic dual. Its face sizes are the original degrees.
The [cyclic connectivity theorem](../MettapediaFourColor/NativeFiveSixDual.lean)
excludes a cut of fewer than five edges with a cycle on each side.

* If a cyclic five-edge cut leaves at least six dual vertices on
  **each** side, use the [two shore fields](../MettapediaFourColor/NativeFivePortSourceColouring.lean).
  Each side supports at least eight of the same ten types of
  ordered boundary word. Choose one common type and glue the
  actual colourings edge by edge.
* Otherwise the dual meets the internal six-connectivity condition.
  With n dual vertices and f faces, cubicity and Euler give
  `2f = n + 4`. Counting the darts gives `5f ≤ 3n`, so n ≥ 20.
  Cyclic connectivity excludes triangles and quadrilaterals here.
  [The wheel argument](../MettapediaFourColor/LocalPortFloodOriginalOrbits.lean)
  now applies without a supplied colouring or a smaller-map premise.

Both constructions give a Tait colouring on the same dual rotation.
Integrating the edge differences returns a single proper colouring
of the original graph. This proves the source result independently
of the earlier induction on auxiliary maps with ears. The open ear
lemmas concern that specific reduction.

**Checks.** Lean audits both branches in the dependencies of the
final theorem. The finite cap and wheel strategy checks remain
computer-assisted. Micromath checks selected component laws and
bounded constructions. This is a Lean proof of the whole class.
It does not settle geometric supply on arbitrary triangulations.

### Cutting without raising a degree

[FourCycleDescent.colourable](../MettapediaFourColor/FourCycleAssembly.lean)
extends the source theorem to **all finite connected simple spherical
triangulations of maximum degree six**. Only the upper bound is needed.
Here is the induction on the number of darts (directed edges).

1. At most four vertices can be coloured separately. A clique separator
   of size at most three gives smaller induced pieces. Match the colours
   of the shared clique by one permutation on a complete colouring.
2. With no such separator, a larger sphere has minimum degree four.
   At degree four the neighbours form a square in cyclic order.
   A chord would give a separating triangle through the centre.
3. At any induced square, cut along it and try **both diagonals on
   each side**. Each filled side is a smaller simple spherical
   triangulation. Each boundary vertex lost at least one incident edge
   on the discarded side and gains at most one diagonal. No degree
   can increase. This is the [degree estimate](../MettapediaFourColor/FourCycleDegreeDescent.lean)
   that permits all four recursive calls.
4. Write colours as pairs of bits and read successive differences
   around the square. Up to renaming the three nonzero differences,
   the relevant words are `aabb`, `abba` and `abab` with `a ≠ b`.
   The two diagonals give the first or third and the second or third,
   respectively. If both yield only the third, a noncrossing Kempe
   pairing joins adjacent positions. Swapping that component gives
   the first or second. Each side now has at least two of three
   [joint types](../MettapediaFourColor/FourCycleKempeStates.lean).
   Their intersection gives a whole colouring on each side.
   Align all four vertices at once and glue.
5. The remaining degrees are five and six. Apply the source theorem.

The induction also works with a different final step. Its
[remaining graphs](../MettapediaFourColor/FourCycleCore.lean) have no
small clique separator or induced square, minimum degree at least five
and a vertex of degree at least seven. Their vertices inject back into
the input with each degree bounded by its original value. This last
case is open in general.

The [assembly theorem](../MettapediaFourColor/FourCyclePieces.lean)
allows different maximal pieces in one sphere. Each may be small,
have maximum degree six, have all degrees even or be a capped
antiprism. The degrees are measured inside each piece. There is no
upper bound on the degree after gluing. The argument uses the
Gonthier–Emery Kempe machinery and inherits the computer-assisted
steps of the five/six result.

### A joint choice across a pentagon

Take a simple triangulated sphere of minimum degree five. Cut along
an induced pentagon with no common neighbour of degree five. Suppose
we can colour every sphere with fewer darts whose vertices inject
back into this sphere with no increase of degree. Then we can
[colour the original sphere](../MettapediaFourColor/FiveCycleDescent.lean).
The point of the degree condition is that a bound on the number of
large vertices survives every recursive call.

**What crosses the cut?** Number the rim vertices cyclically and
label the edge from i to i+1 by i. Write colours as pairs of bits.
The five edge differences are nonzero and sum to zero. Consequently
each of the three nonzero differences occurs an odd number of times.
The multiplicities are 3, 1, 1. Draw an edge between the two singleton
positions. This gives a graph on five positions for each shore, with
an edge for each pattern realized by a *complete* colouring of that
shore. A common edge lets us name the differences alike, translate
one vertex colour and glue the two whole colourings.

Use subscripts modulo five. The ten edges have two forms.

    A_i = {i-1,i}       three rim colours, i alone in its colour
    B_i = {i-2,i+1}     four rim colours, i-1 and i+1 alike

The following facts drive the argument.

1. **Cone.** Capping either shore by a vertex joined to all five
   ports gives a smaller sphere. The new vertex can map to a vertex
   on the discarded side and each port loses at least one neighbour
   there. The cap colour is absent from the rim, so each support
   contains some A.
2. **Balance.** Hold one singleton at i. The other four positions
   pair without crossing in the complementary two differences.
   Switching the pair through the other singleton moves it to a
   neighbour in that four-cycle. Thus every active position has
   incident edges at both odd and even offsets among 1,2,3,4.
   This uses the Gonthier–Emery [Kempe matching machinery](../MettapediaFourColor/FiveCycleBalance.lean).
3. **One ear.** Write F_i = {A_i,B_i,B_(i-2),B_(i+2)} for the
   patterns with i alone in its colour. If one shore misses F_i,
   the opposite shore has at most three neighbours at i. Otherwise
   the two diagonals from i fit the first shore's degree budget,
   and colouring this fan realizes F_i. On the opposite shore a
   B_i colouring then has at most two colours among the neighbours
   of i. Switch i alone to the spare colour. This gives A_(i-2)
   or A_(i+2).
4. **Two ears.** If the first shore misses both F_(i-1) and F_(i+1),
   identify the two ears on the other side. Their cone degrees are
   at most four. The [flip and fold](../MettapediaFourColor/PairHoleBound.lean)
   give a merged degree at most 4+4+1−4 = 5. All remaining degrees
   respect their budgets. A parallel edge can be handled by
   [splitting the digon](../MettapediaFourColor/DegreeParallel.lean).
   The resulting colouring agrees at i−1 and i+1, so it realizes
   one of {B_i,A_(i-2),A_(i+2)}.

**Why must the two support graphs meet?** Suppose they share no
edge. Each has at least three active positions. At every position
active in both, balance forces each graph to take exactly two edges,
one of each offset parity, exhausting all four.

* Three active positions force a triangle. Its positions must be
  consecutive by balance. Rotate them to 0,1,2. Its edges are
  A_1,A_2,B_4, and it misses F_3 and F_0. The two-ear rule forces
  the other support to meet this very triangle.
* If each has four active positions, the inactive positions must
  differ since a shared active position needs four neighbours in
  the union. At each of the three shared positions, the edge to a
  position unique to one graph must belong to that graph. Its
  degrees would therefore sum to 2+2+2+3, an odd number.
* If one has four and the other five, rotate the missing position
  to 2. In the first graph the even offsets at 0 and 3 force edges
  04 and 30. The odd offset at 1 forces 14. Completing degree two
  forces 13. These are precisely F_0. The second graph misses F_0,
  so the one-ear rule converts B_0 in the first into A_2 or A_3,
  both incident to the missing position.
* If both use all five positions, each graph takes exactly one of
  A_(i+1),B_(i+2) and exactly one of A_i,B_(i-1) for every i.
  Hence membership of A_i is invariant under a shift by two. Each
  graph has an A by the cone rule and thus contains all five.

Every case contradicts disjointness. Lean checks the
[choice](../MettapediaFourColor/FiveCycleChoice.lean) by propositional
reasoning and proves the geometric moves and reconstruction.
[Micromath](../../../tools/fourcolor/micromath/embedded/README.md#square-and-pentagon-shore-choices)
checks the finite choice separately. A pentagon already filled by
one vertex need not give two strictly smaller cones. Finding progress
in the remaining geometry is a separate problem.

### One large vertex per piece

**[Source theorem](../MettapediaFourColor/ShortBoundaryAssembly.lean).**
A finite simple graph with a connected spherical triangular rotation
is four-colourable if at most one vertex has degree above six.
There is no bound on that degree. More generally, each maximal
piece after clique separation can have its own exceptional vertex.
Pieces of at most four vertices, even-degree pieces and capped
antiprisms are also permitted.

The upper bound survives the triangle, square and pentagon cuts because
two different large vertices in a recursive problem would need
two different large vertices in the input. All recursive calls
decrease the actual dart count. Suppose a smallest failure remains.
It has minimum degree five, no separating triangle, no chordless
square, and every induced pentagon surrounds a degree-five vertex.

**Why does the wheel theorem now apply?** In the cubic dual take
a set of faces of the triangulation on one side of an edge cut.
Mark precisely the primal edges that separate the two sides. There
are an even number of marks at every vertex, since going around it
returns to the starting side.

* If two marks turn along two sides of a triangle, toggle the
  triangular face. This removes two marks and adds at most one.
  Every triangle really is a face by [absence of a separator](../MettapediaFourColor/ShortBoundaryAtom.lean).
* If no such turn exists and at most five marks remain, follow
  the marks without immediately reversing. One cannot close in
  three steps. A four-step return needs a chord and would give
  a triangular turn. With just five available edges the walk
  therefore closes as an [induced pentagon](../MettapediaFourColor/ShortBoundaryRing.lean).
  Its five triangular faces toggle the five marks away together.
  Every spoke occurs twice and cancels.

With at most four marks the pentagon case cannot arise.
A nonzero even boundary needs at least three edges, so at most
two face toggles suffice. With five marks at most five suffice.
Two face selections with the same boundary agree up to exchanging
the sides, by connectedness of the dual. Thus one side really has
at most two or five vertices of the cubic graph respectively.

A side with at most two vertices has no cycle. This proves
[internal six-connectivity](../MettapediaFourColor/ShortBoundarySix.lean)
in the exact form used by the wheel argument. The dual face lengths
are the original degrees. Apply [the single large face construction](#one-large-face-of-arbitrary-size)
and integrate its edge colours back on the original triangulation.
The proof inherits the finite wheel reply checks. No enumeration
of spherical maps or upper bound on their order is needed.

This argument starts from a degree restriction on the input.
It differs from excluding a least counterexample among *all*
planar maps, where recursive calls may increase degrees.
The new induction leaves capped pieces with two or more large
vertices open. The separated-face result applies at the reduced
stage. A distance bound on the initial sphere need not survive
the insertion of a diagonal.

### A straight return to a five

Follow sixes straight ahead from a vertex of degree five. What if
the path comes back to a neighbour of its starting point? Under two
short distance tests we can contract the entire row together, then
restore it from **one** colouring. There is no upper bound on the length.

```text
        u0     u1               un
       /  \   /  \             /  \
      A----t1-----t2-- ... --tn----B
       \  /   \  /             \  /
        v0     v1               vn

      B is also adjacent to A.
```

**Recognition.** Work in a finite connected triangular sphere of
minimum degree five with facial triangles, a chord in every four-cycle
and a degree-five centre in every induced pentagon. Look for an induced
cycle `A,t1,...,tn,B,A`, with `n ≥ 4`. Its vertices at cyclic distance
at least three must have no common neighbour. At each `ti` require
degree six and a straight passage, meaning that its predecessor and
successor have no other common neighbour. For even `n` the degree of
`B` is unrestricted. For odd `n` require straight passage at a six-valent
`B` as well. [Run](../MettapediaFourColor/StraightRun.lean) encodes
these tests. They do not mention the colours.

**One smaller map.** Write `t0 = A`, `t(n+1) = B`. Each forward edge has
two triangle tips `ui,vi`. Both are off the cycle. A tip shared by
consecutive edges would bend the passage, and one shared farther along
would give a forbidden shortcut. The [recognition proof](../MettapediaFourColor/StraightRecognize.lean)
also handles the short distances across the closing edge. Simultaneously
contract each three-vertex star `{ti,ui,vi}` for `0 ≤ i ≤ n`. The regions
are disjoint disks. The planar quotient has strictly fewer darts. At a
reference minimal counterexample the existing smaller-map argument
therefore supplies a complete colouring.

**The hand calculation.** Keep the colours off the row. Each pair of
tips now has one colour `xi`. Successive colours differ because at least
one rail edge survives between successive stars. Give `A` any colour
`a` different from `x0` and the colours of its other two neighbours
`B,Z` behind the row. Write `b,z` for their colours. Use bitwise XOR on
the four colours and set `c = a XOR x0`.

* Arriving at the next vertex, avoid the previous row colour and both
  side colours `xi,x(i+1)`. While the row stays forced, its colour
  at position `i` is `xi XOR c`. Indeed, if the three forbidden colours
  differ, the fourth is their XOR.
* When `xi XOR x(i+1) = c`, the previous colour is already forbidden
  by the sides. Both remaining colours are possible. Once two endings
  are possible, either new colour allowed by the next sides differs
  from at least one of them. Thus each new ending has a **whole**
  compatible prefix, and at the end one can avoid `b`.
* Hence [failure](../MettapediaFourColor/StraightRow.lean) requires
  both no such repeated difference and `b XOR xn = c`. Together they
  are also sufficient for failure at this fixed start.

Without a repeat, the side colours alternate between the pair
`{a,x0}` and its complement. At even length failure would put `b`
inside that pair, impossible since `A` sees `B` both before and after
contraction. At odd length the two back edges to `Z` force `x0,b,z`
all different. Thus failure forces `xn = z`. Straightness at `B`
joins `Z` to a last tip and rules that out. This proves
[exclusion](../MettapediaFourColor/StraightExclude.lean) in the reference
minimal-counterexample setting. It does not assume smaller-map
colourings for arbitrary sign fields.

**When the end turns.** There is another way to free a row. On the
quotient choose a nonzero difference `d ≠ c`. Take one entire connected
component of the edges of difference `d` meeting a contracted star
but missing the first star and both back neighbours. Exchange its two
colours. If both assignments failed, alternation would keep each side
colour in its original pair. The exchange moves a touched colour to the
other pair. Thus [one of the two assignments works](../MettapediaFourColor/StraightExchange.lean).
A [permanent obstruction](../MettapediaFourColor/StraightLocked.lean)
must connect every such station to an anchor for both differences,
for every quotient colouring and every legal start. The existence of
a suitable return or an escaping component on every remaining sphere
is open.

Run `python3 -B tools/fourcolor/constructive/straight_return.py` from
the repository root. The [three examples](../../../tools/fourcolor/constructive/straight_return.py)
check the rotation links, short cycles, contractions and complete
colourings. The even example goes from 39 vertices to 29 and the odd
one from 65 to 45. A 37-vertex example has five intermediate sixes and
ends at a ten. Its selected colouring on 25 vertices cannot lift with
the exterior fixed. Swapping 0 and 2 on a three-vertex component gives
the row `323023`. These are executable examples. Lean proves the
general implications. [Micromath](../../../tools/fourcolor/micromath/embedded/README.md#colour-differences-on-a-straight-row)
checks the finite palette identities.

### Three paths at a five beside a six

Take adjacent vertices A and Y of degrees five and six. Remove them,
keeping the rest of the map. Read the seven sites on the boundary.

```text
        u ----- j
       / \     / \
      w---A---Y---b
      |  / \ / \ /
      z-----v---k

      A sees u,v,z,w and Y.
      Y sees u,j,b,k,v and A.
```

[The link proof](../MettapediaFourColor/StraightContact.lean)
finds this order at **every** such edge in the triangular geometry
above. Contract the stars centred at A and Y with leaves `u,v` and
`j,k` respectively. A proper colouring of this smaller map gives
a proper exterior colouring with both pairs equal. The quotient is
also exactly what one gets by [identifying those pairs](../MettapediaFourColor/StraightProject.lean)
after deleting the centres.

**Question.** Release both equalities. Can we restore the centres
after any number of whole-component exchanges, if we fix one
partition of the four colours into two pairs? We may use either
pair, repeatedly, and choose the partition to suit this colouring.

**Answer.** If this works, at most **one** exchange already works
on the quotient. It can leave all four paired sites fixed. To
decide the question without searching any sequences, try a direct
fill first. If it fails, run three connectivity tests.

Here is the calculation. Each centre has at most three different
colours among its exterior neighbours. Failure means both lists
consist of the same single colour. Thus the two exterior triples
are identical. Reflect across the line AY if necessary
and name the colours so that the boundary reads

```text
      u j b k v z w       both centres need 3
      0 2 1 2 0 1 2
```

All three questions concern this **same exterior colouring**.

1. Does b reach either u or v through colours 0 and 1?
2. Does w reach either j or k through colours 2 and 3?
3. Does b reach z through colours 1 and 3?

A missing path suffices. For test 1 swap the 0,1 component of b.
It misses z too, because z touches v. Give A colour 3 and Y colour
1. For test 2 swap the 2,3 component of w. Give A colour 2 and Y
colour 3. For test 3 swap the 1,3 component of b. Give A colour 3
and Y colour 1. In all three cases the component misses both paired
sets, so it [lifts unchanged](../MettapediaFourColor/StraightLift.lean)
through the identification.

**Why all three paths suffice to block a split.** In any proper
recolouring that keeps each vertex in its designated pair, an edge
inside one pair forces its ends to switch together. The same holds
along a path in that pair.

* With pairs 01 and 23, A sees both 0 and 1 on vz. Y sees both
  through test 1. Test 2 supplies a third common forbidden colour
  at w and one of j,k.
* With pairs 02 and 13, A sees both 0 and 2 on uw, and Y sees both
  on uj. Test 3 keeps z and b equal.
* With pairs 03 and 12, A sees 1 and 2 on zw, Y sees both on jb,
  and both see u.

The centres have at most the same one colour left. This proves
[the obstruction](../MettapediaFourColor/StraightSealed.lean)
even for a final assignment with no history supplied. The
[exact equivalence](../MettapediaFourColor/StraightSplit.lean)
relates that assignment, actual exchanges and one complete
reconstructed colouring. In a reference least counterexample the
smaller-map argument supplies a quotient colouring. At every such
contact [every quotient colouring](../MettapediaFourColor/StraightAllContacts.lean)
must pass all three path tests in its own orientation. This does
not supply a common colouring across different contacts.

**Why changing the split matters.** There is a 17-vertex sphere
with a 13-vertex quotient on which every pair of colours gives a
connected subgraph. Every exchange there merely permutes the
palette. No number of quotient exchanges can repair this start,
even with changes of split. Yet on reopening the pairs, two
exchanges suffice. In the example the removed centres are a,c.
Swap 0 and 2 on b,f,h. In the resulting colouring swap 1 and 2
on b,g. Fill a,c with 2,3. Reading a through q gives
`21301020123230301`. The two steps overlap at b.

Run `python3 -B tools/fourcolor/constructive/three_paths.py` from
the repository root. The [replay](../../../tools/fourcolor/constructive/three_paths.py)
checks the spherical rotation and the match with the explicit Lean
graphs. Lean checks the projection, [six spanning trees and the
permanent quotient obstruction](../MettapediaFourColor/StraightFrozen.lean),
[the three paths, both complete components and the filling](../MettapediaFourColor/StraightUnfold.lean).
[Micromath](../../../tools/fourcolor/micromath/embedded/README.md#three-paths-at-a-five-beside-a-six)
checks the three finite colour arguments.

A **second contact** a,d on the same sphere needs three exchanges
when both pairs may separate. Keeping the closer pair equal after
each exchange prevents success. Keeping the farther pair equal
allows success in four. These last distances and the rotation
check are program results. Both examples concern particular starts.
The general problem of choosing a successful sequence when the
split may change remains open.

### Four tips on reopening

Suppose a colouring of the contracted sphere above is **stationary**.
By this we mean that no one whole-component switch changes whether
any two vertices have the same colour. Equivalently, for each pair of
colours all vertices in the pair are connected to one another within
it. Otherwise we could switch the component of just one of two
disconnected vertices. Conversely, an exchange on a connected pair
acts as a palette permutation.

Suppose also that the centres cannot be filled directly. Use the same
boundary names and colours as above. Open both pairs. At each of the
four tips u,v,j,k ask either to stay or to switch within a chosen
split. Which requests can be met **together** by actual exchanges?

| Split | Restrictions on the switches | Number of choices |
| --- | --- | ---: |
| 01 and 23 | None | 16 |
| 02 and 13 | u agrees with j, v agrees with k | 4 |
| 03 and 12 | j agrees with k | 8 |

**Why the list is exact.** In the exterior keep only the edges whose
ends belong to the same pair of the split. Count components, including
isolated vertices. A component missing all the tips survives intact in
the quotient. By stationarity it must contain its whole colour pair.
The only pair missing both tip colours 0 and 2 is 13, represented by b.
This gives short lists of representatives.

* For 01 and 23 use u,v,j,k.
* For 02 and 13 use u,v,b. The edges uj and vk already join the
  other two tips to their representatives.
* For 03 and 12 use u,v,j. The path jbk accounts for k.

That gives at most 4 + 3 + 3 components. For the reverse inequality,
write n for the number of exterior vertices. Removing two adjacent
vertices of degrees five and six deletes ten distinct edges from a
triangulated sphere. Thus the exterior has 3n − 10 edges. Each belongs
to exactly one of the three splits. Each edge can reduce the component
count by at most one, starting with n isolated vertices in each split.
We get at least 3n − (3n − 10) = 10 components in total.

All three bounds are tight. No two representatives in any list are
connected. A switch keeps the graph of its split unchanged. Thus we
can [schedule the switches](../MettapediaFourColor/StraightRequest.lean)
once per requested component, in any order, with at most four moves.
The same reasoning proves necessity even for arbitrarily long sequences.

[The sphere theorem](../MettapediaFourColor/StraightControl.lean)
uses the edge count with the two deleted sites retained as isolated
vertices in each split, adding six to both totals. At every such contact
in a [reference least counterexample](../MettapediaFourColor/StraightTipControl.lean),
each smaller colouring either admits a change of equality pattern on
the quotient or gives this exact control on reopening.

**What the four tips leave out.** On each of the two starts in the
[17-vertex replay](../../../tools/fourcolor/constructive/three_paths.py)
all 16 choices in the first row work, yet none fills the centres.
The switches also move colours at other sites. The table controls only
the four tips. To restore the centres the next split has to use the
new connections in the resulting exterior.

### Five switches and a count

Keep the same five beside a six. Start with **any** colouring of the
contracted map. Open both pairs. Either we can finish in at most five
whole-component switches, or we can get back to the same smaller map
in exactly five with the four contracted tips restored and the agreement
at the other three sites reversed. The new colouring cannot be a
permutation of the old one. This [alternative](../MettapediaFourColor/StraightAlternativeReading.lean)
also works when the smaller colouring is stationary.

**How to check it by hand.** Fill immediately if possible. Otherwise
use the normal form above, with the rim read as `u j b k v z w`.
In the following table `bz/13` asks whether a path of colours 1 and 3
joins b to z. When the answer is no, swap those colours on the
component of the **first** letter and fill A and Y as shown. When
the answer is yes, take the indicated switch instead and go down
one row. Always recompute connectivity in the new field.

```text
rim       path     no       A Y      yes       new rim
0212012   bz/13    b/13     3 1      v/02      0210212
0210212   zu/01    z/01     1 3      w/23      0210213
0210213   vu/02    v/02     2 3      b/13      0230213
0230213   wv/23    w/23     3 1      z/01      0230203
0230203   bw/13    b/13     1 3      v/02      0232023
```

Why are the yes switches so specific? Two paths using disjoint
colour pairs cannot link alternating points of a disk boundary.
The five paths down the table separate, in order,

* v from u in 02,
* w from j and v in 23,
* b from z and w in 13,
* z from u and k in 01,
* v from u in 02.

Adjacent rim vertices belonging to the chosen pair move together.
For example the first v switch takes k with it. The last v switch
takes both k and z. On a no branch other sites may move too. On
the second row, swapping through z can move b and k together, but
neither can take colour 3. A still has colour 1 available. The other
rows can be checked in the same way using just the two neighbour
lists. The [disk construction](../MettapediaFourColor/StraightWindowDisk.lean)
justifies the order, the [five moves](../MettapediaFourColor/StraightFiveMoves.lean)
keep one actual field, and [refolding](../MettapediaFourColor/StraightRefold.lean)
gives the new colouring. At first b agrees with z. At the end it
agrees with w instead.

**Why counting helps.** Fix the palette names and one exterior Kempe
class. Count actual colourings with boundary `0212012` and those
with boundary `0232023`. Among the former, every start with no
completion in at most five switches must follow the yes column.
No two such starts give the same result. [Undo](../MettapediaFourColor/StraightRewind.lean)
the switches in reverse order, using the same roots and colour
pairs. A switch preserves its own two-colour components. The same
argument in the mirror image with 1 and 3 exchanged bounds failures
in the other direction. Thus the surplus on either side is a lower
bound on how many starts on that side can finish within five moves.

This [count](../MettapediaFourColor/StraightBalance.lean) works in
every family closed under exchanges. An [imbalance](../MettapediaFourColor/StraightBalanceGain.lean)
supplies strict gain in the original problem. A [least counterexample](../MettapediaFourColor/StraightOppositeReadings.lean)
would have a smaller colouring at each such contact and exact
balance within every class. We have no general argument forcing an
imbalance, or guaranteeing a finish when the counts agree.

**Two checks of the limits.** Run
`python3 -B tools/fourcolor/constructive/five_switches.py`.
The [replay](../../../tools/fourcolor/constructive/five_switches.py)
uses two rotations and two stationary starts. A stage may switch
any union of components of one colour split.

| Vertices | Fewest switches | Fewest stages | Table result | Paired counts |
|---:|---:|---:|---|---:|
| 17 | 3 | 3 | Fill on move five | 1 and 2 |
| 21 | 3 | 2 | Reverse the reading | 7 and 1 |

The counts use one representative per palette orbit in the opened
class, omitting the two isolated centres. Each counted row uses three
distinct colours, so the three names fix a unique representative.
All palette permutations are available by switching entire pairs,
and the two isolated vertices of the Lean representation contribute
the same factor of sixteen on both sides. On the second example the
returned colouring admits changes on the smaller map, yet no sequence
there can fill by direct lifting. Reopen the pairs and three switches
suffice again. These distances are program checks. The
[Micromath replay](../../../tools/fourcolor/micromath/embedded/README.md#five-switches)
checks the ten colour rules separately from the geometry.

### Three switches to line up a six

Where does the starting colouring of the contracted map come from?
Suppose a six h has two neighbours of degree five that are not
opposite. Number its rim 0 through 5 in order so that one five is
at 0 or 3 and another is at 1 or 4. Start with **any** colouring
off h. In at most three switches there, either h can be filled or
one of two axes lines up. An axis through i lines up if the two
sites one step either way agree, and the two sites two steps away
agree. The ends i and i+3 need not agree.

With all four colours present, both ends are unique. So the
**same** exterior gives a single conflict at either chosen end
by copying its colour to h. Use the end of degree five. Opening
that vertex too leaves the two equalities needed to contract the
pairs. The [next five switches](#five-switches-and-a-count)
can now be used. The [combined theorem](../MettapediaFourColor/StraightAxisPlay.lean)
keeps the intervening fields. The [graph application](../MettapediaFourColor/StraightAxisGain.lean)
can start at any spoke given a single defect on every edge.
It gives a strict gain or two distinct readings on the quotient.
A different reading alone gives no strict gain.

**The three-switch rule.** Rank a proper rim zero if a colour is
free or axis 0 or 1 lines up. Rank it three if the even sites
agree, the odd sites agree, or both 0 and 1 agree with their
opposites. Of the rest, rank it one if any four consecutive sites
alternate between two colours, or if 2 agrees with 5 and either
0 or 1 agrees with its opposite. All others have rank two.

Name colours by two bits. A nonzero difference d pairs each colour
with its bitwise XOR with d. Call the gap after i a turn if the
pair changes there. For the indicated turn i, planarity supplies
a second turn j that cuts the rim into two arcs with no component
of either pair crossing between the arcs. Use the digit in column
j as the root r. A dash means that j is not a possible second turn.

```text
rank    rim       d  i     root for j = 012345
 1      010123    2  3                  533-44
 1      010231    3  2                  22-334
 1      012032    2  0                  -1-00-
 2      010213    3  0                  -10-0-
 2      012103    2  0                  -11200
 2      012132    1  1                  --20-0
 3      010203    1  2                  ---311
 3      012013    1  1                  --2-00
```

For each digit mark the sites on the root's arc in the root's
colour pair. Each is the root or a neighbour, so **exactly**
those sites meet its component. Switch the whole component and
read the lower rank. For example, in the first row with j = 1,
the arc from gap 1 to gap 3 contains 2 and 3. Only 3 belongs
to the pair 1,3. Its switch gives `010323`, aligned on axis 1.

Up to renaming there are twenty proper full words. Two are
already aligned, `010232` and `012321`. The table covers the
rest using the identity, the half turn and the two reflections
taking t to 1−t or 4−t modulo six. Lean checks
[existence of a rule](../MettapediaFourColor/LocalPortAxes.lean)
on normalized words and transports the choice back. The
[Micromath replay](../../../tools/fourcolor/micromath/embedded/README.md#two-axes)
checks the displayed strategy.

**Can we prescribe the first axis?** Yes for consecutive fives
at 0 and 1 if we start with a single conflict at spoke 3.
Here the preliminary route may use the exterior of the triangle
h,0,1. Its length is unbounded by this argument. Work in the one
orbit of the starting field for that exterior. Suppose there is
no complete colouring in it. Write Xᵢ for the number of fields
with just the conflict at spoke i and S for their sum. Write B
for the number proper off h with axis 0 aligned, counting all
four possible labels at the isolated h.

```text
42 B + 4 S = 28 (X₀ + X₃)      six-site reflection identity
         S = 7 X₀              consecutive fives
       6 B = 4 X₃              substitute and cancel
```

The first equation follows by summing
[thirteen signed tests](../MettapediaFourColor/LocalPortReflection.lean).
Their weighted sum on a full word is 168 for alignment (zero
otherwise), less 28 for each unique end, plus four for every
unique site. Each test sums to zero by
a component switch on alternating pairs. A unique site yields
one opening for every four free hub labels. For the second
equation the five-site counts give X₀ = X₁ and the triangle
and hexagon identities give X₃ + X₄ = 2 X₀, 2 X₂ = 2 X₀ + X₄
and 2 X₅ = 2 X₀ + X₃, hence X₂ + X₅ = 3 X₀.
Thus the opening at 3 supplies an actual
[aligned field in that orbit](../MettapediaFourColor/StraightAxisPrescribe.lean).
Both arguments keep the shared colouring throughout.

### Two hexagons between two pentagons

Imagine opening one edge of a map by allowing its ends to have the
same colour. How many different ways can the rest of the map adjust?
Two adjacent hexagons with a pentagon on either side give an addition
rule for these numbers.

Work on the simple dual with the
[wheel hypotheses](../MettapediaFourColor/WheelGeometricDomain.lean).
Write the cyclic neighbours of the hexagon centres as

```
h    x t y s r q
t    y h x b u c
```

Here x and y have degree five. Their remaining neighbours give the
outer rim `u c d s r q a b`. The middle four vertices are x,t,y,h.
The [geometric proof](../MettapediaFourColor/StraightDiamondDisk.lean)
establishes the disk cuts used below. In particular the eight sites
are distinct. We allow arbitrary degrees at the outer sites.

Free the four centres, and optionally more vertices, by erasing the
edges incident to them. Fix **one** class of complete label assignments
under two-colour component swaps on this exterior. Count assignments
proper on the original graph except for one equal-colour edge. Write
Xᵢ for the count when that edge joins h to neighbour i, numbering from
zero. If the class contains no proper colouring of the original graph,
[the six counts](../MettapediaFourColor/LocalPortDiamondAtlas.lean) are

```
neighbour     x     t     y     s     r     q
count         A    2T     B    T+A    T    T+B       T = A+B
```

Thus **each** of the four other spokes carries at least the sum of
the two inputs. Suppose comparisons along other pieces show that
one of those four counts is at most A. Then B must vanish. Given an
actual opening at y, that is impossible. The class therefore contains
a complete colouring. This conclusion includes a route to it from
the given opening. We never choose the colours on two overlapping
pieces independently.

#### Where the comparisons come from

[Chains](../MettapediaFourColor/LocalPortDiamondChain.lean) keep one
exterior throughout. They can concatenate, follow a diamond from either
input to any exit, or fork when both branches reach the same destination
and the sum of their counts is at least three times the entering count.
There is no bound on chain length. Only the initial opening is required.

Two [geometric returns](../MettapediaFourColor/LocalPortDiamondOverlap.lean)
are especially short.

* If s has degree five, its count equals the count at y via the edge
  sy. All openings around a pentagon have equal counts in a blocked
  class. This gives T+A = B. An opening at x forces a completion.
* If s has degree six and r has degree five, the second diamond starts
  at y,s,r. Its input r leads to x, so T is at most A. Now an opening
  at y forces a completion.

Reflection exchanges s and q. With a single defect available on each
edge of the original cubic graph, these patterns give a strict gain
from a narrow state by
[`diamond_petal`](../MettapediaFourColor/StraightDiamondGain.lean).
This argument leaves open how to supply a return or another gain in
the remaining geometries.

#### Checking the addition rule

First work on the eight-site rim. The centre t avoids b,u,c and h
avoids s,r,q. They must differ. Then x avoids q,a,b and both centres,
and y avoids c,d,s and both centres. This is the entire filling test.
When the graph off h is already coloured, two troublesome patterns
around h are `012313` and `012123`, up to renaming. We can rule out both
inside a class without a complete colouring.

Number the colours by two bits. A move pairs colours by exclusive-or
with d. A gap after site i is a turn when the next site is in the
other pair. The disk supplies a second turn j such that each two-colour
component meets at most one shore. In the interval from the smaller
gap to the larger one, interchange the first pair, the other pair
or both. One choice fills the diamond or reaches the indicated
earlier word, up to renaming, reversal about site zero and half-turn.
These are the [switch rows](../MettapediaFourColor/LocalPortDiamondTen.lean)
in proof order. The two rows marked by sums use cancellation instead.

```
label    word       d   i    earlier option
   36    01021231   3   2    fill only
   41    01021321   1   2    36
   38    01021301   2   5    41
   28    01020203   2   0    38
    3    01010123            first sum
   17    01012123   2   1    3
   35    01021213   3   0    17
   12    01012023   2   0    35
   32    01021023   3   2    12
    7    01010213            second sum
   44    01023023   2   4    32
   46    01023123   3   6    7
```

Each term in a sum selects a pair pattern and four alternating
sites. Its sign is the product of two signs, one for each pair of
opposite sites. Equality gives +1 and inequality gives −1. The cut
separates at least one of these pairs of sites. Swap the component
at one separated end. This reverses the sign and preserves the
component partition. Choosing the first separated pair each time
makes the swap an involution. Hence every term sums to zero over the
actual labelled fields. The [first and second sums](../MettapediaFourColor/LocalPortDiamondSigns.lean)
include all three colour splits and four orientations with multiplicity.
Among unfilled words the first can be negative only at 28 and 41
and is positive at 3. The second can be negative only at 32 and is
positive at 7. Earlier exclusions thus force the two cancellations.

An unfilled rim supporting one of the troublesome patterns must have
label 3, 7, 17, 38, 44 or 46. All six have been excluded. Return to the
six neighbours of h. Their word uses all four colours, since otherwise
h could take the missing one. Of 20 words up to renaming, 18 remain.
Writing eᵢ for the indicator of a colour occurring only at i,
[two more sums](../MettapediaFourColor/LocalPortDiamondScores.lean)
on these words give

```
2(e₁ − 2(e₀+e₂))      2(e₄ − (e₀+e₂)).
```

Their totals vanish. A singleton permits exactly one defect colour
for h. While h is free, all four labels of h occur with equal multiplicity.
Consequently X₁ = 2T and X₄ = T. The hexagon identity
X₃ − X₀ = X₁ − X₄ = X₅ − X₂ gives the remaining counts.

**Computer checks.** Lean checks the finite inequalities and the
passage to real exterior colourings. The
[short arithmetic replay](../../../tools/fourcolor/constructive/diamond_counts.py)
uses 274 proper cyclic words up to renaming, including 193 unfilled
words in 64 shapes. The switch rows have 46 gap replies, also checked
[in Micromath](../../../tools/fourcolor/micromath/embedded/README.md#diamond-moves).
The finite sign checks are still part of the proof. Counting types
as if each occurred equally often would invalidate the argument.

### Following the pentagons

Why should two comparisons add up to a repair? Imagine a patch
of touching pentagons. Under a failed repair the count is constant
throughout the patch. A particular way out of the patch at least
**doubles** it. We can follow these exits without guessing a good
starting colouring at each one.

Use the same geometry and the same class of exterior colourings as
in the [diamond argument](#two-hexagons-between-two-pentagons).
A pentagon is *coupled* if it touches another pentagon. An exit
uses two adjacent hexagons h,t whose common neighbours x,y are
pentagons. Think of going from x to y across ht. The following
picture shows the central triangles and the order around y.

```
       y             neighbours of y, cyclically
      / \
     h---t           h   t   c   d   s
      \ /            6   6   ?   ?   ?
       x
```

If y is coupled and at most one neighbour of y is large (degree
at least seven), this exit doubles the count or a completion is
possible. To check this by hand let A and B be the respective
counts at x and y.

1. At any hexagon with consecutive pentagons, the two outside
   flanks have sum three times the common pentagon count. Each
   is at least that count. Hence [neither exceeds twice that
   count](../MettapediaFourColor/LocalPortDiamondCap.lean).
2. If c is a pentagon, apply this upper bound at t to the flank
   th. Its count is 2(A+B) by the diamond identity, so 2(A+B) ≤ 2B.
   This leaves A = 0. The same applies to s by reflection. Thus
   an opening at x already gives a completion in these cases.
3. Otherwise d must be a pentagon. At least one of c and s is a
   hexagon. Suppose s is a hexagon. Its neighbours y,d are
   consecutive pentagons, so the count on sh is at most 2B.
   The diamond at h gives that same edge count as B+2A. Thus
   **2A ≤ B**. For c use t instead. The
   [proof from adjacency](../MettapediaFourColor/LocalPortDiamondSeam.lean)
   derives the order in either orientation.

Allow any walk on adjacent pentagons before each such crossing.
[Take a maximum](../MettapediaFourColor/LocalPortDiamondTerminal.lean)
of the opening counts over all spokes at reachable pentagons.
One opening makes this maximum positive. A further crossing from
its patch would produce a count at least twice as large. Consequently
either the original class contains a complete colouring or a terminal
patch is reached. The proof gives an actual opening in that patch
in the same class. If both tips of one crossing qualify, or the far
tip qualifies and has a pentagon path back to the near one, this
already [supplies a repair](../MettapediaFourColor/LocalPortDiamondPair.lean).
The exterior for a chain may be chosen locally, provided all the
centres used are free together.

#### What a remaining obstruction must look like

In the residual gain problem an initial opening is available on
every edge. Free all vertices of degree at most six and keep every
edge between large vertices. If no gain is possible, each coupled
pentagon can reach a terminal patch. For **every** crossing from
that patch towards a coupled pentagon y, the order at y must be

```
     h   t   c    d    s
     6   6   7+   5    7+
```

Indeed c and s cannot be pentagons by step 2. Hence d is the only
pentagon. To avoid step 3 both c and s must be large. They cannot
be adjacent, since every triangle is facial and they are
nonconsecutive at y. They are at distance exactly two and each
touches both ends of the edge yd. The
[geometric consumer](../MettapediaFourColor/StraightDiamondChoice.lean)
proves a gain in particular when there is a coupled pentagon, every
coupled patch has a crossing to a coupled pentagon, and there is no
pair of large vertices at distance exactly two.

The existence of such crossings in general is open. An isolated
pentagon or a patch without a hexagon pair supplies no such crossing.
The conclusion also permits the displayed arrangement of large
vertices. The earlier finite rim checks still enter through the
diamond identity. The [binary version](../../../tools/fourcolor/micromath/embedded/README.md#adding-one-column-at-a-time)
checks the arithmetic one column at a time, independently of the
number of digits in an opening count.

### A wheel with a pentagonal neighbour

Pick a pentagon x which touches a pentagon y. If all the other
neighbours of x have size at most six, we can colour the whole map
from **any proper colouring outside the six faces**. The hypothesis
is local. Large faces may touch the outside of the wheel.

This is a [strict gain in the residual problem](../MettapediaFourColor/StraightCoupledHigh.lean).
The original single-gap condition supplies a field on the outside.
Consequently if no progress is possible **every coupled pentagon
touches a large face**. This improves the earlier distance of three
to one, with no change in the assumptions. The result combines
with the preceding restriction on terminal patches. It gives no
such distance bound on an isolated pentagon.

#### The nine-site argument

Work first with the largest profile. The centre has degree five
and its neighbours, called petals, have degrees 5,6,6,6,6 in order.
Remove the centre and petals, and read the outer rim from the seam
before the first petal. These are the sites seen by each petal.

```
         y     a       b       c       d
        0 1   1 2 3   3 4 5   5 6 7   7 8 0
```

A word is ready when the five petals can be given cyclically proper
colours missing from their respective sectors and leaving a colour
for the centre. We can enlarge the ready set by one rule.

1. Split the four colours into two pairs. Choose a gap where the word
   changes pair.
2. Allow the exterior to answer with **any other gap** where the
   pair changes. Keep the interval from just after the earlier
   gap through the site at the later gap.
3. On this interval interchange the colours of the first pair, the
   second pair or both. Accept the word if for every answer at least
   one of these three new words is already accepted.

The [separation theorem](../MettapediaFourColor/LocalPortDivide.lean)
supplies an answer such that no component of either pair crosses
from the chosen interval to its complement on the rim. Thus we can
use the indicated exchanges on whole components of the *actual*
exterior. The choice can depend on the answer. All other surviving
sites are carried along in the resulting complete field. Reapply the
argument to that field. The [round number decreases](../MettapediaFourColor/LocalPortParallelRound.lean),
even if a round takes many component swaps.

**Computer check.** Start with 820 proper cyclic words up to colour
renaming, keeping the sites fixed. The [set replay](../../../tools/fourcolor/constructive/coupled_wheel.py)
gives the following numbers still unaccepted.

```
round    0    1    2    3    4    5    6    7
left   563  461  385  317  235  110    3    0
```

The [Lean proof](../MettapediaFourColor/LocalPortParallelSeven.lean)
only normalizes the first colour to zero. This can be done by
component exchanges. It uses one bit at the base-four address
of the other eight colours, so the set fits in 65,536 bits. To
test the effect of a swap at one site, keep all other digits fixed.
The four possible values of this digit give four bits. Swap the
corresponding bits of the set. Looking up the old word in the new
set is the same as looking up the new word in the old set.
[Lean proves this](../MettapediaFourColor/LocalPortParallelSwap.lean)
and [composes it along an interval](../MettapediaFourColor/LocalPortParallelInterval.lean)
of arbitrary length. [Micromath checks the local rule](../../../tools/fourcolor/micromath/embedded/README.md#moving-one-digit-through-a-set).
Lean generates the initial set from the petal constraints and checks
the seven rounds with kernel arithmetic. No stored strategy is used.

For each additional pentagonal petal the actual rim has one fewer
site. The [shortening theorem](../MettapediaFourColor/LocalPortProfile.lean)
transports the strategy to the shorter rim. It keeps both seams of
each petal and restricts a successful filling to the sites still
present. [The spherical proof](../MettapediaFourColor/StraightCoupledWheel.lean)
obtains the correct boundary, cyclic order and cuts from the original
rotation. It reconstructs a proper field in the same exterior class.
The claim of seven rounds concerns the upper profile. It is neither
a bound of seven individual switches nor a fixed four-port diameter.

### Two large faces near each pentagon

Work on the spherical cubic map with its internally six-connected
dual. Call faces of size at least seven large. If the large faces
are pairwise at distance at least four in the dual, the map has a
[Tait colouring](../MettapediaFourColor/StraightSecondGain.lean).
Their sizes and number are unrestricted. This improves the earlier
sufficient distance of six.

#### From a local repair to the distance bound

Assume a proper exterior field is available for each wheel. A
pentagon or hexagon touching a pentagon either touches a large face
or [the wheel can be repaired](../MettapediaFourColor/StraightHexWheel.lean).
Assume no repair succeeds and consider a pentagon P.

* If P has no large neighbour, each of its five neighbours must
  see some large face. Two neighbours two places apart cannot choose
  the same one. Otherwise they make a quadrilateral with P and that
  face. Neither diagonal exists, contrary to the chord property.
  Following positions 0, 2, 4, 1, 3, 0 makes an odd cycle, so there
  are at least three distinct choices. Somewhere two **consecutive**
  neighbours also make different choices. Those two large faces
  are at distance at most three from each other.
* If P touches a large face A, look two positions around P from A.
  This neighbour is neither A nor adjacent to A. It is large itself
  or touches a second large face. Again the distance from A to that
  face is at most three.

Thus [both faces lie within two steps of P](../MettapediaFourColor/StraightSecondPair.lean).
In the residual problem the single-gap hypotheses supply the
exterior fields. In the separated case the earlier geometric
construction supplies them independently, since no two large
faces have a common neighbour. Euler supplies a pentagon. This
last argument needs no initial colouring or minimality assumption.

#### The extra petal and the computer check

The new upper profile has a hexagonal centre, a pentagonal first
petal and five hexagonal petals. Its eleven outer sites are read as

```
0 1   1 2 3   3 4 5   5 6 7   7 8 9   9 10 0
```

The previous shortening argument handles any additional pentagons.
For the longer rim, fix colours 0 and 1 at sites 0 and 10. Only nine
positions remain free. A set of words takes 4^9 bits. What happens
when an interval exchange would move the last colour?

Switch the pair containing 1 on the complementary side instead.
This amounts to the original exchange followed by a uniform
relabelling. The two sides can be chosen independently for the
two pairs because the separating cut works for both. When 0 and 1
are in the same pair, the gap after site 10 cannot be a change
of pair, so that interval never contains site 10. Thus both
anchors stay fixed. [Lean checks this choice](../MettapediaFourColor/LocalPortFixedJoint.lean)
and [Micromath checks the local relabelling](../../../tools/fourcolor/micromath/embedded/README.md#keeping-an-edge-fixed).

The remaining finite calculation is computer-assisted.
[Kernel evaluation](../MettapediaFourColor/LocalPortParallelTen.lean)
proves that ten rounds cover every proper anchored word.
The separate [set replay](../../../tools/fourcolor/constructive/coupled_wheel.py)
works up to colour permutation. It finds 7,381 proper words. Starting
with the direct fillings, the counts still outside the growing set are

```
6000  4950  4399  3951  3406  2722  1855  945  374  27  0
```

One round can change many components. A close pair of large faces
is a necessary condition for failure here. Its presence does not
imply that a repair fails.

### Two poles of arbitrary degrees

Take a finite simple connected graph with a spherical triangular
rotation. Suppose at most two vertices have more than six neighbours.
Then [the graph is four-colourable](../MettapediaFourColor/ShortBoundaryPair.lean).
The vertices can be adjacent or arbitrarily far apart. We can
[choose a different pair in every maximal piece](../MettapediaFourColor/ShortBoundaryPairPieces.lean)
after clique separation. The earlier options for small pieces,
even pieces and capped antiprisms are also available.

#### How the two rings are forced

Use the [short boundary induction](#one-large-vertex-per-piece).
Its cuts decrease the dart count and assign different surviving
vertices to different original vertices of at least the same degree.
So **the bound of two is inherited**. At the reduced stage we have
the internally six-connected dual setting of the wheel argument.
The earlier theorem deals with zero or one large face. Suppose there
are two, V and W. The geometric construction of exterior fields
applies because neither can have two distinct large companions.

Suppose the map admits no Tait colouring. By the preceding argument
every pentagon must touch a large face. A pentagon touching neither
would require three. Now count the places around V and W. Euler
gives

    number of pentagons = 12 + (degree V − 6) + (degree W − 6)
                        = degree V + degree W.

[Every place is occupied](../MettapediaFourColor/StraightPoleRings.lean)
by a pentagon, and there is no duplication. In particular V and W
are disjoint and have no common neighbour. Around V label the
pentagons Xᵢ. Across the edge from Xᵢ₋₁ to Xᵢ let Zᵢ be the
other common neighbour. These are the seams of the wheel.
Zᵢ lies outside the wheel. It cannot be W because it touches Xᵢ.
It touches a pentagon, so the low wheel rule forces a large neighbour.
Only W is available. Thus Zᵢ is itself a pentagon.

Each Zᵢ has five known neighbours. They are Xᵢ₋₁, Xᵢ, W and the
previous and next seams. The [incidence proof](../MettapediaFourColor/StraightPoleEnds.lean)
shows these five are distinct and exhaust the degree. No unknown
edge can disturb the following construction.

#### The whole colouring on two lines

Keep colour C at W and use three other names A, B and D. Put A at V.
At position zero use (B,D) for (X₀,Z₀). At positive positions
alternate the following pairs according to the length m of the ring.

```
                   0   1   2   3   4    ...   m−1

    even m    X    B   C   D   C   D           C
              Z    D   A   B   A   B           A

    odd m     X    B   D   C   D   C           C
              Z    D   A   B   A   B           B
```

Check one column and its successor. X avoids A, Z avoids C, each
row changes colour, and X differs from both its own Z and the next Z.
The last X is always C, so the same check works on returning to
column zero. Keep the entire earlier field beyond these two rows.
[Lean proves the formula for all lengths](../MettapediaFourColor/StraightPoleWord.lean)
and [Micromath checks the three kinds of join](../../../tools/fourcolor/micromath/embedded/README.md#two-rows-between-poles).
The reconstruction contradicts the assumed failure.

The count and two-row colouring are hand-checkable. The full proof
still uses the earlier finite wheel calculations, including the
nine- and eleven-site searches. The construction uses no enumeration
of spherical maps. Three or more large vertices in a reduced piece
remain outside this theorem.

### A fork or four short rims

Work with a residual state, including the single-edge fields.
Call faces of size at least seven large. Draw an auxiliary graph
on them, joining two whenever they are within three dual steps.
A **fork** is a vertex of degree at least two in this graph.

[If improvement fails](../MettapediaFourColor/StraightPoleLimit.lean),
either there is a fork or at least four large faces satisfy all of
the following.

* Their lengths lie between 7 and 15.
* Each has a unique companion within three steps.
* At most five places on each rim are occupied by non-pentagons.
* No three consecutive places on a rim are pentagons.

Here is why. Assume no fork and no improvement. One earlier rule
says that a pentagon cannot have four pentagonal neighbours. The
six-petal rule says that every low face touching a pentagon must
touch a large face. Both apply here because a Tait colouring
would improve the state.

First, every pentagon touches a large face. Otherwise assign a
large neighbour to each of its five neighbours. Labels two apart
are different by the four-cycle chord property. Mark changes
between consecutive labels. No two unmarked edges are consecutive,
so two marked edges meet, by oddness. The three labels there
are distinct. [The middle one has a fork](../MettapediaFourColor/StraightPoleTurn.lean).

Now suppose Q, P, R are consecutive pentagons on the rim of V.
A place of P opposite the edge VQ in its five-cycle leads to a
second large face W within three steps of V. By assumption W is
the only one. If P misses W, so must Q. Indeed that opposite place
must touch W. If Q touched W we would have a chordless square.
This argument works in either direction and also for P and R.
The three cannot all touch W, since Q and R would have two common
neighbours V and W in the five-cycle around P.

Thus all three miss W. Choose the places X, Y opposite VQ at P
and VP at Q. Both touch W. Then

    W — X — P — Q — Y — W

is an induced five-cycle. An edge XY would force a missing chord
of XPQY. Internal six-connectivity now supplies a pentagon touching
all five. Repeat for P and R. The two new pentagons differ, since
a shared one would again give Q and R two common neighbours in
the link of P. Neither is Q or R, because both touch W. This gives
[four pentagonal neighbours of P](../MettapediaFourColor/StraightPoleFan.lean),
a contradiction.

Finally, if a large rim has length d and f pentagons, summing
over consecutive triples gives 3f ≤ 2d. Its contribution f + 6 − d
is at most three. It can be positive only for d ≤ 15 with at
most five non-pentagons. [Euler and the rim count](../MettapediaFourColor/StraightPoleTwelve.lean)
give at least twelve units in total, even if a pentagon is counted
on two rims. At least four rims therefore contribute. More precisely,
the sum of the ceilings of d/3 over all large faces, plus twelve,
is at most six times the number of large faces.

[Micromath checks three five-cycle facts](../../../tools/fourcolor/micromath/embedded/README.md#pentagon-links)
used here. Lean applies the previous wheel proofs, including
their finite machine checks. Neither alternative alone supplies
an improvement.

### A fork is necessary

In the same residual setting, [failure forces a fork](../MettapediaFourColor/StraightPoleFork.lean).
Equivalently, if every large face has at most one other large
face within three dual steps, an improvement exists. The number
of pairs and their degrees are unrestricted. This argument uses
the single-edge witnesses of the residual hypothesis.

#### Partition the curvature

Assume no fork and no improvement. We have seen that every
pentagon touches a large face. No pentagon can touch three.
Give a private pentagon one unit on its only large face. Split
a shared pentagon into halves on the two large faces it touches.
Euler says the total assigned exceeds the sum of d − 6 over
large faces by twelve. Fix a face V of length d that receives
more than d − 6. It has a pentagonal neighbour, so it has a
unique large companion W within three steps.

If every pentagon incident to V is shared, all are shared
with W. The two large faces cannot touch. Otherwise a pentagon
incident to both has a place opposite their edge, requiring a
third large face. When V and W are nonadjacent any two common
neighbours are adjacent, by the four-cycle chord property.
There can be at most two common pentagons. Three would give
two common neighbours in a pentagonal link. Thus V receives
at most one unit, which does not suffice.

So V has a private pentagon P. Take a neighbour Z of P that
misses V and differs from it. Z touches W by the low-face rule.
If V and W touch then V–P–Z–W has no chord. If they have a common
neighbour C it cannot touch P, by the propagation argument above.
It cannot touch Z either, by the square V–P–Z–C. Then the induced
pentagon V–P–Z–W–C has a filler touching V, W and P, again
impossible. Thus [V and W are three steps apart](../MettapediaFourColor/StraightPoleApart.lean).
All the neighbours of V are low, and every pentagon there is private.

#### How far apart the marks must be

Mark the pentagons on V's rim. No three are consecutive.
Suppose P, Y, Q occur in order with P and Q marked. Y must be
hexagonal. In the six-cycle around Y the order is

    V    P    A    ·    ·    Q

where A touches W by the low-face rule at P. The corresponding
place next to Q also touches W. Those two places are nonadjacent,
so they give a chordless square with Y and W.

Now try P, Y, Z, Q with P and Q marked. Both Y and Z must be
hexagons by the preceding argument. Take A opposite Z in the
link of Y, and B opposite Y in the link of Z. Both touch W.
There is no edge AB by the square Y–Z–B–A. The induced pentagon

    Y — Z — B — W — A — Y

would force a filler touching Y, Z and A. But Z and A are
opposite in the six-cycle around Y. They have no common
neighbour in that link. This [excludes both gaps](../MettapediaFourColor/StraightPoleGap.lean).

Every five consecutive places contain at most two marks.
Indeed the forbidden distances two and three form a five-cycle
on those positions. Thus 5f ≤ 2d for f marks. Since f > d − 6,
only d = 7 and 8 remain. On eight sites, a mark at zero permits
only 1, 4 and 7, which exclude each other. Two marks cannot pay
for eight. On seven sites any two marks must be adjacent, and
at least two are required.

#### The wheel that pays

We have forced a [seven-sided face](../MettapediaFourColor/StraightPoleEuler.lean)
with two consecutive pentagons and all other neighbours of
size at most six. For its repair fix the hub colour and the
first petal colour. At each step intersect the possible next
colours from the previous step with those allowed by the
exterior at this petal. An empty intersection kills the path.
One colour excludes just that colour at the next petal.
Two or more leave all choices available, apart from the hub.
At the end require the first colour itself to remain possible.

The [path lemma](../MettapediaFourColor/LocalPortFixedChain.lean)
keeps the common choice and produces the whole sequence.
The [exterior reconstruction](../MettapediaFourColor/StraightSevenWheel.lean)
uses a single route of actual component exchanges for all petals.
Shortening handles any further pentagons.

**Computer-assisted step.** For the upper profile 5,5,6,6,6,6,6
there are twelve boundary sites. Keep sites 0 and 11 fixed as
before. A [schedule of 81 requests](../MettapediaFourColor/LocalPortFixedSeven.lean)
suffices. Each number is twelve times a pairing index plus
a gap index. Each step adds the words for which this request
works for every possible return. The choice of order was made
by taking the request adding the most words at the time.
Optimality is not needed. Lean checks the given schedule and
the absence of uncovered legal words.

[Set replay](../../../tools/fourcolor/constructive/heptagon_repair.py)
starts with 44,287 proper anchored words. Of these 37,667 need
an exchange. After 80 requests six remain, and the last request
covers them. [Micromath](../../../tools/fourcolor/micromath/embedded/README.md#petal-transfer-and-spacing)
checks the local transfer and spacing rules. The exchange
schedule and its geometric interpretation are proved in Lean.

A fork is a necessary meeting of three large-face neighbourhoods.
It does not itself tell us how to choose simultaneous exchanges.

### Colouring separated pairs from geometry

[The spherical cubic result](../MettapediaFourColor/StraightPolePairs.lean)
now uses only the geometric hypotheses of the internally
six-connected setting. Suppose each face of length at least
seven has at most one other such face within three dual steps.
There is a Tait colouring. The number of pairs and their face
lengths have no upper bound in the argument. No prior colouring
of a map with an edge removed is assumed.

[On the original triangulation](../MettapediaFourColor/ShortBoundaryPaired.lean),
take a finite simple connected graph with spherical triangular
rotation, no clique split, no induced four-cycle, minimum degree
five and at least one vertex of degree above six. Every induced
five-cycle must have a common neighbour of degree five. Suppose
each vertex of degree above six has at most one other such vertex
within three steps. Then the graph admits a proper four-colouring.
The proof maps faces of the dual back to distinct original vertices,
preserving degrees and sending each path to a walk of equal length.
It reconstructs the original colouring from the Tait colouring.

The earlier theorem for **at most two** large vertices still has
a use. It covers the short separating cycles as well. The cut
induction there bounds each surviving degree. It does not show
that a new diagonal preserves distances between large vertices.

#### Where the first field comes from

A crowded set needs two other large faces within two steps of
each member. Our hypothesis excludes this. The earlier geometric
field construction therefore works for every punctured wheel.
To apply the counting proof above, one further fact is needed.
If a pentagon touches four pentagons, the map is colourable.

Open the central pentagon and those four neighbours. The fifth
neighbour stays visible and can have any degree. In the dual
triangulation the four deleted neighbours form a path. Around
the hole there are six sites, starting with the visible neighbour.
The hub has at least two deleted neighbours besides itself.
[The field construction](../MettapediaFourColor/StraightPoleArcField.lean)
therefore reaches this opening as well.
[Division of the boundary](../MettapediaFourColor/LocalPortFloodArc.lean)
and [reconstruction](../MettapediaFourColor/StraightPoleArcFinish.lean)
use a single exterior colouring all the way through.

#### A four-round strategy on six sites

Name the four colours 0, 1, 2, 3 in order of appearance.
The visible neighbour is site 0. For a direct fill choose
a hub colour other than 0. In order along the path, petal
i for i = 1 to 4 must differ from the hub, sites i and i+1,
and the preceding petal. The first and last petals also
differ from 0. Keep **all** possible last colours until the
end, separately for each chosen hub. Of the 31 proper equality
patterns on a six-cycle, 19 fill directly. Here are the others.

    rank    difference    words
      1         2         010123  012121  012303
      1         3         010201
      2         1         012313
      2         2         012021  012132
      3         1         012032
      3         2         012131
      3         3         012012  012013
      4         2         012031

Write a colour as two bits. Difference d divides the colours
into the pair {0,d} and its complement. Edge i goes from site i
to site i+1 modulo six. Ask for the dividing path from edge 1
if d = 1, otherwise from edge 0. These edges cross the division.
The path returns at a different crossing edge j. Number the
requested edge i. Use the sites strictly after the smaller of
i,j through the larger, inclusive at the latter end.

* Above rank one, swap both colour pairs on this interval.
* At rank one, swap just the complementary pair there unless
  j = 5. In that case swap just {0,d}.

The operation on the exterior acts on whole components.
Renaming colours globally after the move is harmless. There
are 44 possible returns across the twelve rows. All leave
a proper boundary and strictly decrease the rank, counting
direct fills as zero. For example, 012031 requests difference
2 at edge 0. Returns at 1, 3 and 5 give 032031, 030231 and
030213. The first normalizes to 012013 of rank three.
The other two fill immediately.

[Lean](../MettapediaFourColor/LocalPortFixedPrescript.lean)
checks the two move rules with fixed endpoint names, allowing
either starting edge for the preliminary moves. Keeping an
endpoint fixed can mean swapping a pair on the complementary
side, which differs by a global renaming. The final move starts
at edge 0. [Micromath](../../../tools/fourcolor/micromath/embedded/README.md#an-exposed-neighbour)
checks the explicit choices above. These checks cover one
opening. The larger five-, six- and seven-petal repairs in the
geometric argument still use computer calculations.

### A budget for branching faces

Use the same internally six-connected setting. Join faces of
length at least seven whenever their dual distance is at most
three. The degree of a vertex in this auxiliary graph counts
companions. Its length d still refers to the original face.

The graph may now branch. Call a vertex with at least two
companions a branch. Add up the following contributions of
the branches only.

    face length d         7–9     10–12     13–15     16 or more
    contribution           3        2         1           0

[The map has a Tait colouring](../MettapediaFourColor/StraightPoleBudgetGain.lean)
if the auxiliary graph is a forest and the sum is below twelve.
In particular, at most three branches suffice if there is no
triangle. A cycle of length at least four would already have
four branches. [The original graph theorem](../MettapediaFourColor/ShortBoundaryForest.lean)
uses the same hypotheses on the triangulation as the
[separated pairs result](#colouring-separated-pairs-from-geometry),
with this new condition replacing the restriction to pairs.
The map from dual faces back to vertices preserves degrees
exactly. That matters because the contribution decreases as
d increases.

For the residual problem, where the edge witnesses are already
given, a short cycle or a large enough sum is necessary for
failure. Precisely, the formal test for a short cycle is a
nonempty set of at most five large faces, each having two
different companions in the set. Longer cycles are allowed.

#### Why the other faces cost nothing

Suppose no repair works and there is no short cycle. A pentagon
missing all large faces would give a cyclic list of five labels
as in the [earlier ring argument](#two-large-faces-near-each-pentagon).
The same label cannot occur two positions apart. Each constant
block therefore has length one or two. The labels immediately
before and after a block are different, since they are two or
three positions apart in a five-cycle. Thus every label has
[two different companions among the labels](../MettapediaFourColor/StraightPoleRingBranch.lean).
This would be a short cycle.

Every pentagon now has a large neighbour. Give it a unit,
or split the unit equally if there are two large neighbours.
Three such neighbours would form a triangle. At a large face
with at most one companion the earlier paired argument applies
unchanged. Its receipts are at most d − 6, provided the
seven-petal repair is unavailable.

#### Why branching has a price

Let P be a pentagon on a large face V. The two neighbours of
P opposite V touch one another. Each either is large or touches
a large face. Both choices differ from V and are companions of V.
Two different choices would be within three steps of one another,
making a triangle with V. Therefore one choice works across both
positions. Consecutive pentagons on V have one such position in
common, so [the same choice works on the whole run](../MettapediaFourColor/StraightPoleShadow.lean).
This is a local conclusion. A run elsewhere can use a different
large face. The [three-pentagon argument](../MettapediaFourColor/StraightPoleApartFan.lean)
now applies on a branching rim as well.

At most two of every three consecutive places on that rim are
pentagons. Hence its receipts exceed d − 6 by at most
6 − ceil(d/3). Replacing a negative bound by zero gives the
table above. [Euler requires twelve](../MettapediaFourColor/StraightPoleBudget.lean),
so a smaller sum forces a repair.

To start without edge witnesses, a forest excludes every
crowded set. Each member of a crowded set would have two
companions in that set already within two steps. The earlier
geometric field construction therefore applies.
[Micromath](../../../tools/fourcolor/micromath/embedded/README.md#five-labels-and-a-rim-budget)
checks two of the local counting rules. The hand argument
uses the previous computer-checked wheel repairs.

### When branches cost nothing

For each large face V call the other large faces within
three steps of V its companions. Distances use the full dual
graph. Consider this condition.

> Distinct companions of the same large face have distance
> at least six from one another.

[The original triangulation has a four-colouring](../MettapediaFourColor/ShortBoundaryNarrow.lean)
under the same sphere, core and cap hypotheses as before and
this distance condition. There is no bound on the number of
large faces, the number of branches or the size of the graph.
The argument does not require the graph of companions to be a
forest. Cycles must obey the same metric condition.

Here is why. Assume first that the separation is at least
**five**. A crowded set would give two companions reachable in
two steps from its centre, at most four steps apart. Likewise,
a pentagon without a large neighbour would have a ring of
labels as above. Each label has two companions among the labels,
yet all labels lie within two steps of the same pentagon.
[Both possibilities are excluded](../MettapediaFourColor/StraightPoleFour.lean).
Thus we have initial fields for the exchanges and every
pentagon can assign its unit to the large faces touching it.

Now focus on just one branching face V whose companions have
separation at least **six**. Each must be exactly three steps
from V. A shorter arm and any other arm would together give a
walk of length at most five. Thus all pentagons on V are
private. Use the same spacing argument as for a single
companion, with one change. The two pentagons P and Q under
comparison might point to different companions W and U.

    rim gap     path between the companions     length
       Y              W A Y B U                    4
       Y X            W A Y X B U                  5

Here A and B are the respective neighbours of P and Q across
the gap, outside the rim. They have to touch a large face by
the low-face rule. [The walks force W and U to coincide](../MettapediaFourColor/StraightPoleGap.lean).
That is the only agreement the gap argument needs. There is
no need to choose one companion on the entire rim. We recover
the previous spacing bound and the seven-petal repair, so
the branch costs nothing.

Consequently [only branches with two companions at distance
exactly five](../MettapediaFourColor/StraightPoleNarrow.lean)
can cost anything under the weaker separation. Use the
preceding table on these centres alone, counting each centre
once. A sum below twelve still gives a colouring. With
separation six the sum is zero.

In the residual setting this gives a necessary alternative
[on failure of an improving exchange](../MettapediaFourColor/StraightPoleNarrowGain.lean).
Either some companions of a common centre are within four
steps of one another, or the remaining cost is at least twelve.
Both alternatives leave the existence of an exchange open.
The argument reuses the earlier computer-assisted wheel steps.

### Four possible positive rims

Suppose distinct companions of a common centre are at least
five steps apart. We can [sharpen the original graph bound](../MettapediaFourColor/ShortBoundaryShort.lean).
Only centres with a pair at distance exactly five need to be
charged. For each such centre of degree d, let m count its
degree-five neighbours.

    d           7      8      9      all other degrees
    limit       1      2      1              0

Count the smaller of this limit and max(0, m + 6 − d).
A sum below twelve suffices. For example, five or fewer such
centres in the three sizes always work. The charge is an
upper bound, even if a pentagon is shared.

#### One hexagon is impossible

Suppose there is no colouring. The previous proof already
handles centres without a pair at distance five. At a remaining
centre V, none of its neighbours is large. Otherwise this
one-step companion and any other companion would be within
four steps of each other. As before, three consecutive
pentagons are impossible.

Consider consecutive neighbours P, Y, Q of V with P and Q
pentagons. So Y is a hexagon. In the cyclic list around Y write

    V    P    A    C    B    Q

A and B each either are large or touch a large face. Both
choices differ from V and are companions of V. The two
choices are within four steps via Y, so they coincide at W.
W cannot equal A or B since the two are distinct and
nonadjacent. The square Y–A–W–B forces Y to touch W.
Thus W occupies site C and misses Q.

Now use the [propagation across an edge](../MettapediaFourColor/StraightPoleAcross.lean).
W is the common choice across both outer sites of Q, since
those sites are adjacent. If Q misses W, Y must miss W as well.
This gives the [contradiction](../MettapediaFourColor/StraightPoleNoGap.lean).

#### Counting and recognizing the rims

Mark the pentagons. No two marks are two places apart. Shifting
the marks by two gives a disjoint set, so at most half the
positions are marked. At length ten this shift has two orbits
of length five, each with at most two marks. At length seven
the previous wheel repair also excludes adjacent marks, so
each triple contains at most one. These [bounds](../MettapediaFourColor/StraightPoleHalf.lean)
give the table.

Only four positive patterns remain up to rotation and reflection.

    degree    cyclic degrees     upper charge
       7        5665666               1
       8        55665666              1
       8        55665566              2
       9        556655666             1

At seven, two marks have to be three steps apart in one
direction. At eight or nine there must be adjacent marks, since
otherwise the triple bound would give at most two or three,
respectively. Put this pair at positions 0 and 1. At eight only
4 and 5 are still available. At nine two more marks must lie in
4, 5, 6 and the outside two cannot both be taken.

Lean [recognizes these patterns](../MettapediaFourColor/StraightPoleProfiles.lean)
on the actual cyclic lists. In the residual problem a failure
under the stated separation [requires six distinct centres](../MettapediaFourColor/StraightPoleShortGain.lean)
with such lists. This conclusion allows overlap between rims.
[Micromath](../../../tools/fourcolor/micromath/embedded/README.md#four-positive-rims)
checks the finite pattern classification separately. Neither
the classification nor the count supplies the missing repairs.

### Five steps between companions

In a spherical triangulation call a vertex large if its degree
is at least seven. The companions of a large vertex V are the
other large vertices within three steps of V.

**Theorem.** Suppose any two distinct companions of the same
large vertex are at least five steps apart. Then the
[reduced sphere is four-colourable](../MettapediaFourColor/ShortBoundaryHot.lean).
Here the sphere is an atom of minimum degree five with no
induced four-cycle and every induced five-cycle filled by a
degree-five vertex. If all degrees are at most six, the earlier
five/six proof already applies. The separation is measured
inside the reduced piece. A new diagonal introduced while
cutting a larger map can shorten distances.

#### What to remember during an exchange

Name the four colours 00, 01, 10, 11 and add by exclusive or.
Fix the first and last boundary colours to 00 and 01 by renaming.
On a ring of length b, record the successive differences up
to the penultimate site. These b − 2 nonzero digits recover
the word by running sums. Only the penultimate colour still
needs to be checked against the last one. At length fourteen
the [address space](../MettapediaFourColor/LocalPortTernaryAddress.lean)
has 531,441 entries instead of 16,777,216.

Take the axis 01, with pairs {00,01} and {10,11}. Exchange
one pair on an arc whose ends are gaps between pairs.

    edge position           effect on its difference
    outside                 unchanged
    inside                  exchange 10 and 11
    crossing an end         do that exchange exactly when the
                            inside endpoint has the chosen pair

Indeed, changing one endpoint adds 01. Changing both adds
zero. An internal edge of difference 01 has both endpoints
in the same pair and keeps its difference. The other axes
just rename the digits. [Micromath](../../../tools/fourcolor/micromath/embedded/README.md#one-edge-of-an-exchange)
and [Lean](../MettapediaFourColor/LocalPortTernaryEdge.lean)
both check this law.

To test a target set of words, work backwards through the
changes from the last digit to the first. The prefix needed
to recover the colour at an arc end is still intact.
[Lean proves this invariant](../MettapediaFourColor/LocalPortTernaryPass.lean)
even partway through the exchange.

#### One schedule, four profiles

Start with the words that already admit a common choice
of hub and petal colours. Scan the gaps in cyclic order,
trying all three pairings at each gap. For a request to
succeed, **every** possible return gap must admit a change
of the first pair, the second pair, or both, into the current
set. The answer can depend on the return gap. This
[backwards construction](../MettapediaFourColor/LocalPortTernarySweep.lean)
gives an actual path of component exchanges in the exterior.
All decisions use the same complete field.

    upper profile     sites     sufficient passes
    5665666             12              4
    55665666            13              4
    55666566            13              5
    556655666           14              5

The two octagons allow either orientation of three marked
positions. The case 55665566 fits beneath an octagon since
an extra pentagon shortens the required interval.
[Reanchoring the dart](../MettapediaFourColor/StraightPoleHotCover.lean)
matches every positive profile. The previous counting
argument forces one if colouring fails. Its
[repair](../MettapediaFourColor/StraightPoleHotGain.lean)
then colours the map and gives a strict improvement for
the residual sign problem. Overlapping rims are harmless
because only one repair is needed.

**Computer-assisted step.** The four terminal set equalities
use Lean kernel reduction. The [longest check](../MettapediaFourColor/LocalPortTernaryNine.lean)
shares intermediate values. The kernel checks each value
against one sweep before the next sweep can use its proof.
The edge rule and counting argument explain the construction.
A hand argument that these scans exhaust the words is still
missing. So is coverage when some companions are closer.

### Two paths through adjacent middles

The [residual exchange problem](../MettapediaFourColor/StraightPoleMeeting.lean)
can be restricted further. In addition to the earlier cluster
condition, at least one of two events must occur if improvement
fails.

* Three distinct large vertices are pairwise within three steps.
* Two distinct companions A and B of V have distance four.
  They have shortest paths with the same first and last edges
  and adjacent middle vertices P and Q. Both middle vertices
  have degree at most six. V touches P.

```
               P
             / | \
    A ----- X  |  Y ----- B
             \ | /
               Q
```

The centre V can itself be X or Y. This condition on the
middle edge is more restrictive than the mere existence of
a four-step path. It leaves the right to choose a repair
anywhere on the graph. The original size, single-edge and
spherical hypotheses are retained.

#### Why the middle edge matters

Exclude both events. Use the earlier low-face rule under failure.
A vertex of degree at most six touching a pentagon touches a
large vertex. Here a pentagon means a vertex of degree five
in the triangulation.

1. **Every pentagon touches a large vertex.** Otherwise label
   its five neighbours by large vertices they touch. Two labels
   two places apart cannot coincide. The square they would form
   with the pentagon needs a diagonal. Somewhere three successive
   labels are pairwise different, since otherwise equalities and
   changes would alternate on an odd cycle. Take the middle label
   as V. The first and last are companions of V. The original
   pentagon and the middle neighbour give the
   [two adjacent middles](../MettapediaFourColor/StraightPoleBareEdge.lean).

2. **Choose a large vertex V with more than d − 6 pentagons
   on its rim.** This is possible by [Euler's count](../MettapediaFourColor/StraightPoleMiddleSupply.lean).
   Counting a pentagon on more than one rim cannot lower the total.

3. **V has no large neighbour W.** A rim pentagon P cannot
   touch W. If it did, its neighbour opposite the edge VW
   would be large or touch a third large vertex, giving the
   first event. Take a rim neighbour Q of P and the opposite
   vertex Y across edge PQ from V. Y is large or touches a
   large companion B of V. B differs from W, since a square
   through V, W, Y, P would otherwise need a missing diagonal.
   Now W–V–P–Y–B and W–V–Q–Y–B give the
   [two paths](../MettapediaFourColor/StraightPoleCornerFive.lean).
   If a path shortens or Q is large we already have the first event.

4. **No two pentagons are two positions apart.** Three
   consecutive pentagons are excluded by the previous fan
   argument. Otherwise the intervening hexagon has neighbours
   V, P, X, Q, Y, T in cyclic order, where P and T are the
   pentagons. Each of X and Y is large or touches a large
   companion. If those companions differ, the hexagon and Q
   are the [two middles](../MettapediaFourColor/StraightPoleHexCommon.lean).
   A shortened path, or a large Q, would force a close triangle.
   Hence the companions coincide, and the previous square
   argument [excludes the gap](../MettapediaFourColor/StraightPoleMiddleGap.lean).

The earlier seven-petal repair or one of the four positive
rims now applies. This proves [strict improvement](../MettapediaFourColor/StraightPoleMiddleGain.lean)
without any extra assumption on the initial fields in the
residual setting. For a [direct colouring of the reduced sphere](../MettapediaFourColor/ShortBoundaryMiddle.lean)
we also exclude a crowded set of large vertices, which supplies
the starting fields geometrically. A crowded set is nonempty
and each member has two others within two steps and two
different neighbours shared with other members.

The short rim scans remain computer-assisted. The new
geometric steps use no additional colouring search.
[Micromath](../../../tools/fourcolor/micromath/embedded/README.md#two-middle-vertices)
checks the two cyclic observations separately. Neither
remaining event proves that an exchange is impossible.

### Two wings with one exterior

Work in a [reduced spherical triangulation](../MettapediaFourColor/ShortBoundaryLoad.lean).
As above, there is no induced four-cycle, and every induced
five-cycle is capped by a degree-five vertex. Join large vertices
(degree at least seven) in an auxiliary graph when their distance
in the triangulation is at most three.

**Theorem.** Suppose the auxiliary graph is a forest. There is
no limit on the number of large vertices, their degrees or the
number of branches. It suffices that at most three vertices have
all three of the following properties.

* Their degree is between eight and fifteen inclusive.
* No neighbour is large in the triangulation.
* Their cyclic list of neighbours includes degrees 5, 6, 5 in succession.

In particular, under the forest hypothesis degrees 5, 6 and 7
alone suffice. Degrees of sixteen or more may be included too.
These statements concern the reduced piece. Taking a smaller
piece can change both distances and degrees.

#### Why touching large vertices help

Write f for the number of pentagons touching a large vertex V
of degree d. The interesting case is **f + 6 > d**. Suppose V
touches a second large vertex W. Assume throughout that the
auxiliary graph has no triangle and that the preceding repairs
have failed.

1. Neither of the next two positions on either side of W can
   be a pentagon. On the first site a pentagon would require a
   third nearby large vertex. On the second site the
   [forced common neighbour](../MettapediaFourColor/StraightPoleSecondFive.lean)
   would give a chordless four-cycle. These four sites must be
   hexagons. A second large neighbour would give a triangle.
2. Those four sites and W exhaust the allowance of five
   nonpentagons. Three consecutive pentagons are already excluded,
   so [the only rim](../MettapediaFourColor/StraightPoleSevenRow.lean)
   is W, β, R, Q, P, L, α with Q and P pentagons.
3. The other vertex X across PQ is itself a pentagon. It has a
   [large neighbour B](../MettapediaFourColor/StraightPoleDistant.lean)
   at least four steps from W. A pentagonal side gives a
   [shorter wheel](../MettapediaFourColor/StraightPoleShortWing.lean).
   Otherwise the two exposed sides are hexagonal.

```
                  W
             α    V    β
          e    L     R    e'
          d      P Q      d'
               U  X  T
             b    B    b'
```

The [eight cyclic rows](../MettapediaFourColor/LocalPortWingsChart.lean)
give the exact edges of this schematic picture. The inside is
P, Q, V, X, L, U, R, T. The ten exterior sites in order are
β, W, α, e, d, b, B, b', d', e'. The two sides give the
[same vertices](../MettapediaFourColor/StraightPoleWingChart.lean)
on their common seams because the rotation prescribes a unique
next edge. Short paths through the inside, facial triangles and
four-cycle diagonals rule out all unintended identifications
except e with b' and b with e'. Either identification would
give a three-step walk from W to B. The [cut proof](../MettapediaFourColor/LocalPortWingsDivide.lean)
accounts for every turn between two exterior sites and proves
that the inside is connected.

#### The joint choice

Keep one field of colours on the exterior. Fix different colours
at P and Q. Each of V and X now has two possible colours before
checking its exterior neighbours. There are four **ordered pairs**
to test. Keep a pair only when both sides accept that very pair.
For the left side, L must avoid the colours at V, P, α, e, d.
U must avoid X, P, d, b, B. The two remaining lists must admit
different colours. This happens precisely when both are nonempty
and their union has at least two elements. Apply the same rule
on the right. [Micromath checks these two choices](../../../tools/fourcolor/micromath/embedded/README.md#choosing-both-wings).

[Lean proves](../MettapediaFourColor/LocalPortWingsRoute.lean)
that actual component exchanges from any proper field on the
punctured graph reach this joint condition. The original vertex
names are preserved. Filling both sides leaves the last exterior
field unchanged. The starting field exists by the earlier
puncture argument. A forest excludes a crowded subset of large
vertices, since such a subset would have minimum degree two.
In the residual problem the given single-edge fields suffice.

**Computer-assisted steps.** The ten-site strategy uses five
kernel-checked sweeps. The short sides use two reflected
eight-site checks. A separate eleven-site check handles the
5, 7, 5 segment around the hexagon between two pentagons.
These and the earlier wheel checks still need hand replacements.

#### What a remaining obstruction must pay

Every pentagon not touching a large vertex contributes one.
At each large vertex with the three properties above, contribute
the smaller of the two numbers

    max(0, f + 6 − d)         and         6 − ceil(d / 3).

If the auxiliary graph has no triangle and the residual exchange
fails, [the sum is at least twelve](../MettapediaFourColor/StraightPoleLoadGain.lean).
Indeed Euler gives twelve before counting repeated rim incidences.
No three consecutive pentagons means at least ceil(d / 3)
nonpentagons on each large rim. The touching case has just
been settled. At degree seven a 5, 6, 5 segment exposes a
[hexagonal wheel](../MettapediaFourColor/StraightPoleFitGap.lean)
whose only large neighbour is the original degree-seven centre.
Without that segment the earlier positive-rim argument applies.

For a forest every pentagon must touch a large vertex under
failure. Otherwise its five neighbours supply a closed set of
large vertices with minimum degree two. Each remaining site
contributes at most three, which proves the theorem.
The [residual equivalence](../MettapediaFourColor/StraightPoleLoadRemaining.lean)
keeps the previous cluster and two-path requirements too.
Close triangles and the cases reaching twelve remain open.

### Four contacts per bare pentagon

Call a degree-five vertex **bare** if none of its neighbours is
large. Join distinct large vertices at distance at most three,
as above. This argument allows cycles in that graph. It excludes
triangles in it.

**Result for the residual problem.** On a reduced piece with
degrees five, six and seven, suppose no two sevens are adjacent
in the triangulation. The supplied single-edge colourings then
suffice for [strict improvement](../MettapediaFourColor/StraightPoleQuarterGain.lean).
The neighbourhoods of the sevens may overlap.

**Direct colouring.** Under the same assumptions, ruling out
the crowded subsets defined above supplies the initial fields
and gives [a complete colouring](../MettapediaFourColor/ShortBoundaryQuarter.lean).
With disjoint large neighbourhoods there is a second argument
that [also permits arbitrary degrees of at least sixteen](../MettapediaFourColor/ShortBoundaryCross.lean)
and up to three of the exceptional gaps at intermediate degrees.

#### Counting from the pentagon

Imagine a failure. The earlier wheel argument says every low
neighbour of a pentagon touches a large vertex. Consequently a
bare pentagon P has five hexagonal neighbours. If one were
a pentagon it would force P itself to touch a large vertex.

Mark an edge of the five-site rim if both endpoints touch the
same large vertex. Two sites two places apart cannot touch the
same large vertex. Together with P they would make a square
with neither diagonal. Two disjoint marked edges would therefore
give three distinct large vertices, counting one seen from the
fifth site. Consecutive sites give a walk of length at most
three between their large neighbours. The three large vertices
would form a forbidden triangle.

There are [three consecutive unmarked edges](../MettapediaFourColor/StraightPoleFreeRun.lean).
Their four sites reach four distinct large vertices, since each
pair of sites is consecutive or separated by just one site.
At each of the two middle sites P lies opposite the large
vertex on the hexagonal link. A gap of two positions instead
would mark an incident edge. Looking across the middle edge
now shows that [the two large vertices have a common neighbour](../MettapediaFourColor/StraightPoleCrossPair.lean).
This already proves the assertion needed for disjoint stars.

#### Counting from the large vertex

A hexagon Z cannot touch two bare pentagons P and Q. In its
cyclic list, start with a large neighbour A. Neither pentagon
touches A or the other pentagon, so they occupy positions two
and four, counting from zero. The vertex R between them sees
both and is a hexagon too. Repeat the argument at R with large
neighbour B. Its middle must be Z. On the link of P the order
up to reversal is

    D    Z    R    E    M    (D)
    |    |    |    |    |
    A    A    B    B    C

Here C is a large neighbour of M. A and B differ by the opposite
positions at Z. A and C differ by the square through Z and M,
and likewise B and C. The three walks through ZR, DM and EM
contradict the triangle restriction. This proves
[uniqueness at each hexagon](../MettapediaFourColor/StraightPoleOneBare.lean).

Around a large vertex A, mark the **last** site touching each
bare pentagon seen in two steps. The sites for one pentagon are
a singleton or a consecutive pair by the square argument.
Three consecutive marks would make the last two of them
singletons. Each corresponding pentagon would lie opposite A
on its hexagon. The far face at the edge between the two
hexagons would then touch both pentagons. We just ruled this
out. Thus each run of three positions has at most two marks.
[Adding around the circle](../MettapediaFourColor/StraightPoleUpper.lean)
gives at most floor(2d/3) different bare pentagons for degree d.

#### Euler closes the count

In the specified five-six-seven case, a seven touching any
pentagon gives the [single-pentagon wheel repair](../MettapediaFourColor/LocalPortTernarySolo.lean).
Hence under failure all pentagons are bare. Each needs four
large contacts and each seven serves at most four pentagons.
Euler says there are twelve more pentagons than sevens.

In general let f be the number of pentagons adjacent to a large
vertex of degree d. Charge zero at a seven with no large neighbour.
At each other large vertex charge

    max(0, 4f + floor(2d/3) − 4(d − 6)).

[The total must reach 48 under failure](../MettapediaFourColor/StraightPoleQuarter.lean).
We count four units per pentagon and Euler contributes 4 × 12.
The [residual equivalence](../MettapediaFourColor/StraightPoleQuarterGain.lean)
retains the earlier conditions as well. This leaves close
triangles, or cases with sufficient charge and the earlier
obstructions. The count alone gives no starting fields on
arbitrary crowded pieces.

**Computer-assisted steps.** The new seven-site repair uses
seven kernel-checked sweeps over thirteen boundary positions.
The three successive calculations contain two, two and three
sweeps. The short cyclic arguments above can be checked by hand.
[Micromath](../../../tools/fourcolor/micromath/embedded/README.md#counting-contacts)
checks the pentagon and heptagon bounds separately.

### Why adjacent sevens can be allowed

The [weighted count](../MettapediaFourColor/StraightPoleDebtGain.lean)
removes the restriction on adjacent sevens. Keep the prohibition
on triangles in the graph joining large vertices within three
steps. On a reduced piece whose degrees are five, six or seven,
the single-edge fields in the residual problem suffice for
strict improvement. The same proof allows vertices of degree
at least 36. For [direct colouring](../MettapediaFourColor/ShortBoundaryDebt.lean)
we still exclude crowded subsets to supply the initial fields.

#### Only large vertices with no large neighbour pay

Keep the bare pentagons and free edges of the preceding argument.
If two nonadjacent large vertices A and B have a common neighbour,
neither can have a large neighbour. Indeed such a neighbour of A
would be at most three steps from B, making a forbidden triangle.

At each large vertex A with no large neighbour, give its rim
positions the following weights. All other large vertices pay zero.

* **Two** at a hexagon Z touching a bare pentagon P, if neither
  adjacent position on the rim of A touches P. Call Z single.
* **One** at a hexagon Z touching a bare pentagon P, if Z also
  touches a large vertex B distinct from A and nonadjacent to A.
  Call Z shared.
* **Zero** elsewhere.

#### The lower bound is six

At every bare pentagon take three consecutive free edges. Label
the five sites in order so that the free edges are 01, 12, 23.
The previous opposite-position argument puts two units at each
of 1 and 2. In detail, their large vertices are distinct, share
the far neighbour across 12, and cannot be adjacent. That last
edge would close an induced square, since either diagonal would
mark 12. Thus both large vertices pay.

    0 --- 1 --- 2 --- 3
     \               /
      \------ 4 ----/

If 34 is free too, repeat with 12, 23, 34 to pay site 3.
If 40 is free, pay site 0. Otherwise site 4 sees the two large
vertices marking 34 and 40. They occupy positions two and four
on its hexagonal link starting from P, hence are distinct and
nonadjacent. Site 4 gets one unit from each. This proves
[six units per pentagon](../MettapediaFourColor/StraightPoleSixReceived.lean)
without selecting a preferred order or counting the same
hexagon for two pentagons.

#### The upper bound is even

At a shared site Z the actual order around Z is, up to reflection,

    P, D, A, R, B, E.

Along the rim of A the neighbours of Z are D and R.
D touches P. It cannot be single, and it cannot be shared.
Another large vertex seen at D would have to be B by the
triangle restriction, but D does not touch B. R sees both A
and B, so if it touches a bare pentagon it too is shared.
The [two cases](../MettapediaFourColor/StraightPoleSharedEmpty.lean)
are disjoint. As before, two singles cannot be consecutive.

Consequently adjacent weights sum to at most two and every
one has a zero beside it. Add the inequalities around a rim of
degree d. The total is at most d. Equality would force every
edge sum to be two, ruling out all ones. Equality thus requires
an even d. The [bound](../MettapediaFourColor/StraightPoleRimTokens.lean)
is twice floor(d/2).

#### Euler again

For a large vertex touching another large vertex, the two-wing
argument bounds its adjacent pentagons by d − 6 under failure.
It pays no weight to bare pentagons. At an isolated seven,
the single-pentagon wheel excludes all adjacent pentagons.
Its rim pays at most six units, enough to account for at most
one bare pentagon in the aggregate. Adding gives at most as
many pentagons as sevens, contradicting Euler.

For general degrees only isolated large vertices of degrees
eight through 35 can contribute to the deficit. With f adjacent
pentagons, the bound per such vertex in sixths is

    min(36 − d, max(0, 6f + 2 floor(d/2) + 36 − 6d)).

The first entry follows from 3f ≤ 2d. The second is the cost
of f ordinary pentagons plus the weighted allowance less the
curvature available. [Failure requires at least 72](../MettapediaFourColor/StraightPoleSixTotal.lean)
in addition to the earlier necessary conditions. No new
colouring search enters this strengthening. The earlier finite
wheel and wing checks remain. [Micromath](../../../tools/fourcolor/micromath/embedded/README.md#weighted-incidence)
checks the two local weight implications.

### Starting outside a hole

**Theorem.** Take a simple spherical triangulation with no
separating triangle, no induced square and every induced
pentagon capped by a degree-five vertex. Suppose all degrees
are five, six or seven and at least one is seven. If no three
distinct sevens are pairwise at distance at most three, the
[triangulation is four-colourable](../MettapediaFourColor/ShortBoundaryLoop.lean).
The earlier five/six theorem handles the case of no sevens.

The main point is to supply an initial colouring for each
wheel or exposed arc. Here is why the possible cycles among
the sevens cause no trouble.

1. Delete the requested patch. All its components have at
   least three vertices. Under failure the earlier frontier
   argument produces a stalled set U. Each vertex of U has
   at least five neighbours in U. Write Y for U together with
   the small missing components of size one or two. Vertices
   outside Y are called losses. A vertex of Y touching two or
   more losses is blocked. Such a vertex belongs to U and has
   degree at least seven.
2. Suppose A is blocked. The frontier argument supplies a loss I
   adjacent to A and a different blocked vertex B touching I.
   Any blocked vertex touching I other than A equals B. Otherwise
   three large vertices are pairwise within two steps.
3. [Walk around I](../MettapediaFourColor/StraightPoleTied.lean)
   from a neighbouring loss to A, skipping B. This is possible
   because the link is a cycle. The first surviving vertex
   touches both I and the preceding loss, so it is blocked.
   It must be A. Call its predecessor D.

       B --- I --- A
              \   /
                D

4. At degree seven, I and D [exhaust the losses](../MettapediaFourColor/StraightPoleEighth.lean)
   at A. The earlier two-endpoint lemma forces another blocked
   vertex C distinct from A and B, adjacent to A or reached
   through a loss. Thus C is within two steps of A and three
   of B, using the edge ID if necessary. This contradicts the
   triangle restriction.
5. The frontier therefore has no blocked vertices. The
   [propagation argument](../MettapediaFourColor/StraightPoleBeyond.lean)
   supplies a single proper colouring of the entire exterior.
   Use it in the wheel and exposed-arc repairs. The weighted
   count above now applies directly.

For arbitrary degrees the same argument leaves only blocked
vertices of degree at least eight. Each has two distinct others
within two steps. The [stronger criterion](../MettapediaFourColor/StraightPoleLoopColour.lean)
therefore allows larger degrees when the distance-two graph
on vertices of degree at least eight is a forest, the triangle
restriction on all large vertices holds and the weighted deficit
above is less than 72. These hypotheses concern a reduced piece.
Adding a diagonal during an earlier split can shorten distances.

Lean checks the geometry, the joint exterior and the return
to the original map. The finite wheel checks are inherited.
This argument adds no finite repair table or Micromath premise.

### Three sevens anywhere

**Theorem.** A finite simple connected spherical triangulation
with maximum degree seven and at most three vertices of degree
seven [has a complete four-colouring](../MettapediaFourColor/ShortBoundaryThreeSevens.lean).
The sevens may even form a facial triangle. The same test can
be made [in each maximal piece separately](../MettapediaFourColor/ShortBoundaryThreePieces.lean).
The other options for a piece include two vertices of arbitrary
large degrees, even degrees throughout, or a capped antiprism.

Each reduction in the short boundary induction maps surviving
vertices injectively to original vertices with at least their
degrees. Both degree bounds therefore survive descent. Distances
could change, which is why the absence of a distance condition
matters. The smaller recursive calls strictly decrease the actual
dart count. It suffices to treat the capped cores. Here are the
two new arguments for those cores.

#### Starting the repair

Delete a wheel. In the frontier argument above, a **corner**
at a lost vertex I is a survivor A touching I and another loss
J adjacent to I. Each corner has degree seven, and I and J are
its only losses.

On the boundary of the losses, each I has two distinct corners.
It has at least one surviving neighbour. If that neighbour
were unique, both faces at their common edge would give further
losses, making three at the same survivor. There are thus two
surviving neighbours. Follow the link of I from a neighbouring
loss to a survivor, skipping any one specified survivor. The
first survivor on this walk is a corner. Do it again skipping
that corner.

    first boundary vertex      I -- A   I -- B
    second boundary vertex     K -- C   K -- D

If I and K were distinct and nonadjacent, no corner in the
first line could occur in the second. Its two losses have to
be adjacent. This would require four sevens. The
[boundary is therefore a clique](../MettapediaFourColor/StraightPoleFringe.lean).

A clique cannot hide deeper losses. In the link of a boundary
vertex, skip its other boundary neighbours. They are consecutive
since they form a clique on the link cycle. Walking on what
remains from a survivor to a deeper loss would exhibit another
boundary vertex. By connectedness [every loss is on the boundary](../MettapediaFourColor/StraightPoleAllFringe.lean).
But the deleted wheel includes two nonadjacent petals.
This contradiction supplies a proper joint colouring outside
every wheel.

#### Counting when repairs fail

Here the [inequality](../MettapediaFourColor/StraightPoleLossBudget.lean)
itself allows arbitrary degrees. Let H be the set of vertices
of degree at least seven. If the preceding wheel repairs fail,
every neighbour of degree at most six of a pentagon touches H.

Give every vertex of H ten units per neighbour. Read the
following amounts at its successive neighbours.

| Neighbour | Paid | Unused |
| --- | ---: | ---: |
| Pentagon touching only this large vertex | 10 | 0 |
| Pentagon touching two or more large vertices | 5 | 5 |
| Hexagon touching only this large vertex | 4 | 6 |
| Hexagon touching two or more large vertices | 1 | 9 |
| Large vertex | 0 | 10 |

Each pentagon touching H receives at least ten. Each bare
pentagon has five hexagonal neighbours, all touching H.
It takes two units at each of these. In the link of such a
hexagon, start at a large vertex. Only positions two, three
and four can be bare, and consecutive ones cannot both be
bare. Thus [at most two requests](../MettapediaFourColor/StraightPoleNearTwo.lean)
use the hexagon. With two or more large neighbours, at most
one request is possible and two units suffice.

Let L be the total number of unused units. Euler gives

    10 × number of pentagons + L ≤ 10 × sum of degrees in H
                         L + 120 ≤ 60 × |H|.

A large vertex touching another [leaves at least twenty unused](../MettapediaFourColor/StraightPoleEdgeLoss.lean).
The other large vertex costs ten and their two common neighbours
cost at least five each. Equality requires a unique large
neighbour. An isolated seven cannot touch a pentagon, by the
earlier seven-petal repair, so it leaves at least 42 unused.

For at most three sevens the only possibility is three sevens
and exactly twenty unused at each. This would pair off three
vertices, an impossibility. Thus a repair succeeds.

The [general residual theorem](../MettapediaFourColor/StraightPoleSlotGain.lean)
retains the inequality even if H contains larger degrees.
With at most three large vertices a failure requires an isolated
vertex of degree at least eight with at most three neighbours
that are not pentagons. Otherwise the same argument applies,
since four such neighbours cost at least 24.

**Verification.** Lean supplies the geometry, the inherited
finite wheel repairs, reconstruction and descent.
[Micromath](../../../tools/fourcolor/micromath/embedded/README.md#three-sevens)
checks the three elementary finite inferences. The new argument
uses no enumeration of triangulations or new colouring table.

### Count a rim once

**Theorem for reduced pieces.** Take a simple spherical
triangulation of minimum degree five with a vertex of degree
at least seven, no separating triangle, no induced square,
and a degree-five cap on every induced pentagon. Call vertices
of degree at least seven large. Impose two distance conditions.

* No three large vertices are pairwise within three steps.
* On vertices of degree at least eight, joining vertices
  within two steps gives a forest.

Count only large vertices with **no adjacent large vertex**.
If at most eight of those have degree 8 through 14, the
[triangulation has a four-colouring](../MettapediaFourColor/ShortBoundaryDeficit.lean).
More generally, weight degrees 8 through 14 respectively by
**8, 8, 8, 7, 6, 2, 1**. It suffices that the sum is below 72.
All other degrees cost zero. For the
[residual improvement theorem](../MettapediaFourColor/StraightPoleExposedGain.lean)
the supplied single-edge fields remove the forest hypothesis.

#### Leave the large vertex alone

Read a pentagon, a hexagon and a pentagon consecutively on
the rim of a large vertex V. The earlier shadow argument
[forces all five other neighbours](../MettapediaFourColor/StraightPoleGapLone.lean)
of the hexagon to have degree at most six under failed repairs.
Keep V in the exterior. Read the five others in order.

    V        5     a     b     c     5        V
    retained      a,b,c in {5,6}              same vertex

There are just eight width choices. The colour of V appears
once in the cyclic word. The first and last petals both
avoid that same colour. The other boundary positions record
all exterior restrictions, including shared vertices.
For each width choice, [four sweeps](../MettapediaFourColor/LocalPortTernaryFlanked.lean)
through the three colour pairings at every gap suffice. This
is a **computer-checked finite step** on rings of length 7
through 10. A sweep can use multiple exchanges. The
[route theorem](../MettapediaFourColor/StraightPoleFlanked.lean)
composes actual exterior recolourings and fills the entire
wheel. V is retained throughout, and its colour can change
with the exterior.

#### The short count

Let d be the degree of a large vertex with no large neighbour,
f its number of pentagonal neighbours, and T the sum of its
payments to bare pentagons as defined above. Consider failure.
The exposed repair and the earlier three-pentagon fan exclusion
forbid two pentagons two rim positions apart. Thus 2f ≤ d.
The earlier hot rim argument now gives f + 6 ≤ d.

Runs of pentagons have length one or two. Each run is followed
by at least two nonpentagons. Give each position two units.
A pentagon owes three units and makes no payment. The first
two positions after each run have four units and pay at most
two between them by the adjacent payment inequality. Their
spare units cover the run. The assigned pairs are disjoint.

    3f + T ≤ 2d             T ≤ 2 floor(d/2)
    6f + T + 36 − 6d ≤ min(2 floor(d/2), 18 − d,
                              36 + 3 floor(d/2) − 4d)

[Lean sums a local version](../MettapediaFourColor/StraightPoleTriplePayment.lean)
of the same argument. The outgoing credit is two at a
pentagon followed by a nonpentagon, one between pentagons,
zero just before a pentagon, and the payment otherwise.
Incoming and outgoing credits cancel around the rim.
[Micromath checks two overlapping windows](../../../tools/fourcolor/micromath/embedded/README.md#rim-payment).

At degree seven a single pentagon already suffices for repair.
At a large vertex touching another large vertex the payment
is zero and the earlier touching argument bounds f by d − 6.
Take positive parts of the remaining bounds to get the weights
above. Each bare pentagon receives at least six units, and every
other pentagon occurs on a large rim. Euler therefore forces
the sum of the weights to be at least 72 under failure.

The two distance conditions concern the reduced piece itself.
Short boundary reductions can change distances. This result
does not extend them automatically to every smaller piece.
No classical configuration count changes.

### Two pentagon neighbours

**The bound.** Write h for the number of vertices of degree
at least seven and D for the sum of their degrees in the dual
triangulation. In the [residual problem](../MettapediaFourColor/StraightPoleMassGain.lean)
a failure now requires

    D + 40 ≤ 20h.

Since D ≥ 7h, even three large vertices of unrestricted degrees
are too few. This argument uses the colourings on the required
exteriors. In particular it applies when a colouring after opening
each individual edge is available. For a direct application to
[reduced pieces](../MettapediaFourColor/ShortBoundaryMass.lean)
as defined above, the absence of a crowded set of large vertices
supplies the exteriors. In that case a sum of max(20 − d, 0)
over large vertices below 40 suffices for a colouring.

**Why count both flanks?** Read three consecutive neighbours
p, y, q of any large vertex. If p and q have degree five, and
y has degree five or six with just this one large neighbour,
there is a repair. Open the small arc around y, leaving the
large neighbour outside. For y of degree five its other neighbours
have degrees 5, a, b, 5 with a and b each five or six. For degree
six there are three intervening degrees. The
[short arc](../MettapediaFourColor/StraightPoleShortArc.lean)
and [long arc](../MettapediaFourColor/StraightPoleFlanked.lean)
laws use exchanges on a common exterior colouring. Thus failure
forces y to be large or to touch a second large vertex.

Use the [payment table](#three-sevens-anywhere) below. A hexagon
touching two distinct large vertices can be asked for help by
at most one bare pentagon. Exclude the two large positions and
their neighbours in the six-cycle. At most two consecutive
positions remain, and two consecutive bare pentagons are
impossible. Two payments of one unit therefore suffice.

Let F be the degree-five indicator and L(y) the unused units at y.
Check the following [inequality](../MettapediaFourColor/StraightPoleLossRim.lean).

    3 + 3F(p) + 3F(q) ≤ L(y) + 6F(y)

The right side is always at least six. When the left side
is nine the repair just described forces the right side to be
at least nine. Sum around the rim. Each pentagon occurs twice
as a flank and once as a centre, cancelling the flags exactly.
Thus each large vertex leaves at least three units per neighbour.
Euler bounds all unused units by 60h − 120, so 3D ≤ 60h − 120.

**Computer checks.** Lean checks the finite exchange sweeps,
including [four short arc widths](../MettapediaFourColor/LocalPortTernaryShortArc.lean),
and proves their application to actual components. The
[Micromath replay](../../../tools/fourcolor/micromath/embedded/README.md#two-rim-estimates)
covers the shared hexagon and the three-position inequality.
The residual implication still needs an improvement for maps
meeting the displayed degree bound.

### Contract toward a large vertex

**Theorem.** A finite simple connected spherical triangulation
with at most three vertices of degree greater than six has a
[complete four-colouring](../MettapediaFourColor/ShortBoundaryThreeLarge.lean).
Their degrees can be arbitrarily large. This also works when
the count is taken [separately inside each maximal piece](../MettapediaFourColor/ShortBoundaryThreeLargePieces.lean)
after splitting along separating triangles. A shared triangle
receives three different colours, so a permutation aligns its
two colourings.

The rim count above requires colourings of specific exteriors.
Here is why we can supply them without assuming a successful
colouring on the whole map.

1. Induct on the number of darts. The short boundary reductions
   produce smaller maps with no more large vertices. On the
   remaining core, every degree is at least five and every
   triangle is facial.
2. Suppose a low vertex of degree five or six touches a large
   vertex. [Contract their edge toward the large vertex](../MettapediaFourColor/ShortBoundaryErase.lean).
   The two common neighbours are exactly the third corners of
   the two incident triangles. Removing the two duplicate edges
   leaves a [simple spherical triangulation](../MettapediaFourColor/FanHoleFillSimple.lean)
   with [six fewer darts](../MettapediaFourColor/FanHoleFillBound.lean).
   Only the large endpoint can gain degree. Induction therefore
   supplies one colouring proper everywhere off the low vertex.
   No colour is promised at the deleted vertex.
3. Suppose a required exterior has no colouring. Peel vertices
   that can be restored by the four-position argument. Keep the
   [failure on the surviving set](../MettapediaFourColor/LocalPortFloodErase.lean)
   and include missing components of size one or two on its side.
   The earlier frontier argument forces a nonempty group of large
   vertices there, each with two distinct other members within
   two steps. So at least three large vertices survive on that side.
4. Some survivor must have two distinct neighbours on the other
   side. Otherwise the propagation rule crosses the frontier.
   The survivor has degree at least seven, since losing two
   neighbours would have made a lower degree restorable.
   Either missing neighbour, if low, would supply a colouring
   of the surviving set by step 2. Hence [both must be large](../MettapediaFourColor/LocalPortFloodFiveNeeded.lean).

A failed exterior would thus need at least **five** large
vertices. This supplies both wheel and arc exteriors even
with four. For three, the previous degree count now gives a
contradiction, completing the induction. At four the counting
step still allows failure.

**Verification.** Lean proves the geometric contraction,
transport back from its complete colouring and the descent.
The inherited finite arc and wheel checks remain computer
steps. This proof adds no colouring table and assumes no
classical configuration certificates.

### Why four large vertices suffice

**Theorem.** Every finite simple connected spherical
triangulation with [at most four vertices of degree above six](../MettapediaFourColor/ShortBoundaryFourLarge.lean)
is four-colourable. The count can also be taken
[inside each maximal piece](../MettapediaFourColor/ShortBoundaryFourLargePieces.lean).
No distances or upper bounds on degrees are prescribed.

In a reduced core with four large vertices the contraction
argument already supplies all required exterior colourings.
Euler leaves at most 60h − 120 units unused across h large
vertices under failed repairs. For h = 4 that is just 30 per
vertex on average. We prove that **every** large vertex leaves
at least 31, or a repair succeeds.

#### Pay only the actual demand

[Cap each payment](../MettapediaFourColor/StraightPoleSpend.lean)
at the recipient's total demand. This still pays the bill.
Read three consecutive positions around a large vertex. Write
p, y, q for their pentagon indicators and L for unused units
at the middle position.

* If y = 0, then L ≥ 6 + 2p + 2q. A large neighbour leaves ten.
  For a hexagon, place the large centre at position zero on the
  hexagon's own link. Only positions 2, 3 and 4 can request help.
  A pentagonal flank rules out the nearer end, leaving
  [at most one request](../MettapediaFourColor/StraightPoleOneFlank.lean).
  With two pentagonal flanks, the exposed repair forces a second
  large vertex in positions 2 through 4. This [rules out position 3](../MettapediaFourColor/StraightPoleTwoFlanks.lean)
  as well.
* If p = y = q = 1, the middle pentagon touches two large
  vertices or repairs. It leaves at least five.

These two observations give the
[local estimates](../MettapediaFourColor/StraightPoleSpare.lean)

    L + 8y ≥ 6 + 2(p + q)
    S = 3L + 20y − 10(1 + p + q) ≥ 0.

Equality S = 0 requires p + y + q = 2. On summing around a rim
of length d with f pentagons and total unused units B we obtain

    B + 4f ≥ 6d                 3B = 10d + sum of S.

#### What can leave at most thirty?

The second estimate forces d ≤ 9. There is no large neighbour.
Indeed, a large neighbour contributes S = 20 − 10(p + q).
Its two flanks each see both large vertices and each contribute
at least seven, or fifteen for a pentagon. [The three contributions](../MettapediaFourColor/StraightPoleTouchMargin.lean)
already total at least thirty, forcing 3B ≥ 100 even at d = 7.

* **Seven.** The first estimate forces at least one pentagon.
  The existing seven-position repair applies.
* **Eight.** We need at least five pentagons. Consider two
  adjacent positions together with their two opposites. Some
  such group has at least three pentagons since each position
  occurs four times in the eight groups. These positions
  [suffice for an octagon repair](../MettapediaFourColor/StraightPoleEightWindow.lean).
* **Nine.** All margins vanish. Subtract the counts in two
  successive triples to see that the first and fourth flags
  agree. Up to rotation the degrees are forced.

      5 5 6 | 5 5 6 | 5 5 6

  [One twelve-position boundary calculation](../MettapediaFourColor/LocalPortTernaryTripleNine.lean)
  handles this wheel. Lean checks four sweeps of the exchange
  test and [aligns the actual positions](../MettapediaFourColor/StraightPoleNineWindow.lean).

**Scope of computation.** The finite wheel exchange tests are
computer steps. The inequalities, periodicity and induction
above admit direct hand checks. The [Micromath replay](../../../tools/fourcolor/micromath/embedded/README.md#rim-margin)
checks the arithmetic and two short cyclic implications.
Lean carries the geometry, the complete witness and strict
dart descent. The [general residual theorem](../MettapediaFourColor/StraightPoleFiveGain.lean)
still requires an improvement on the remaining inputs with
five or more large vertices.

### When two hexagons ask for help

**Theorem.** A finite simple connected spherical triangulation
is four-colourable if at most five vertices have degree above
six. The [same bound inside each maximal piece](../MettapediaFourColor/ShortBoundaryFiveLargePieces.lean)
suffices. Large degrees and distances are unrestricted.
The [induction](../MettapediaFourColor/ShortBoundaryFiveLarge.lean)
uses smaller spheres with no more large vertices, measured
by actual darts.

#### One low petal starts the exchange

This part has **no bound on the number of large vertices**.
Use the shorter-map induction hypothesis in a reduced core.
Whenever a low vertex touches a large one, contracting toward
the large vertex supplies a colouring off the low one.

Now remove any set containing a low vertex and a neighbour.
If the outside failed to colour, peel it to a stalled
uncolourable set U. A low vertex outside U cannot touch a
large vertex, since deleting the low vertex would colour U.
[Adjoin all large vertices to U](../MettapediaFourColor/LocalPortFloodLowOutside.lean).
The removed edge still lies outside this enlarged set. Each
vertex on the inside with an outside neighbour has degree at
most six and belongs to U. Two outside neighbours would have
made it restorable. The earlier frontier propagation argument
rules out this separation. This supplies every needed wheel
and every needed arc, where one petal stays in the exterior.
On an arc the low petal used to supply the colouring must be
among those removed.

#### Why the two demands interact

Read a run **5, 6, 6, 5** around a large vertex. Each hexagon
leaves at least eight units. Suppose both leave exactly eight.
Neither can have a second large neighbour. Each needs a bare
pentagon, meaning a pentagon with no large neighbour.

* If the request comes through the edge common to both
  hexagons, expose the large centre. Around the first
  hexagon the five remaining positions have the degrees
  5, x, 6, 5, 6 or the reverse, with x equal to five or
  six. The bare pentagon forces the adjacent sixes.
  [These four arc repairs](../MettapediaFourColor/LocalPortTernaryCornerSix.lean)
  rule this out.
* Otherwise each request is opposite the large centre.
  The other vertex across the common edge sees a path
  **bare, hexagon, hexagon, bare**. It is itself a
  hexagon since it touches a bare pentagon. Its two
  remaining slots each touch a bare pentagon. None of
  its six neighbours can be large, contradicting the
  [coverage condition](../MettapediaFourColor/StraightPoleAcrossEdge.lean).

Thus one hexagon leaves at least nine. A second observation
handles **6, 5, 5, 5, 6** on an isolated large rim. The
middle pentagon needs another large neighbour. Its link has
five slots, so that neighbour must also meet one of the
[flanking pentagons](../MettapediaFourColor/StraightPoleTripleSurplus.lean).
This frees five more units.

#### Checking the threshold

With five large vertices, Euler allows at most 36 unused
units per large vertex on average. A rim leaving at most
36 has length at most ten by the earlier margin estimate.
A large neighbour forces length seven. Expose that neighbour
and read the other six degrees, capping degrees above six at
seven. Only [five rows](../MettapediaFourColor/LocalPortTernaryCornerSeven.lean)
meet the budget, and each repairs.

For an isolated large vertex of degree seven, the earlier
single pentagon repair applies. For degrees eight through
ten, count consecutive 66 edges A, isolated pentagons I
and 555 windows T around the rim, including wraparound.
The local lower bounds sum to B with

    3B = 10d + 8A + 10I + 5T.

Indeed, a hexagon contributes four units of margin per
hexagonal flank. A pentagon contributes ten, zero or five
according as it has zero, one or two pentagonal flanks.
The short cyclic alternatives are as follows.

| Length | Repair marks, read up to rotation | Remaining possibility at B ≤ 36 |
|---|---|---|
| 8 | 55..5... or 55...5.. | 5665 with B = 36 |
| 9 | 55..55... or 55.55.55. | 5665 with B = 36 |
| 10 | None needed | 5665 with B = 36 or 65556 with B ≥ 35 |

A dot allows either degree. Both remaining possibilities
exceed 36 after accounting for the shared demands.
[Every large vertex therefore leaves at least 37](../MettapediaFourColor/StraightPoleThirtySeven.lean)
if all repairs fail, contradicting Euler for at most five.

**Computer steps.** Lean checks the seven-position test on
six ternary slots, the three binary rim tests and the nine
new exposed exchange calculations. The [Micromath stream](../../../tools/fourcolor/micromath/embedded/README.md#rim-floor)
checks the four degree classifications. Lean proves their
geometric application, retains one complete exterior colouring
through each exchange and verifies strict descent. The
[unrestricted gain problem](../MettapediaFourColor/StraightPoleSixGain.lean)
still requires progress with six or more large vertices.

### Keeping several neighbours

A high degree can make a short boundary calculation quite
long. Keep that vertex in the exterior instead. Its neighbours
outside the wheel still see it, and they take part in the same
colour exchanges. The cost on our boundary is just one vertex
and, if the previous petal was removed, one incoming corner.

#### The joint law

Choose any subset of the neighbours of a hub. Keep them,
remove the hub and remove the remaining neighbours. In the
reduced spherical geometry the removed zone is connected
through the hub. Read the new perimeter in order.

* A removed neighbour of degree d contributes d − 4 steps.
  Its new colour must avoid all d − 3 colours read along
  those steps, including the two ends.
* At a retained neighbour the colour must equal the actual
  colour there. Consecutive retained neighbours meet directly.
* Consecutive rim colours differ and some colour is absent
  from the rim. Give that colour to the hub.

The [forward](../MettapediaFourColor/LocalPortMultiArcForward.lean)
and [reverse](../MettapediaFourColor/LocalPortMultiArcBackward.lean)
corner proofs identify this word with the boundary of the
actual deleted zone. [Planarity](../MettapediaFourColor/LocalPortFloodMultiArc.lean)
allows exchanges on the exterior. If the word test succeeds,
[one route and a single colouring](../MettapediaFourColor/StraightPoleMultiArc.lean)
work for all the holes together. The final filling preserves
the entire resulting exterior. One removed low petal suffices
for supply from the smaller-map hypothesis. In the residual
problem the given edge fields supply the same start.

#### Where the law works

A dot below means a retained vertex of **any degree**. The
centre has degree equal to the row length.

    .555..          three pentagons
    .5555..         four pentagons
    .55655.         two pairs separated by a hexagon
    .555.555        two runs separated by opposite retained vertices

Hence a vertex of degree six through eight with at most one
neighbour other than a pentagon always gives a repair. Put
that neighbour at the first dot. [The proof](../MettapediaFourColor/StraightPoleCrowdedWindow.lean)
also accepts each displayed arrangement up to rotation.

Shortening both runs in the last row gives **.55.55**.
The [boundary game](../../../tools/fourcolor/constructive/opposite_retained.py)
now stalls. The two retained vertices occupy positions 1 and
5 of an eight-cycle numbered from zero. Among 274 proper words
up to colour permutation, 183 fail to fill directly. The
successive unresolved counts are 151, 135 and 127. For each
of these last words and each pairing of colours, the opponent
has a noncrossing matching of transition gaps keeping every
combination of paired interval flips within the set. This
opponent can change the matching after each move. Realizing
all those responses on one fixed exterior remains unproved.

#### How much of a large cluster can matter

Call a vertex large if its degree exceeds six. At a large
vertex of degree d, write m for the number of large neighbours.
Let b count low neighbours next to a large one in this link,
counting each low neighbour once. Let B be the sum of unused
units from the preceding argument. Under failed repairs,

    3B ≥ 10d + 20m + 5b.

To check the inequality, start each position with three times
its [local lower bound](../MettapediaFourColor/StraightPoleFloorSum.lean).
Move ten units **from each hexagon to each adjacent pentagon**
in the link. A large position keeps thirty. A pentagon with
no hexagonal flank gets at least fifteen, since it is shared.
With a hexagonal flank it gets at least ten, plus fifteen
from its own account if it also borders a large vertex. A hexagon keeps
at least ten even with two pentagonal flanks. Next to a large
vertex it starts with at least 27 and gives away at most ten.
[Summing](../MettapediaFourColor/StraightPoleRunCredit.lean)
cancels the transfers. Cut at a large neighbour. If two or
more low neighbours remain, the first and last give b ≥ 2.

Combine this with the earlier bound B ≥ 37. For d ≥ 8 the
inequality gives the following table. At d = 7 with m ≥ 2,
the only way for the local bounds to fall short is two
adjacent large vertices bracketing **55 6 55**. This is the
[split fan](../MettapediaFourColor/StraightPoleSplitFloor.lean)
above.

| m | 0 or 1 | 2 | 3 | 4 | 5 or more |
|---|---:|---:|---:|---:|---:|
| Guaranteed B | 37 | 43 | 48 | 54 | 60 |
| Maximum contribution to 60 − B | 23 | 17 | 12 | 6 | 0 |

Euler requires at least 120 in total. So failure requires
at least six large vertices with at most four large neighbours
each. If every large vertex has at least two large neighbours,
at least eight are required, since seven times 17 is only 119.
There is no bound here on how many other large vertices occur.

**Scope.** [The residual gain theorem](../MettapediaFourColor/StraightPoleDispersed.lean)
needs no new induction hypothesis. [The reduced-core version](../MettapediaFourColor/ShortBoundaryOpening.lean)
takes the full smaller-sphere hypothesis. Closure of the
degree budget under descent is open. The unconditional
induction still covers five large vertices per maximal piece.
The remaining selection problem includes maps reaching the
120 threshold and avoiding all the proved windows.

**Computer steps.** Lean checks the four boundary exchange
tests, the three-degree inequality and the seven-position
classification. [Micromath](../../../tools/fourcolor/micromath/embedded/README.md#large-neighbour-budget)
checks the local inequality and the classification. The
opposite-pair obstruction is a separate Python calculation.

### Surviving large vertices

**Theorem.** In a finite connected simple spherical triangulation
let L be the set of vertices of degree at least seven. Pick any
subset S of L. Give a member of S an allowance according to its
number m of neighbours **in S**.

| m | 0 | 1 | 2 | 3 | 4 | ≥ 5 |
|---|---:|---:|---:|---:|---:|---:|
| Allowance | 23 | 23 | 17 | 12 | 6 | 0 |

If every subset has total allowance below 120, the triangulation
[has a four-colouring](../MettapediaFourColor/ShortBoundaryBudget.lean).
The test can be made [in each maximal piece](../MettapediaFourColor/ShortBoundaryClusterPieces.lean)
using its own degrees. Even pieces and capped antiprisms are
also admitted by that assembly.

#### Why remember the edges?

Deleting a neighbour can increase a vertex's allowance. Thus the
total on L alone need not control a recursive call. Consider the complete graph
on four vertices in the counting problem.
All four together cost 48. Any three together cost 51.

Each smaller sphere comes with an injection of its large vertices
into L. Between the surviving representatives **every old edge
survives**. The checks are geometric.

* A clique cut takes induced shores. In a [four-cycle cut](../MettapediaFourColor/FourCycleBelow.lean)
  the added diagonal leaves the shore edges intact.
* A five-cycle cone has a new apex of degree five. Its old vertices
  retain the induced shore. The fan removes the apex. In the
  [pair fold](../MettapediaFourColor/PairHoleEdges.lean) only one
  representative of the merged pair survives, and the labelling
  fixes every surviving representative.
* [Splitting parallel edges](../MettapediaFourColor/DegreeParallel.lean)
  preserves adjacency after normalizing the shore.
* [Contracting a low neighbour](../MettapediaFourColor/ShortBoundaryErase.lean)
  into a large vertex can increase its degree. It retains all edges
  between survivors and creates no new large vertex.

Take the image of any subset of smaller large vertices.
The smaller map can only have **more** edges on this subset.
Its allowance is therefore at most the one on the image.
[Dualization](../MettapediaFourColor/ShortBoundaryFaithful.lean)
also respects the test since a degree-preserving injective graph
map exhausts every star it meets. This proves closure under all
the smaller calls. The preceding wheel argument now applies in
a reduced core. Each recursive call has strictly fewer darts.

#### Two ways to check the hypothesis by hand

**Independent vertices.** If no three large vertices are pairwise
nonadjacent, the test always passes. On any subset pick a vertex
of minimum internal degree m, and set it and all its neighbours
aside. Every vertex set aside costs at most the price for m.
The group costs at most 23, 46, 51, 48, 30 or zero in the six
columns of the table. Recompute the prices on the remaining
vertices. They can only rise. Repeat. The selected centres are
independent, so at most two groups are removed, costing at most
102 altogether. This is a [greedy argument](../MettapediaFourColor/StraightPolePacking.lean)
about a sum. No simultaneous colouring of the groups is needed.

**A regular spanning subgraph.** Forgetting edges can only make
the test harder. Suppose that on the large vertices we keep a
spanning graph of constant degree d. Each deletion increases
each neighbour's allowance by at most six. It removes the price
of the deleted vertex, which is at least the price for d.
The [net increase](../MettapediaFourColor/StraightPoleDeletion.lean)
is at most k = max(0, 6d − price(d)). Only subsets of size six or
more need checking, since five vertices cost at most 115.

| d | Maximum order | Initial bill at that order | k | Upper bound after deletions down to six |
|---|---:|---:|---:|---:|
| 2 | 7 | 119 | 0 | 119 |
| 3 | 8 | 96 | 6 | 108 |
| 4 | 9 | 54 | 18 | 108 |

Thus a cycle through seven large vertices qualifies, as does a
cubic spanning graph on eight. [Both criteria](../MettapediaFourColor/ShortBoundaryClusters.lean)
are sufficient. With six large vertices the single test on L
is already enough since each proper subset has at most five.

**Remaining problem.** Six mutually nonadjacent large vertices
cost 138. The argument does not decide such a map. In the
[residual problem](../MettapediaFourColor/StraightPolePackingGain.lean)
a failure requires three pairwise nonadjacent large vertices
that each have at most four large neighbours in the full graph.
The tests above do not establish universal coverage.

**Computer steps.** The new counting arguments use only the table
and induction. [Micromath](../../../tools/fourcolor/micromath/embedded/README.md#packing-prices)
checks the arithmetic. Lean checks the graph maps, termination
and assembly. The underlying wheel exchange tests still use
finite computations.

### Why a bare pentagon costs four

Count the degree-seven vertices. Also count each pentagon
touching a vertex of degree at least eight or a seven with
a large neighbour. Count such a pentagon only once.

**Theorem.** This sum is at least sixteen if the residual
problem fails. It is also at least sixteen in a smallest
uncolourable sphere under the smaller-map hypothesis
[used in the induction](../MettapediaFourColor/ShortBoundaryPressure.lean).
In particular, if all large vertices are isolated from one
another and have degree seven, at least sixteen of them are
needed. The [residual result](../MettapediaFourColor/StraightPoleSixteenGain.lean)
uses just the available edge fields for its starts. Here is
the obstruction argument in the reduced geometry.

#### What the edge totals miss

A bare pentagon p has no neighbour of degree above six.
Failed wheel repairs imply that its neighbours are all
hexagons, each touching a large vertex. A single hexagon
can meet two bare pentagons. So simply dividing the five
requests by two would charge just 2½ large-to-hexagon
edges to p. Their cyclic order forces at least four.

Draw the five neighbours of p in a ring. Mark a side if
its two ends meet the same second bare pentagon. Around
a shared hexagon z the large neighbour A and the two
bare pentagons p and q have to alternate with three
other positions. They cannot touch one another, and
there are only six places.

    link of z        A   d   p   r   q   *   (back to A)
    ring around p        d — z === r
                              marked

Thus z shares one side with the other hexagon r between
p and q. On its other side it shares a large neighbour
with d. A marked side cannot have a large common neighbour
as well. The [marked sides](../MettapediaFourColor/StraightPoleTwinSide.lean)
are consequently disjoint.

* No marks give five private hexagons and at least five edges.
* One mark gives two half shares and three private hexagons,
  hence at least four edges.
* Two marks give four half shares. The remaining hexagon sees
  a large vertex across each of its two sides. They are
  **distinct**. Otherwise the two ring neighbours of that
  hexagon, p and the common large vertex make a chordless
  four-cycle. So the remaining hexagon contributes two more
  edges and again the total is at least four.

A hexagon with two large neighbours can meet at most one
bare pentagon. The [accounting](../MettapediaFourColor/StraightPoleHexAccount.lean)
therefore never spends an edge twice, including when several
pentagons use the same neighbourhood.

#### The global count

Write L for the number of large vertices, D for the sum of
their degrees, F for all pentagons and T for those touching
a large vertex. At least T of the D incidences already go to
pentagons. The previous argument needs another 4(F − T)
going to hexagons. Euler gives F = D − 6L + 12. Hence

    4(F − T) + T ≤ D
    16 + (D − 7L) ≤ L + T.

Every vertex of degree at least eight contributes at least one
to D − 7L, cancelling its appearance on the right. A seven
with no large neighbour and even one pentagon already admits
the [single-pentagon repair](../MettapediaFourColor/StraightPoleSolo.lean).
This leaves precisely the [stated count](../MettapediaFourColor/StraightPolePressure.lean).

**Scope and machine checks.** This is a necessary condition.
Sixteen counted sites do not supply a successful repair by
themselves. The number of exposed pentagons can increase in
a smaller map, so this argument alone gives no induction on
the class with fewer than sixteen sites. Lean verifies the
geometry, the earlier wheel repairs, the count and both
applications. The short case split above is also checked in
[Micromath](../../../tools/fourcolor/micromath/embedded/README.md#marked-pentagon-sides).

### Bare pentagons form disjoint pairs

Join two different bare pentagons when they have a common
neighbour. **In a failure of the residual gain, every vertex
of this new graph has degree at most one.** A chain of three
already gives a [strict improvement](../MettapediaFourColor/StraightPolePartnerGain.lean).
The proof uses the supplied single-edge fields. The
[residual equivalence](../MettapediaFourColor/StraightPoleMatching.lean)
also keeps the sixteen-site condition. Both assertions are
necessary conditions for failure. Neither gives an example
of failure.

#### How the two sides meet

The preceding argument shows that a shared hexagon determines
a shared side. A hexagon can see at most two bare pentagons,
so [two different partners](../MettapediaFourColor/StraightPolePartner.lean)
give disjoint sides. Turn the ring of the middle pentagon p
until they are ab and cd. Across these sides sit pentagons
t and r. The fifth neighbour of p is position 0 on the
exterior. The four named neighbours of p are hexagons.

    t ---- a ---- p ---- d ---- r
      \   /     /   \     \   /
        b ------------------ c

The five interior triangles, in order,
are tab, abp, bpc, pcd and cdr. The [star construction](../MettapediaFourColor/LocalPortTandemSupply.lean)
only needs the degrees of these seven vertices. Reading the
other neighbours in cyclic order gives ten exterior positions.

    vertex      exterior positions
      p                   0
      a                 0 1 2
      t                 2 3 4
      b                   4 5
      c                     5 6
      r                       6 7 8
      d                         8 9 0

#### What each side must remember

Fix one proposed colour P for p, different from position 0.
On the left, record all colours of b attainable by colouring
a,b,t together. Avoid their exterior neighbours and keep a,b
different from P. On the right do the same for c using d,c,r
with **the same P**. Both lists must be nonempty and their
union must contain two colours. Indeed, take one choice per
side. If they agree, change one choice to the second colour
on whichever side offers it. Recover the witnesses on that
side. This proves the [join rule](../MettapediaFourColor/LocalPortTandemChoices.lean).
Two identical singleton lists explain why mere existence on
each side would lose information.

Open one edge incident with p. This gives a field proper off
p, hence the two wings are already coloured with different
colours on b and c. The centre is the only missing constraint.
A [finite Lean check](../MettapediaFourColor/LocalPortTandemReach.lean)
starts with the fillable words and closes backwards under
the planar exchanges. Four passes through ten gaps and three
colour pairings suffice to include **every word supplied by
a field proper off p**. This is a computer step. Four passes
do not bound the route by four switches.

#### Why the exterior is real

An exterior vertex may occur twice. The
[boundary argument](../MettapediaFourColor/LocalPortPlateSides.lean)
proves that boundary edges occur once even up to reversal.
[Connectedness](../MettapediaFourColor/LocalPortPlateInside.lean)
and the cyclic orders then give the
[planar exchange condition](../MettapediaFourColor/LocalPortPlateDivide.lean)
on this actual exterior. Every occurrence reads the same
field. Every exchange is made on whole components.
[Reconstruction](../MettapediaFourColor/LocalPortPlateRestore.lean)
preserves the resulting field everywhere outside the seven
centres. The [native application](../MettapediaFourColor/StraightPoleTandem.lean)
returns a complete colouring.

[Micromath](../../../tools/fourcolor/micromath/embedded/README.md#two-colour-lists)
checks the two-list rule. The geometry and the ten-position
exchange check are proved in Lean. A lone pair and a bare
pentagon without a partner still need other arguments.

### Why the last shared pair disappears

The preceding repair does not need the degree of the fifth neighbour
of p. In the case of a bare pentagon p we know more. All five
neighbours are hexagons. **Use that extra hexagon in place of
one of the two outer pentagons.** One shared side now suffices.

#### The operation

Write a,b,c,d,e in order around p. Suppose the opposite vertex
q across ab also has degree five. There is no condition on the
other neighbours of q. Remove these seven vertices. The
[stars determine the exterior](../MettapediaFourColor/LocalPortCappedSupply.lean)
in the following order.

    vertex      neighbours on the boundary
       a          0 1
       q            1 2 3
       b                3 4
       c                  4 5 6
       d                      6 7 8
       e                          8 9 0

Try distinct colours for p,a,b. The triangle abq can be finished
independently of the path b,c,d,e,a **after fixing that triple**.
For the path, cross out the colours at the listed boundary sites
and at p. Also cross out b at c and a at e. For each remaining
choice at d, check that c and e each have a choice different
from it. Keep witnesses for one common choice at d. For example
the lists {0}, {0,1}, {1} permit each edge separately and fail
this test. [Micromath](../../../tools/fourcolor/micromath/embedded/README.md#one-middle-colour)
verifies both directions of this path test.

Here is the [computer step in Lean](../MettapediaFourColor/LocalPortCappedReach.lean).
Begin with the words filled by the test. Sweep through the ten gaps,
trying all three colour pairings at each. A new word can enter when
each permitted return gap gives a choice of exchange into the
previously accepted words. Five sweeps suffice for every proper
boundary word. The [route theorem](../MettapediaFourColor/StraightPoleCapped.lean)
realises the choices on the actual exterior, even if a vertex
is read twice. A colouring outside the wheel around p restricts to
the required exterior. No colour has to be fixed in advance at q.

#### Consequence on the sphere

If two bare pentagons share a hexagon, the argument locating a
[shared side](../MettapediaFourColor/StraightPoleTwinSide.lean)
puts them in the situation just repaired. So in a failure their
[neighbourhoods are disjoint](../MettapediaFourColor/StraightPoleNoPartner.lean).
Each bare pentagon needs five different hexagons and each such
hexagon needs a large neighbour. This time none can be shared.

As above write F for pentagons, T for those touching a large
vertex, L for large vertices, and D for the sum of large degrees.
Write X = D − 7L. The [count](../MettapediaFourColor/StraightPoleFiveDemand.lean)
and Euler give

    5(F − T) + T ≤ D
    F = D − 6L + 12
    30 + 2X ≤ L + 2T.

A pentagon touching an isolated seven already gives a repair.
Consequently T counts only the exposed pentagons defined above.
At most X of the L large vertices have degree above seven. Hence

    30 + X ≤ number of sevens + 2 × number of exposed pentagons.

This argument applies to the [residual gain](../MettapediaFourColor/StraightPoleUnshared.lean)
and [under the smaller-map hypothesis](../MettapediaFourColor/ShortBoundaryThirty.lean).
For the latter, the original projection reaches every vertex
because it preserves full stars and the target is connected.
The projection therefore preserves X exactly. Neither inequality
is used as an induction hypothesis. The tests with thresholds
sixteen and thirty can both be retained.

### Why twelve pentagons need direct contact

Call a pentagon **exposed** if it touches a vertex of degree at least
eight or a seven next to another large vertex. In a remaining
obstruction **at least twelve distinct pentagons are exposed**.
A stronger inequality below gives the extra cost of tall vertices.
In particular, arbitrarily many isolated sevens cannot support a
failure by themselves, even if their three-step neighbourhoods overlap.

#### Mark the last position

Take a bare pentagon p. All five neighbours have degree six
and each sees some large A. From A the positions adjacent to p
form a singleton or an adjacent pair. Indeed, nonconsecutive
positions would give a chordless four-cycle through p and A.
Thus [at least three distinct large vertices](../MettapediaFourColor/StraightPoleThreeVia.lean)
see p at distance two. At each of them mark the last position
adjacent to p, in the chosen cyclic order.

Suppose two consecutive positions z,t are marked at A by p,q
respectively. Then t misses p. The capped wheel above forbids a
common neighbour of two bare pentagons, so z misses q. The next
position after t misses q by definition. Thus t is a singleton.

The [six neighbours of t](../MettapediaFourColor/StraightPoleMarkedSix.lean)
include z,A and the other position flanking t at A. As q avoids A, it cannot be one
of those three vertices. The two remaining positions next to the flanks
cannot be q either, so q is opposite A on the link of t. In particular the other
tip y across zt sees q. Hence y misses p. In the link of z we
already have A,t,y in order. The vertex p sees neither A nor t
nor y, so the only possible position is opposite t. Write x
between p and y. Both x and y have degree six. This forces the
[strip](../MettapediaFourColor/StraightPoleStairAt.lean)

    p -- z -- t
     \  / \  / \
      x -- y -- q

with triangles pxz, xzy, zyt, ytq and degrees 5,6,6,6,6,5
in the order p,x,z,y,t,q. Erase z along its edge to A to get a
proper exterior. The [repair](../MettapediaFourColor/StraightPoleStairColour.lean)
works for every such exterior. Read the six vertices in that
order. Keep the last two colours together and try a new colour
different from both and from the incident exterior colours.
For the first two vertices just enforce the constraints already
present. When the strip does not fill directly, exchange actual
exterior components and try again. One sequence works for each
input. Boundary repetitions use the same vertex colour throughout.

#### Count from both ends

There can be no consecutive end marks. Distinct pentagons use
distinct marks, so a large vertex of degree d serves at most
floor(d/2) bare pentagons. In particular a seven can serve three.
Write B for the number of bare pentagons and E for the exposed
count. In a failure, an isolated seven has no pentagonal
neighbour by the existing wheel repair. Thus every pentagon
is bare or exposed. Counting and Euler give

    3 B ≤ sum floor(d/2)
    B + E = 12 + sum (d − 6)
    3 E ≥ 36 + sum [3(d − 6) − floor(d/2)].

The sums run over large vertices. The bracket costs zero at
seven, two at eight, five at nine and increases thereafter.

**Scope.** The [gain result](../MettapediaFourColor/StraightPoleStairGain.lean)
uses the given single-edge starts. The
[original-map inequality](../MettapediaFourColor/ShortBoundaryStair.lean)
uses full smaller-map induction with surviving large edges.
The bound on E need not survive contraction. The proof does
not assume that it does. [The remaining gain problem](../MettapediaFourColor/StraightPoleStairRemaining.lean)
retains both the inequality and the exclusion of the strip pattern.

**Computer steps.** The new finite calculation is a
[ten-site exchange test](../MettapediaFourColor/LocalPortStairReach.lean).
Lean checks seven in-place sweeps. This count measures passes
of the closure procedure, not switches in a repair. The arithmetic
above is independent of that computation.
[Micromath](../../../tools/fourcolor/micromath/embedded/README.md#spacing-contacts)
checks the five- and seven-site counts separately.

### Why one pair of links suffices with six large vertices

Here a vertex is **large** if its degree is at least seven. If the
triangulation has six large vertices and one touches two of the others,
[it has a four-colouring](../MettapediaFourColor/ShortBoundaryForty.lean).
The two neighbours need not touch each other. No upper bound on
their degrees or on the number of smaller vertices is required.

#### Follow a payment across one more corner

Take a large centre A with consecutive neighbours p, y, z. Suppose p
has degree five, y has degree six, and a bare pentagon b touches y.
Look at the six neighbours of y. The positions of p and b are
[opposite](../MettapediaFourColor/StraightPoleOppositeTips.lean).
Adjacency would put another pentagon beside b, and separation by
just one position gives the capped wheel. Thus b also touches z,
so z has degree six.

If A were the only large neighbour of y, the existing six-site
opening would repair this corner. A second large neighbour cannot
sit beside b. Its only possible position also touches p.
Thus [both y and p are shared](../MettapediaFourColor/StraightPoleFlankNeedsTwo.lean).
At y the payment is at most one unit. At p at least five units
are saved.

If A has no large neighbour, credit one unit from p to y. Even
two such requests use only two of the five units. The earlier floor
at p was zero, because p touches a hexagon along the rim.
[Summing around the rim](../MettapediaFourColor/StraightPoleFlankSum.lean)
cancels the credits. A hexagon now counts for ten units saved
when beside a pentagon and eight otherwise.

#### Why forty

When A touches another large vertex, leave the credits in place
at p. The hexagon beside it counts for nine when the other flank
is a hexagon, ten otherwise. The earlier estimate already suffices
at degree nine and above. For degree seven, a total below forty
leaves five previously repaired strings opposite the large
neighbour. For degree eight it leaves none.
[Micromath](../../../tools/fourcolor/micromath/embedded/README.md#hexagons-beside-pentagons)
checks these two small arithmetic steps. Lean checks the strings
and their use in actual maps.

When A has no large neighbour, two consecutive hexagons improve
the old estimate by at least four. Without consecutive hexagons
the old estimate is a multiple of five. Thus a total below forty
would force the old estimate down to at most thirty-five.
The old short-rim alternatives now give either an opening or a
run of three pentagons whose shared end saves another five units.
This proves the [forty-unit lower bound](../MettapediaFourColor/StraightPoleForty.lean).

#### Keep the bound through induction

The [fee](../MettapediaFourColor/StraightPoleAffordable.lean) for a
large vertex with 0, 1, 2, 3, 4, or at least 5 large neighbours
is now 20, 20, 17, 12, 6, or 0 respectively. A failure requires a
total of at least 120. Test every subset using its internal degrees.
This property survives a reduction because links between surviving
large vertices persist and extra links can only lower the fees.

With six large vertices, every proper subset costs at most 100.
Two links at one centre bring the whole set down to at most 117.
The result follows by strict dart descent. For the
[residual implication](../MettapediaFourColor/StraightPoleFortyRemaining.lean)
the only possible failure at six has a matching and isolated
vertices as its large-vertex graph. All six must save exactly forty,
since a single extra unit would break the global budget.

### Why all six large vertices cannot tie

**Theorem.** A spherical triangulation with at most six vertices of
degree above six is four-colourable. There is no upper bound on the
size of the triangulation, the six degrees, or their separation.
[The induction](../MettapediaFourColor/ShortBoundarySixLarge.lean)
uses the number of darts. The bound also works
[inside each maximal piece](../MettapediaFourColor/ShortBoundarySixLargePieces.lean)
after splitting on separating triangles, with degrees measured
inside that piece. The pieces may be coloured independently and
then aligned by permuting colours at their shared triangles.

In a remaining obstruction the first argument forces every large
vertex to save exactly 40. We will now obtain a second balance
sheet on the same map. It sums to zero, yet every large vertex
must end in surplus and every other vertex must at least break even.

#### Why fractional payments disappear

Read the savings around a large vertex. Each entry is 0, 5, 8, 9
or 10. Call an entry of at least 8 expensive. The previous flank
argument gives three [local rules](../MettapediaFourColor/StraightPoleExactAt.lean).

* A zero has an expensive neighbour.
* An eight has two expensive neighbours.
* A nine has two neighbours worth at least five, including at least
  one expensive neighbour.

Four consecutive expensive entries cannot fit. They cost at least
32. If they cost exactly 32, the two outside neighbours must also
be expensive. Otherwise every entry outside the block costs less
than eight. The second entry after the block cannot be zero,
since both its neighbours are outside. Each end of the block
together with its outside neighbour costs at least ten. Even on
a seven-cycle these positions are distinct. The cost is at least
10 + 8 + 8 + 10 + 5 = 41.

An eight would therefore lie between two nines or tens, counting
mixed pairs as well. This triple costs 26, 27 or 28. An eight or
nine outside the triple needs another expensive entry outside
it. Otherwise we would have four consecutive expensive entries.
Two more cost too much. The remaining entries are multiples of
five, incompatible with all three totals. With eights gone, the
number of nines must be a multiple of five, but five nines already
exceed 40. This [divisibility argument](../MettapediaFourColor/StraightPoleExactFives.lean)
has no bound on rim length.

In particular, every pentagon touches a large vertex. Otherwise
each of its neighbours would be a hexagon touching a large vertex
and paying one or two units toward this bare pentagon. This is
[impossible at equality](../MettapediaFourColor/StraightPoleViaFortyOne.lean).

#### The transfer across an edge

Use A for a large vertex, X for a hexagon, S for a pentagon
touching exactly one large vertex, and J for any other pentagon.
For an edge let m and x count the large vertices and hexagons,
respectively, among the two common neighbours of its ends.
[Both ends see the same pair](../MettapediaFourColor/StraightPoleReceiptRim.lean).
The table gives a signed receipt at the first end. Give the
second end its negative. Every omitted pair has receipt zero.

| Ends | Receipt at the first end |
|---|---|
| A S | 3 if x = 1, otherwise 0 |
| A J | −x |
| A X | −m − 2x |
| S X | 3 for (m,x) = (0,0), 2 for (0,1), 1 for (1,1), otherwise 0 |
| J X | −2 if m = 2, otherwise 0 |

At a pentagon or hexagon the total is nonnegative. Here is a
short way to reproduce the finite check. Mark the rim by degrees
5, 6 and 7+, in cyclic order. A five on this rim forces a large
rim vertex. The substring 5,7+,5 forces two large rim vertices.
Exclude three consecutive fives. On a hexagon also exclude
5,5,6,5 and its reversal. When reading a pentagon from a
hexagon, use J between two large vertices and S otherwise.
That gives a lower bound. Sum the receipts, restricting a centre
S to rims with exactly one large vertex.
[Lean checks these small rims](../MettapediaFourColor/StraightPoleLeastAt.lean)
and [proves that the geometric hypotheses imply the restrictions](../MettapediaFourColor/StraightPoleLowRules.lean).

#### A second transfer around a large vertex

Double the receipts on the spokes. Along the rim let every X
give its immediate neighbours 5 for S, 3 for J, 1 for A and
zero for X. This leaves the total at the centre unchanged.
At each rim position add twice its original saving, then subtract
10, or 20 if that position is A.

The [adjusted entries](../MettapediaFourColor/StraightPoleSecondTransfer.lean)
are all nonnegative.

* S has at least one X beside it. With one it gets 6 + 5 − 10 = 1.
  With two it gets 0 + 10 − 10 = 0.
* J gains one per adjacent X after the adjustment.
* A gains one per adjacent X.
* X starts with ten after the adjustment. Each flank costs five
  for S, three for J or A, and four for X. Equality needs two S.

Consequently, writing B for the signed receipt at the centre,
d for its degree and t for its number of large neighbours, we have

    2B + 80 − 10(d + t) ≥ 0.

Here d + t is at least eight. An isolated seven would either use
the earlier single-pentagon repair or face seven hexagons,
already saving too much. If B were nonpositive, equality would
hold everywhere. Any X then forces S, X, S, X around the entire
rim. On a seven-cycle this is impossible, leaving six pentagons
beside one large neighbour. On an eight-cycle the rim is all
pentagons or fully alternating. [All three cases repair](../MettapediaFourColor/StraightPoleExtremalRim.lean).
Thus every large vertex has positive B. The sum of receipts on the
whole graph is zero, a [contradiction](../MettapediaFourColor/StraightPoleOverForty.lean).

#### What still uses a computer

The three- and four-position rules used above include
[three new finite openings](../MettapediaFourColor/LocalPortTernaryBends.lean)
on boundary lengths six and eight. The
[alternating octagon](../MettapediaFourColor/LocalPortTernaryAlternatingEight.lean)
uses a twelve-position closure. Lean checks the applicable
colouring exchanges, the earlier repairs used here, and the
small arithmetic cases. [Micromath](../../../tools/fourcolor/micromath/embedded/README.md#signed-edge-receipts)
also checks the new local arithmetic. A hand-checkable derivation
of all the exchange tests remains open.

The [residual gain](../MettapediaFourColor/StraightPoleSixLargeGain.lean)
applies directly to the four-port argument. Its
[remaining implication](../MettapediaFourColor/StraightPoleSevenLargeRemaining.lean)
requires at least seven large vertices in the dual.
No classical configuration has been removed from the fallback.

### How to pay for a bare pentagon

**Theorem.** A spherical triangulation with at most seven vertices
of degree above six is four-colourable. There is no restriction
on their degrees or on how they meet. This also applies
[separately in maximal pieces](../MettapediaFourColor/ShortBoundarySevenLargePieces.lean).
Here is the new part of the [induction](../MettapediaFourColor/ShortBoundarySevenLarge.lean).

A large vertex a counts the savings at its neighbours. Call the
sum S(a). The original Euler budget for L large vertices says

    sum S(a) ≤ 60L − 120.

Use the signed receipts from the six-vertex argument below. Call
the total received B(v), for any vertex v. The sum of B over all
vertices vanishes. At vertices of degree five and six, B ≥ 0.

Instead of S(a), first count the **nominal** sum N(a). Each
neighbour contributes zero for a pentagon touching only a, five
for a pentagon touching another large vertex too, and ten
otherwise. This can only increase the sum. The difference
comes from hexagons next to a bare pentagon, one which touches
no large vertex. We want to prove

    215 ≤ 5N(a) + 4B(a)                       at each large vertex,
    sum (5N(a) + 4B(a)) ≤ 5 sum S(a)         over all large vertices.

Together they give 600 ≤ 85L. Even seven large vertices would
fall short by five.

#### The first inequality

Write d for the degree of a and t for the number of large
neighbours. The second transfer in the next section still gives
2B + 2N ≥ 10(d + t). It uses the nominal entries even when
S differs from N. Hence

    5N + 4B ≥ 20(d + t) + N ≥ 20(d + t) + 40.

This [bound works at every degree](../MettapediaFourColor/StraightPoleLargeValue.lean).
Only d + t ≤ 8 needs attention. A seven with no large neighbour
has only hexagons on its rim or a known repair. Seven hexagons
give 7 × 34 = 238. There remain two binary rim tests.

* A seven with one large neighbour has six other positions. Read
  them in order after the large neighbour. Below 215 we find four
  successive fives, a previous corner repair or one of the
  [new bends](../MettapediaFourColor/LocalPortTernaryOpenBend.lean)
  556565, 555656 and their reversals.
* An eight with no large neighbour has eight binary positions.
  Below 215 there are pentagons at a rotation of one of
  {0,1,4}, {0,1,5}, {0,2,4,6} or {0,1,3,6}. The last case
  uses the [offset octagon](../MettapediaFourColor/LocalPortTernaryOffsetEight.lean).

For these [tests](../MettapediaFourColor/StraightPoleRimQuote.lean)
one may undercount a pentagon as touching only a whenever its
flanks permit that. Such a pentagon must have a hexagonal flank
and no large flank. With one or two hexagonal flanks this counts
12 or 0, compared with 21 or 17 if it touches a second large
vertex.

#### Why the sums still work

Consider a hexagon y next to a bare pentagon b. A large neighbour
a of y has counted ten at y. At worst this exceeds the actual
saving by two, or by one if y touches two or more large vertices.
We must cover five times that difference on **each** edge ay.

* Every pentagonal neighbour of y other than b touches at least two
  large vertices. Indeed, the opposite-tip rule puts it next to a
  and the flank rule then forces another large neighbour. Thus y
  makes no net payment to any small neighbour.
* The two common neighbours of a and y each contribute one to
  the receipt at y if large, two if hexagonal and zero if
  pentagonal. A pentagonal flank forces the other to be hexagonal
  and y to touch a second large vertex. A large flank is itself
  a second large vertex.

With only one large neighbour y therefore receives four on ay.
Four times four covers ten. Otherwise y receives at least two
on each such edge and four times two covers five. The
[refund](../MettapediaFourColor/StraightPoleRefund.lean) is paid
from distinct receipts. All other small vertices still break even.
Summing and [cancelling the two ends of each edge](../MettapediaFourColor/StraightPoleWeighted.lean)
gives the second inequality.

#### Verification boundary

Lean proves the geometry, the bounds, the actual colouring repairs
and the induction. The binary tests (64 and 256 assignments) and
the boundary exchanges for the new openings on ten and twelve
boundary positions still use computation. [Micromath](../../../tools/fourcolor/micromath/embedded/README.md#weighted-rim-tests)
also checks the binary tests. The proof of
[seven-large gain](../MettapediaFourColor/StraightPoleSevenLargeGain.lean)
works in the four-port setting. The
[remaining implication](../MettapediaFourColor/StraightPoleEightLargeRemaining.lean)
concerns eight or more large vertices. No new classical certificate
removal is claimed.

### How to move a boundary before repairing it

**Local theorem.** Consider two adjacent degree-seven vertices A and B
in the spherical dual of the remaining internally six-connected cubic
case. Call a neighbour private if it is neither the other centre nor
a neighbour of that centre. Suppose

* the two common neighbours have degree six,
* each centre has at least three private neighbours of degree five,
* the fourth private neighbour of A has degree at most six.

There is no bound on the fourth private degree at B. Given the
existing smaller-map colourings in the form of `EraseLow`, these
conditions suffice for a [Tait colouring](../MettapediaFourColor/StraightPoleRichGain.lean).
In the residual problem the single-edge witnesses already supply
this input. There is no assumption about which colours they use.

#### The move

Remove the centre A and its neighbours. Look at a vertex x of degree
five just outside the resulting rim, shared by two consecutive petals.
Two of its neighbours are the removed petals. Three remain. In the
order along the rim write its neighbours as l and r, with the third
one t outside. The [rotation proof](../MettapediaFourColor/LocalPortSeamPocket.lean)
also gives the edges lt and tr. Move the rim from l,x,r to l,t,r
and erase the edges at x. Vertex t may already occur elsewhere on
the rim.

To see why separation survives, take any test labelling of the new
exterior and give x the label of t. Every separating bit for the old
exterior must agree across xt. Its restriction therefore reads the
same cut on the [new rim](../MettapediaFourColor/LocalPortRimStep.lean).

To return, choose **one** colour c different from the three colours
at l, t and r. Substitute c at x in the entire word and test that
word against the old continuation. This is
[necessary and sufficient](../MettapediaFourColor/LocalPortRimPocket.lean)
for a colouring agreeing everywhere else. A colour available at x
alone may fail the continuation. Conversely, when the test succeeds
there are no further edges at x to check.

[Whole-component exchanges](../MettapediaFourColor/LocalPortRimTransport.lean)
can be used before restoration in the new exterior and afterwards in
the old one. This transports the existence of a successful colouring.
A trajectory in the new graph need not lift step by step to the old
graph.

#### Why the pair supplies the move

If all four private neighbours of A are pentagons, the earlier
four-consecutive opening suffices. Otherwise there are
[four possible positions](../MettapediaFourColor/StraightPoleRichSupply.lean)
for the private hexagon. Beginning just before B the link reads

    6 7 6 | 6 5 5 5
    6 7 6 | 5 6 5 5
    6 7 6 | 5 5 6 5
    6 7 6 | 5 5 5 6

The two outside vertices across the edges from B to the shared
hexagons are [distinct private neighbours of B](../MettapediaFourColor/StraightPoleRichEnd.lean).
At most one of them can fail to be a pentagon. Use the other as x.

**Computer-only step.** For each of these four rows, Lean checks both
seam choices on a twelve-position rim. The
[transfer](../MettapediaFourColor/LocalPortTernaryTransfer.lean) starts
from words that fill the original wheel, pulls the test back across
the substitution, and checks four sweeps of exchanges. The sweeps
are proof computations, with no claim of a four-switch bound.
[Micromath](../../../tools/fourcolor/micromath/embedded/README.md#two-moving-positions)
checks a separate two-position version of the colour algebra.
Geometry and the wheel sweeps remain in Lean.

The [residual equivalence](../MettapediaFourColor/StraightPoleWithoutRich.lean)
now allows this pair to be excluded from a remaining obstruction.
It does not assert that every obstruction has such a pair. The
classical coverage and repair counts are unchanged.

### Why one calculation covers both orientations and shorter rims

Consider the following two triangles, with the displayed degrees.
The triangles share the edge Bp.

    A(7) -------- B(7)
        \        /    \
         \      /      \
          p(5) -------- t(5)

Suppose the five other neighbours of A each have degree five or six.
There is no further degree bound at B. Under the same native
hypotheses and smaller-map input as the preceding pair test, this
[configuration suffices](../MettapediaFourColor/StraightPoleTipGain.lean).
In particular, no restriction on the other large vertices of the
map is needed. The assertion uses the two triangles and the
neighbour bounds together.

Start with the link of A in order p,B,6,6,6,6,6. The outside vertex
across pB is t, since an edge in this geometry has at most two
[common neighbours](../MettapediaFourColor/StraightPoleSharedTip.lean).
Move at t by the preceding rule. Here is the **computer step** in Lean.
[One calculation](../MettapediaFourColor/LocalPortTernarySeamSeven.lean)
verifies seven sweeps on a fourteen-position rim. The intermediate
numbers are computed during elaboration. The kernel checks their
defining equalities.

Two mathematical operations extend the result.

* **Reflect.** Read the boundary backwards. A cut has the same two
  changes of side in the reversed order, up to exchanging the two
  sides. This follows by starting at one place and walking around
  the cycle. [Reflecting the cut](../MettapediaFourColor/LocalPortRimReverse.lean)
  keeps the same underlying exterior. The proof transports whole
  exchanges and the restoration colour, then reads the wheel
  colours in reverse. The
  [other orientation](../MettapediaFourColor/LocalPortTernaryOtherSeven.lean)
  needs only a check of the slot correspondence.
* **Shorten.** Each free pentagon contributes one rim edge instead
  of two. Insert the missing places temporarily. Use the existing
  insertion theorem to extend the field and restrict its exchanges.
  Each retained sector is contained in the old one. At the moving
  position both [incident edges survive](../MettapediaFourColor/LocalPortRimFlanks.lean).
  The same restoration colour avoids the same two neighbours and
  the same exterior colour. Check properness of the remaining rim
  on the actual exterior before invoking the continuation.
  This guard matters because deleting an entry from an abstract
  proper word can put equal colours side by side.

The [degree test](../MettapediaFourColor/StraightPoleTipSupply.lean)
therefore covers all 32 degree assignments and both orientations.
These are applications of one law. The proof never assumes that
each assignment occurs or that these assignments correspond to
distinct classical certificates.

[Micromath](../../../tools/fourcolor/micromath/embedded/README.md#when-a-restoration-survives-shortening)
checks when the forbidden colours permit this transfer for every
continuation. Lean proves which edges survive, the full exchanges
and the [residual equivalence](../MettapediaFourColor/StraightPoleWithoutTip.lean).
The remaining class need not supply these triangles.

### Why eight large vertices suffice

**Theorem.** Every finite connected simple spherical triangulation
with at most eight vertices of degree above six is four-colourable.
The [proof](../MettapediaFourColor/ShortBoundaryEightLarge.lean)
also works [piece by piece](../MettapediaFourColor/ShortBoundaryEightLargePieces.lean)
after splitting on separating triangles, measuring degrees in each piece.

#### Look two steps away

Take a vertex A of degree seven. Suppose p,y,t are consecutive
in its link and both p and t have degree five. If A is the only
large neighbour of p, use **p as the centre**. A and y are
consecutive in its link. The other vertex across their edge
is t, a pentagon. This is the missing fact for the moving
boundary construction above.

    p(5) ------- y(5 or 6)
      \        / \
       \      /   \
        A(7) ----- t(5)

Read p's link starting with y,A. Bound each of the other three
degrees by six. Two [exchanges](../MettapediaFourColor/LocalPortTernarySole.lean)
handle y of degree five and six. Reflection and shortening
supply all orders and smaller choices. The [geometric proof](../MettapediaFourColor/StraightPoleSoleSupply.lean)
and the [return to a complete colouring](../MettapediaFourColor/StraightPoleSoleGain.lean)
use the very same t.

#### Count and use the equality case

Use N and B from the seven-vertex argument above. For a large
vertex A put V(A) = 5N(A) + 4B(A). If no reduction succeeds, then

    V(A) ≥ 20(degree(A) + number of large neighbours) + 40
    sum V(A) ≤ 300L − 600                                  (L large vertices).

We improve the lower bound to **225**. Only degree plus number
of large neighbours at most nine needs a closer look. Read
the link using 5, 6 and H for degrees five, six and at least seven.
Let x and h count the sixes and Hs immediately flanking a position.

| Position | Contribution to the lower bound |
|---|---:|
| H | 50 |
| 6 | 50 − 8x − 4h |
| 5 known to touch another large vertex | 25 − 4x |
| other 5 | 12 if x = 1, otherwise 0 |

A pentagon next to H touches another large vertex. With no
flanking six it must also do so by the earlier flank argument.
At a seven we can [add the two-step test](../MettapediaFourColor/StraightPoleLinkCharge.lean)
just proved. A seven with no large neighbour already has a
repair or seven hexagons giving 238.

Here are the **computer steps**. With one H fixed at a seven,
check [six ternary positions](../MettapediaFourColor/StraightPoleSevenCost.lean).
At an eight check [seven or eight binary positions](../MettapediaFourColor/StraightPoleEightCost.lean)
according as it has one large neighbour or none. At a nine
check [nine binary positions](../MettapediaFourColor/StraightPoleNineCost.lean)
with no large neighbour. The tests refer to actual repairs
including the [new open links](../MettapediaFourColor/LocalPortTernaryEightGaps.lean)
and closed links up to a [fourteen-place rim](../MettapediaFourColor/LocalPortTernaryEveryOtherNine.lean).
The finite rim sweeps are also computer checks.
[Micromath](../../../tools/fourcolor/micromath/embedded/README.md#four-tight-link-tests)
checks the four cost implications.

The only way to have V(A) ≤ 225 and escape those repairs is
the following order up to rotation, at cost exactly 225.

    5 H 5 5 H 5 5

The sum bound gives 225L ≤ 300L − 600, hence L ≥ 8.
If L = 8, [everyone ties](../MettapediaFourColor/StraightPoleEquality.lean).
Call the first H in the display B and the initial pentagon p.
Look at the triangle A,B,p from B. In B's link one sees A,p,t
or the reverse, where t is the other vertex across Bp.
The two large neighbours of B are three steps apart by the
shorter arc, so t, two steps from A, [must have degree five](../MettapediaFourColor/StraightPoleStaggerLink.lean).
This supplies the last [eleven-place move](../MettapediaFourColor/LocalPortTernarySevenTie.lean)
at A. Here one tight link supplies the missing geometric information
at the other.

The [native step](../MettapediaFourColor/StraightPoleEightLargeGain.lean)
uses the smaller-map input at low edges. The triangulation
theorem discharges it by induction on darts. In the signed
improvement problem the existing single-edge witnesses suffice.
The [remaining implication](../MettapediaFourColor/StraightPoleNineLargeRemaining.lean)
now requires at least nine large vertices. The counting argument
does not ensure that two tied links meet in that range.

### Why a pentagon branch needs a leaf

Join two pentagons when they share an edge. In the triangulation
this is the graph induced by the vertices of degree five. In a
remaining obstruction each vertex in this graph has at most three
neighbours. **Every vertex of degree three has a leaf neighbour
or touches a vertex of degree at least eight in the triangulation.**
Here degree three and degree one refer to the pentagon graph.
The proof uses the native spherical hypotheses and the existing
input at low edges.

#### Why look beyond an edge?

Start with charge 6 − degree. Allow an arbitrary integer transfer
from u to v determined by the four degrees at u,v and at the
other two corners of the incident triangles, in order. Even
allowing different rules on the two orientations, a rule of this
form cannot give nonpositive final charge at all three links
below and their mirrors.

| Centre | Neighbours in cyclic order | Copies of each orientation |
|---|---|---:|
| 5 | 7 5 7 5 5 | 1 |
| 5 | 7 7 7 5 5 | 2 |
| 7 | 7 7 5 7 5 5 5 | 2 |

Check by hand. Including the mirrors cancels equal-degree
transfers. Before doubling, the first row sees two sevens
flanked by 5,5. The second sees two flanked by 5,7 and one
flanked by 7,7. The last row sees four fives, one flanked by
5,5, two by 5,7 and one by 7,7. The weighted counts match.
Transfers cancel with their receipts, while the initial sum
including both orientations is 2. Hence [some final charge is
positive](../MettapediaFourColor/StraightPoleEdgeBudget.lean).
The list is a formal sum of local views. Realizing those views
together requires more information.

#### What the adjacent link tells us

Let p have three pentagonal neighbours. Three consecutive fives
would already give a repair. In a five-cycle the only remaining
arrangement consists of a pair and an isolated position y. Each
gap touches a pentagon on both sides. The earlier small-link
rules force at least one large neighbour, then two. Unless p
sees degree eight or higher, its [ordered link](../MettapediaFourColor/StraightPoleBranchShape.lean)
is therefore

    y(5), A(7), b(5), c(5), B(7).

Suppose y touches another pentagon t. In the link of y,
the neighbours of p are A and B. The two remaining positions
[touch A or B](../MettapediaFourColor/StraightPoleBranchSide.lean).
Thus t lies across yA or yB from p. Move the corresponding
boundary position, carry out the exchanges, then restore the
same t and fill the wheel of p. The [nine-position check](../MettapediaFourColor/LocalPortTernaryTwig.lean)
uses three sweeps in one orientation and reflection in the
other. This is the computer step alongside the earlier
small-link repairs. Without a repair, [y is a leaf](../MettapediaFourColor/StraightPolePentagonLeaf.lean).

The first row of the table therefore forces a leaf or a repair.
Neither pentagon row could describe that leaf. This explains
precisely why cancellation in the local accounting does not
supply a trapped graph.

#### Two consequences of the same exchange

* Delete all original leaves and isolated pentagons. Any remaining
  branch has a neighbour of degree at least eight in the original
  triangulation. Where the maximum degree is seven, what remains
  has only paths, isolated vertices and cycles.
* In **any** induced set S of pentagons count each internal edge
  twice. The count is at most twice the size of S plus the number
  in S touching degree eight or higher. Each degree-three vertex
  in S with no such contact [uses a different leaf](../MettapediaFourColor/StraightPolePentagonCount.lean)
  in S. The two degrees sum to four.

Violating either bound [gives a strict improvement](../MettapediaFourColor/StraightPolePentagonGain.lean).
The [remaining problem](../MettapediaFourColor/StraightPolePruned.lean)
retains the lower bound of nine large vertices and permits
branches near higher degrees. The bounds alone leave even
unbranched clusters unresolved. [Micromath](../../../tools/fourcolor/micromath/embedded/README.md#matching-incidences-at-pentagon-branches)
checks the incidence identity and the shape test.

### Why tight links cannot touch

Write H for a neighbour of degree at least seven. A tight link
here has centre A of degree seven and cyclic order

    H 5 5 H 5 5 5

The earlier equality proof assumed that every large vertex had
this form. **Two adjacent tight links anywhere suffice.** In fact
one of the two, at B, can be replaced by a single arc of its link.
The arc must read A,p,t, in either direction, with B of degree
seven and t of degree five. Assume the native spherical hypotheses
and the existing erasure input at low edges.

#### Expose one neighbour

Call the other large neighbour of A C. Retain C and every edge
from C to the exterior. Reading from just after C gives either

    5 5 B 5 5 5 [C]           5 5 5 B 5 5 [C].

In either case p flanks B in this row. The outside vertex
across the edge pB is t. If B itself is tight, both positions
two steps away from A in B's link have degree five, so either
[arc supplies the move](../MettapediaFourColor/StraightPoleNextFive.lean).

A boundary of ten positions now suffices. Slot zero reads C.
The remaining nine start with one position, advance one place
per pentagon and advance three at B. The two possible seams
beside B in the first reading have indices 3 and 6. Reversing
the reading gives 7 and 4 in the second. [Reflection](../MettapediaFourColor/LocalPortArcReverseMove.lean)
keeps the graph and reverses the order in which the same
field is read.

#### Move one position

The seam t is strictly internal to the retained arc. In
particular, t cannot be adjacent to C. Its [three exterior
neighbours](../MettapediaFourColor/LocalPortArcPocket.lean) remain
exactly its two flanks and the replacement vertex. Erase t,
move this slot, make whole-component exchanges, restore one
colour for t, and make the second round of exchanges on the
restored exterior. The [full colouring](../MettapediaFourColor/LocalPortArcMove.lean)
agrees with that final exterior field, including at C. The first
round need not be a sequence on the restored graph.

The computer step is [two exchange tests](../MettapediaFourColor/LocalPortTernaryBranchArc.lean)
on this ten-position rim. Both use three sweeps. The reflected
cases require no further tests. [Micromath](../../../tools/fourcolor/micromath/embedded/README.md#contacts-between-two-tight-links)
checks the finite cyclic observations.

Consequently any adjacent large vertices in a remaining obstruction
have [combined value at least 451](../MettapediaFourColor/StraightPolePairValue.lean).
Both values are at least 225 and equality would force two tight
links. Thus the vertices of value 225 form an independent set.
The [new residual implication](../MettapediaFourColor/StraightPoleSpacedRemaining.lean)
excludes the one-sided contact above. It still permits many
large vertices with other link shapes.

### Four independent large vertices

In a finite connected simple spherical triangulation, call a
vertex large if its degree is at least seven. If no four large
vertices are pairwise nonadjacent, the graph is
[four-colourable](../MettapediaFourColor/ShortBoundaryChoices.lean).
In particular three cliques may cover all the large vertices,
with arbitrary edges between the cliques. For example, three
triangles can account for nine large vertices.

The [piece theorem](../MettapediaFourColor/ShortBoundaryChoicePieces.lean)
also allows different arguments on the two sides of a separating
triangle. Each maximal piece can have at most eight large vertices,
satisfy the independence condition, have all degrees even, be a
capped antiprism, or have at most four vertices. Count degrees
inside each piece.

#### Where the four come from

Work in the reduced geometry, assuming the exchanges and erasures
have all failed. Give a large vertex of value V weight
u = max(0, 300 − V), and write d for its number of large neighbours.
The global value inequality gives total weight at least 600.
The [link bounds](../MettapediaFourColor/StraightPoleLinkPrices.lean)
are as follows.

| Condition | Upper bound on u |
| --- | ---: |
| Any | 75 |
| d = 2 and the two large neighbours are adjacent | 60 |
| d = 3 | 50 |
| d = 4 | 35 |
| d ≥ 5 | 0 |

For degree seven one large neighbour is placed last. Lean checks
[the six remaining positions](../MettapediaFourColor/StraightPoleSevenPrices.lean)
over three degree tags each. Higher degrees use the linear bound
on V. The sum of weights across any large edge is at most 149
by the exposed arc argument.

Keep just the large vertices with d ≤ 4. Choose a largest independent
set I among them, breaking ties by greatest total weight. Each
unselected vertex has a neighbour in I. Call it private to x if x
is its only such neighbour.

* Replacing x by one private neighbour shows that neighbour weighs
  at most as much as x.
* Two private neighbours of x must be adjacent, or they could
  replace x and increase the size of I. Three are impossible.
  The neighbours of x form an induced cycle of length at least
  seven in this geometry.

Count twice the weight of each selected vertex and of each private
neighbour at its owner. Count each shared neighbour once at every
selected vertex it touches. This counts every weight at least
twice. For x of weight u with p private neighbours, put
s = min(75, 149 − u). The [charge at x](../MettapediaFourColor/StraightPoleLoad.lean)
is at most

    2u + 2p min(u,s) + (d − p)s.

This is at most 375. For d ≤ 2 and p ≤ 1 even the crude bound of
75 per term suffices. For d = p = 2 the three vertices have
weight at most 60 each. For d = 3 the bound is at most
100 + 225 + 25p ≤ 375. For d = 4 it is at most
70 + 300 − 5p. When u = 75 the cap on adjacent weights even leaves
three units spare. [Micromath](../../../tools/fourcolor/micromath/embedded/README.md#weight-at-a-selected-vertex)
checks this arithmetic.

Thus 1200 ≤ 375 |I|, forcing at least four selected vertices.
The [reduced obstruction](../MettapediaFourColor/StraightPoleSparseFourRemaining.lean)
therefore contains four independent large vertices with at most
four large neighbours each. For descent to smaller maps we use
only independence. The vertex injection reflects independence
back to the parent because it preserves edges between surviving
large vertices in the other direction. No bound on their numbers
of large neighbours is needed in the parent.

### Five connected pentagons

In the [reduced cubic setting](../MettapediaFourColor/StraightPoleClusterGain.lean)
with the existing low-edge erasures, take any connected set of
at least five pentagonal faces. If none touches a face of size
eight or more, the map has a Tait colouring. In the native gain
problem the single-edge witnesses supply the erasures. Here
connectivity means sharing edges. Work in the triangulation,
where a pentagon is a vertex of degree five.

#### A chain turns twice

Call a pentagon active if it has at least two pentagonal neighbours.
Let p be a pentagon with no neighbour of degree eight or more.
Suppose x and y are active neighbours of p that do not touch. Read the
neighbours of p in cyclic order as

    x, B, C, y, A.

All three gaps have degree six or seven. Indeed a third pentagon
would force a leaf by the branch argument below. Neither x nor y
is a leaf and each gap touches at least one of them.

Take another pentagonal neighbour t of x. The neighbours of x
form a five-cycle with B,p,A consecutive, so t touches B or A.
If t touches A, then t,x,p,y occur consecutively around A.
This gives a known repair, three consecutive pentagons at
a six or four at a seven. Thus t touches B. The [same argument](../MettapediaFourColor/StraightPoleRunEnds.lean)
at y gives a pentagon u across yC.

    t       u
    |       |
    x---p---y
     \  |  /
        A

The other side of the chain contains the edges xB, BC and Cy.
The diagram shows only the edges through A and along the chain.

#### Move both ends

Retain A as the first position of the boundary. The positions
opposite xB and Cy are t and u. With B and C both of degree
seven these are slots 2 and 8 of a ten-position word, counted
from zero. Each six shortens the word by one and shifts the
second slot back one.

Each end has three exterior neighbours, its two flanks and a
replacement vertex. [The two ends cannot be adjacent](../MettapediaFourColor/LocalPortRimApart.lean).
Otherwise the first end would be the second's replacement and
would touch its left flank, which lies outside the first end's
three available positions. Either replacement may occur elsewhere
on the boundary. They may even coincide.

Move first t and then u to their replacements. Each move preserves
the separation property needed for whole-component exchanges.
[Reverse the moves](../MettapediaFourColor/LocalPortArcDouble.lean)
in the same graph with one colouring. Restore u, permit more
exchanges, restore t and finish the wheel. The colours chosen at
one step constrain the next. The [Micromath calculation](../../../tools/fourcolor/micromath/embedded/README.md#two-separated-positions)
explains why projecting the two choices separately loses information.

The computer steps here are the exchange checks for
[the two sevens](../MettapediaFourColor/LocalPortTernaryRunFive.lean)
and [the three shorter cases](../MettapediaFourColor/LocalPortTernaryRunShort.lean).
Consequently, without a repair, every two active neighbours of p
must touch.

#### From local turns to a whole component

Let S be a connected set of pentagons, all with neighbours of
degree at most seven. Count pentagonal neighbours in the full
map, including ones outside S.

* If p in S has three or more, the branch lemma gives exactly
  three. One is a leaf. The other two form a triangle with p.
  Any further pentagonal neighbour of either would supply one
  of [three seam moves](../MettapediaFourColor/LocalPortTernaryTwigInner.lean),
  two related by reflection. Thus S stays inside the four
  vertices of [this star](../MettapediaFourColor/StraightPoleStarCluster.lean).
* Otherwise all pentagonal degrees in S are at most two. If two
  active vertices x and y in S touch, take the union of their
  pentagonal neighbour sets. This contains both x and y and
  has size at most four. Any further active neighbour of x
  touches y and has used up both neighbours. The same holds
  at y, so the union contains S by connectivity.
* Without such an edge, an active vertex has only leaves in S.
  Its star contains S. When no vertex is active, S has size at
  most two.

This [bound](../MettapediaFourColor/StraightPoleStemSet.lean)
holds for any connected set, even if the rest of the map has
arbitrarily large degrees. The [remaining gain problem](../MettapediaFourColor/StraightPoleClusterRemaining.lean)
allows separated small clusters and larger clusters meeting
faces of size at least eight. It still requires a general supply
argument.

### Eight pentagon clusters

In the [native reduced geometry](../MettapediaFourColor/StraightPoleEndGain.lean)
with the existing low-edge erasures, suppose every neighbour of
a pentagon is a pentagon or a heptagon. Then either there is a
Tait colouring, or both of the following hold.

* At least twenty faces have size at least seven.
* At least eight different connected components of pentagons
  each contain an active pentagon, one touching two or more
  pentagons. Each such component has three or four vertices by
  [the cluster bound](#five-connected-pentagons).

The bounds apply in particular when all face sizes are five
or seven. The general inequalities below apply with no degree cap.

#### Count the ends of runs

Work in the triangulation. Each degree-five vertex p sends a
vote to each neighbour of degree at least six, except when
both triangles on their shared edge have a pentagon as their
third vertex. Around the recipient, a run of pentagons votes
only at its ends. Among any three consecutive positions at
most two vote. Summing over all positions, a vertex of degree
d receives at most floor(2d/3). In particular a heptagon
receives at most four.

Write F for the number of pentagons and L for the number of
large vertices (degree at least seven). At a large vertex put
s = 4(d − 6) minus the votes received. This is nonnegative.
Euler gives F = 12 + ∑(d − 6) over the large vertices.

Charge each pentagon its loss, the positive part of four minus
the votes sent. An isolated pentagon sends five and one with
a single pentagon neighbour sends four. Hence, writing J for
the number of isolated pentagons, the total sent is
4F + J minus the total loss. Let X count the votes received
at degree six plus the losses at active pentagons touching a
vertex of degree at least eight. The [remaining loss](../MettapediaFourColor/StraightPoleEndBudget.lean)
is at least 48 + ∑s + J − X. Call the remaining active pentagons
low. Under the contact hypothesis X is zero.

#### Two ways to pay for the loss

Choose a largest independent set I of low active pentagons.
Each such pentagon lies in a selected closed neighbourhood.
The active neighbours of a low centre touch one another by
the two-end move. There are at most two of them by pruning.
The resulting [group](../MettapediaFourColor/StraightPoleEndGroup.lean)
loses at most six. With just two pentagonal neighbours the loss
is at most two, and at most one if they touch. A branch with
three loses at most four. Each active neighbour of a low branch
sits in its triangle and loses at most one, by the seam move.
Also, two selected vertices [cannot be joined](../MettapediaFourColor/StraightPoleEndReach.lean)
through pentagons avoiding higher degrees. The internal vertices
of a shortest such path would be active, and the two-end rule
shortens the path. Thus

    48 + ∑s + J ≤ 6 |I| + X.

For the other count give each pentagon three units and double
every low loss. A low pentagon wanting more than three units
has a leaf. For two separated pentagonal neighbours this follows
from the two-end rule. For branches it is the pruning lemma.
A leaf can give all three units. A branch can use a further
unit from each active neighbour, giving at least five extra
units in all. A leaf has just one possible claimant. An active
neighbour can pay only a branch, and any second claimant would
be in the same triangle and lose at most one. This proves
[there is no double use](../MettapediaFourColor/StraightPoleEndOwing.lean).
The doubled loss costs at most 3F. Substitution gives

    60 + ∑(2s − 3(d − 7)) + 2J ≤ 3L + 2X.

Each summand on the left is nonnegative by the vote bound.
Taking X zero proves both claims. [Lean](../MettapediaFourColor/StraightPoleEndRemaining.lean)
retains the two inequalities in the general gain problem.
[Micromath](../../../tools/fourcolor/micromath/embedded/README.md#votes-at-the-ends-of-runs)
checks the local arithmetic. The computer checks used for the
two-end and branch repairs are still required. Many separated
small clusters can satisfy both inequalities.

### One centre and three exceptions

Call a vertex large if its degree is at least seven. Suppose
some vertex a of a finite simple spherical triangulation has
at most three large vertices outside its closed neighbourhood.
Then [the triangulation has a four-colouring](../MettapediaFourColor/ShortBoundaryCentre.lean).
There is no bound on the number, sizes or mutual contacts of
the large neighbours. In particular a can itself be small.
The [assembly theorem](../MettapediaFourColor/ShortBoundaryCentrePieces.lean)
also allows a separate choice of centre in each maximal piece
after triangle splits, alongside the earlier base classes.

#### Why the neighbours pay for each other

In the reduced geometry, suppose every available repair fails.
Write V(x) for the weighted price and B(x) for the positive part
of 300 − V(x) on large vertices. Set B(x) to zero elsewhere.
The [global inequality](../MettapediaFourColor/StraightPoleWeighted.lean)
gives a total deficit of at least 600 before discarding negative
terms. Each large vertex has B(x) at most 75.

First take a large centre a. Mark the large vertices on its rim.
At each rim position x write m(x) for the mark, zero or one, and
k for the number of marks immediately to its left and right.
Assign x the price

    P(x) = 20 (1 + m(x)) + nominal(x).

Here nominal is zero on a pentagon with just one large neighbour,
five on other pentagons and ten elsewhere. The existing price
bound gives ∑ P(x) ≤ V(a). At every position

    2 B(x) + 25 k ≤ 2 P(x) + 50 m(x).

To check it, an unmarked vertex costs nothing. With a marked
flank it touches at least two large vertices, so P(x) ≥ 25.
A marked x has P(x) = 50. For k equal to zero, one or two the
[respective ceilings](../MettapediaFourColor/StraightPoleCentreTransfer.lean)
on B(x) are 75, 60 and 50. One flank supplies two adjacent large
neighbours of x, namely a and the flank. Two flanks give at least
three distinct large neighbours of x.

Sum around the rim. Each mark occurs twice as a flank. The extra
terms cancel and the entire rim bill fits inside V(a). Subtracting
the centre and its neighbours from the global deficit leaves
[at least 300 outside](../MettapediaFourColor/StraightPoleCentreBill.lean).
Three exceptions can pay at most 225.

For a small centre there must already be at least nine large
vertices by the eight-vertex theorem. The only possible case is
six large neighbours around a degree-six centre and three large
exceptions. Each neighbour sees a consecutive large, six, large
triple. The [link estimate](../MettapediaFourColor/StraightPoleCentreSix.lean)
bounds its bill by 62. This gives at most 6 × 62 + 3 × 75 = 597.

#### What happens when the centre disappears

A cut that drops a vertex can retain neighbours of that vertex
only on the common boundary. This [alternative](../MettapediaFourColor/StarImage.lean)
persists through further cuts. A cone apex has degree five and
cannot become a new large vertex. If a pair fold loses an old
vertex, its degree in the cone was at most four. The operation
erasing a low vertex into a large one [transports its neighbourhood](../MettapediaFourColor/ShortBoundaryErase.lean)
to the image vertex, allowing equality on the collapsed edge.

Consequently either a centre still covers all but three surviving
large vertices, or there are at most five boundary vertices plus
the three exceptions. In the latter case the eight-vertex theorem
applies immediately. Each recursive call has fewer darts. Complete
colourings of the smaller spheres feed the existing reconstruction
maps.

**Scope and computer checks.** The proof uses the earlier finite
wheel repairs and price tests. The six-centre estimate checks
81 assignments for the other four positions of a seven-cycle.
[Micromath](../../../tools/fourcolor/micromath/embedded/README.md#prices-on-a-cyclic-rim)
checks the three-position inequality and its equality condition.
Lean handles the arbitrary rim, the cuts and the induction.
[Residual gain](../MettapediaFourColor/StraightPoleCentreRemaining.lean)
still requires an argument when every vertex misses four or more
large vertices outside its closed neighbourhood.

### Two centres

In a finite simple spherical triangulation, mark the vertices
of degree at least seven. If the marks can be covered by two
closed neighbourhoods, [the graph is four-colourable](../MettapediaFourColor/ShortBoundaryRegions.lean).
A closed neighbourhood consists of a vertex and its neighbours.
The two centres can have any degrees, touch one another and
share neighbours. Either or both neighbourhoods can be replaced
by arbitrary sets of at most four vertices. The
[piecewise theorem](../MettapediaFourColor/ShortBoundaryRegionPieces.lean)
also lets the centres vary between maximal pieces separated by
triangles, with all earlier alternatives still available.

#### How the two accounts fit

Use the [one-centre argument](#one-centre-and-three-exceptions)
in the reduced geometry. Suppose the repairs fail. Give each
marked x the signed weight W(x) = 300 − V(x), and set W to zero
elsewhere. Write B for its positive part. The total weight is
at least 600. The account of a centre a consists of W(a) and
the sum of B over its neighbours. We show that each account is
at most 300, and if one reaches 300 the global total exceeds 600.

This convention prevents a subtle error. A vertex of very high
degree can have negative weight. When the two centres touch we
count each centre's signed weight once and charge its neighbour
only the positive part. At every other vertex the accounts count
nonnegative contributions, so overlap is harmless. Hence two
distinct centres cannot cover all the marks. A single centre
and four arbitrary marks would also cost at most 300 + 4 × 75,
which is impossible by the same strictness argument. With no
centres we use the earlier eight-vertex theorem.

#### Why equality fails

A pentagon touching at least three marked vertices forces
[global slack](../MettapediaFourColor/StraightPoleCentreSpill.lean).
It receives at least 3 × 5 units in the underlying budget.
Its own demand is ten, plus two for each adjacent pentagon that
touches no marked vertex. There are at most two such neighbours.
Thus at most fourteen units are needed. This makes the global
weight strictly greater than 600.

As before let m be the mark at a rim position x and k the number
of marked flanks. When x is marked and both flanks are marked,
the two triangles along the edge ax give a consecutive triple
in the link of x, with a between two marks. This gives
[B(x) ≤ 60 for a pentagonal centre and ≤ 49 otherwise](../MettapediaFourColor/StraightPoleCentreWide.lean).
For degree seven at x the test is on four other positions.
At higher degrees use the degree bound. Its borderline case,
degree eight with a hexagonal centre, gains twelve more units
in V(x). In the adjusted rim sum the hexagon contributes four,
and the two flanks at least one each. The conversion doubles
these six units.

For a marked centre the previous bound pays the rim. Without
global slack a pentagon cannot touch three marks, so the
[stronger inequality](../MettapediaFourColor/StraightPoleCentreStrict.lean)
holds at every position.

    2 B(x) + 26 k + 2 ≤ 2 P(x) + 52 m

Indeed when m is one the bill is at most 75, 60 or 49 according
as k is zero, one or two. When m is zero and k is two the
position must be a hexagon, of price 30. Otherwise price 20
suffices for an unmarked position. Summing leaves a full unit
to spare per position.

For a pentagonal or hexagonal centre the corresponding
[inequalities](../MettapediaFourColor/StraightPoleCentreLow.lean) are

    degree 5     B(x) + 15 k ≤ 30 + 60 m
    degree 6     B(x) + 25 k ≤ 50 + 49 m.

Next to a hexagon B(x) is at most 74, since a marked vertex
of bill 75 has no hexagon in its link. Summing around the rim
with M marked positions gives at most 150 + 30 M at degree five
and 300 − M at degree six. Equality at degree five needs all
five neighbours marked and forces global slack. A hexagon with
no marked neighbours pays nothing.

#### Why this survives a cut

There is one change to the induction for a single centre.
When a cut loses a centre we need either a substitute or at
most **four** surviving marks from that neighbourhood. At a
five-cycle, the [cone apex](../MettapediaFourColor/FiveCycleConeBelow.lean)
or [fan root](../MettapediaFourColor/FiveCycleFanBelow.lean)
sees the entire boundary. The [pair fold](../MettapediaFourColor/FiveCyclePairBelow.lean)
drops a boundary vertex, leaving at most four. If the centre
itself was folded away on the retained side its degree there
was at most four. Parallel-edge splits preserve the alternative.
Pull back both covering sets on the same vertex map. This proves
geometric supply without a chosen decomposition or colouring.

**Checks and scope.** The new seven-link test checks 243 labelled
triples and completions, with four consecutive pentagons excluded.
The earlier finite repair and price tests are still used.
[Micromath](../../../tools/fourcolor/micromath/embedded/README.md#three-transfer-rates)
checks all three local inequalities. The
[residual equivalence](../MettapediaFourColor/StraightPoleCentreRegionsRemaining.lean)
leaves open maps requiring at least three such regions. It does
not assert that such maps have no repair.

### Overlapping covers

Mark the vertices of degree at least seven. Assign nonnegative
rational weights to closed neighbourhoods and to sets of at most
four vertices. A finite simple spherical triangulation is
[four-colourable](../MettapediaFourColor/ShortBoundaryFractional.lean)
if every mark receives weight at least one and the total assigned
weight is at most two. The weights may differ from
[piece to piece](../MettapediaFourColor/ShortBoundaryFractionalPieces.lean).
No cover needs to be specified for a smaller sphere.

#### Why partial contributions can be added

Clear denominators. With denominator n we have at most 2n rows
with at least n hits at each mark. Expand rows assigned to a
centre to its whole closed neighbourhood. Keep a smallest
subcollection that still gives n hits everywhere required.
[No centre now occurs more than n times](../MettapediaFourColor/StraightPoleCentreFractional.lean).
An extra copy could be deleted, preserving n hits wherever
the deleted row contributed. The deletion works for every
vertex at once.

Use the signed weights W of the [two-centre proof](#two-centres)
in a reduced obstruction. A neighbourhood pays W at its centre
and the positive part of W on its rim. An exceptional set pays
only the positive part. At each vertex the contributions add to
[at least n times W](../MettapediaFourColor/StraightPoleCentreColumn.lean).

* For positive W, at least n rows cover the vertex.
* For negative W, at most n rows take a negative contribution.
  These are precisely the copies centred at this vertex.
* All contributions vanish when W is zero.

The total is at least 600n. Each row pays at most 300. Equality
would force the total of W to be exactly 600 and every row
to pay 300. [At least one row has a centre](../MettapediaFourColor/StraightPoleCentreRows.lean),
since otherwise at most 8n hits are available for at least nine
marks. Its equality forces the sum of W above 600, a contradiction.

When passing to a smaller sphere, pull back every row on the
same injection and intersect with the new marks. The tracking
lemma for two centres applies to each row separately. A surviving
mark still gets all the hits it needs. The geometric induction
and complete colouring reconstruction are unchanged. The
[residual problem](../MettapediaFourColor/StraightPoleCentreWeightRemaining.lean)
now requires failure of every such rational cover.

#### Four centres really can do more than two

Here is an unbounded example for
[double coverage](../MettapediaFourColor/ShortBoundaryRepeatedCentres.lean).
Keep two opposite edges of a tetrahedron. For each of its six
original edges add one new vertex on each side, joined to both
endpoints. Across each of the four removed edges join the two new
vertices instead. Each old triangular face now has a hexagonal
hole. From the new vertex along the kept edge the rim alternates
between new and old vertices.

Fill each hole by concentric rings of lengths 13, 10 and 6,
then cone the last ring to a point. Use indices starting at zero.
For an annulus put an inner vertex against each outer edge to
make a triangle. At each outer vertex walk the indicated number
of inner edges between successive such triangles, joining the
outer vertex to all vertices on that walk.

* From the hexagon take steps 4, 1, 3, 1, 3, 1. The inner vertex
  on the incoming edge at the first position is number zero.
* From length 13 take one step except at 0, 4 and 8, where the
  walk stays put. These three positions already touch two outer
  vertices. The corresponding positions 0, 3 and 6 in the next
  ring each touch three.
* From length 10 stay at 0, 3, 6 and 8 and take one step elsewhere.
  No two stays are consecutive. The last six vertices touch two
  or three outer vertices and one cone point each.

The old vertices have degree thirteen. The twelve vertices along
the old edges have degree seven. All later vertices have degree
five or six. Insert any number of extra length-13 rings with unit
steps before the first shortening. This preserves the marks.
The four old vertices see one another in matched pairs and each
edge vertex sees its two endpoints. Thus the four closed
neighbourhoods cover each mark twice.

Two old vertices miss both marks on the opposite edge. A vertex
other than an old one sees at most four marks including itself,
while each old vertex sees eight. Even one old centre and four
arbitrary exceptions miss marks. Hence no ordinary two-region
cover works. The [example generator](../../../tools/fourcolor/constructive/fractional_sphere.py)
checks the rotation links, Euler identity, degrees and covering
bounds for any chosen layer count. With no extra layers there
are 136 vertices. These example checks run outside Lean.
[Micromath](../../../tools/fourcolor/micromath/embedded/README.md#trimming-repeated-rows)
checks a finite version of the trimming step.

### Opposite wings

Work in the spherical dual of the [residual problem](../MettapediaFourColor/LocalGeometric.lean).
Call a degree-seven vertex crowded if at least five neighbours
have degree five. If no improvement is possible, two crowded
vertices cannot touch. Moreover, **each crowded vertex with no
neighbour of degree eight or more can be assigned a distinct
adjacent degree-seven vertex that is less crowded**.

#### Moving one boundary point

Take adjacent degree-seven vertices a and b. Let the third
vertices x and y of the faces at ab have degree five. Suppose
there is one more degree-five vertex across ax from b, and
another across by from a. These are the
[opposite wings](../MettapediaFourColor/StraightPoleOppositeWings.lean).
The other neighbours can have arbitrary degrees.

Hide a and four consecutive neighbours, namely the first wing,
x, b and y, leaving three neighbours visible. The second wing
is still on the boundary. It has lost two neighbours, so there
are only three to avoid when it comes back. Slide the boundary
across this vertex to its third remaining neighbour. Use
exchanges in the new exterior, put the vertex back with a
colour avoiding all three, and fill the wheel. The
[moving corner lemma](../MettapediaFourColor/StraightPoleMovingCorner.lean)
keeps one complete field throughout. The computer-only part
of this repair checks two ten-place layouts by
[five rounds of finite propagation](../MettapediaFourColor/LocalPortTernaryThrough.lean)
in the Lean kernel.

#### The counting argument

The earlier four-consecutive rule excludes any run of four
pentagons. So a crowded rim has exactly two gaps. Both cyclic
distances between the gaps are at least three. In particular
each gap has two pentagons on either side. A gap of degree six
would give one of the two words 555655 or 556555 after the
other gap is removed. Both are excluded by a separate
[finite wheel check](../MettapediaFourColor/StraightPoleCrowdedGaps.lean).
Thus both gaps have degree at least seven. If two crowded
vertices touched, the flanking pentagons would give opposite
wings.

Now consider a degree-seven vertex receiving a request from a
crowded neighbour. On the receiving rim mark pentagons by 1
and gaps by 0. The requester is the middle of 01010. The two
immediate neighbours are the shared pentagons, and either
outer position being a pentagon would give opposite wings.
There are at most two such middles on a seven-cycle. Starting
at one, only the positions two steps away can be others, and
they cannot both be middles.

Consequently any collection of s crowded vertices without a
larger neighbour makes 2s requests to at least s recipients.
[Hall's theorem](../MettapediaFourColor/StraightPoleCrowdedAllocation.lean)
gives the assignment. Its failure gives a
[proper colouring and strict gain](../MettapediaFourColor/StraightPoleAllocationGain.lean).
The [remaining implication](../MettapediaFourColor/StraightPoleAllocatedRemaining.lean)
still includes maps admitting this assignment.

### Directed requests

A heptagon a makes one request along an edge ab if b is not
a pentagon, the two vertices x,y flanking ab are pentagons
and at least one of them has a further pentagon next to it on
the rim of a. A request is counted only once along ab even
when there are two such extensions.

In the [native residual problem](../MettapediaFourColor/LocalGeometric.lean)
let L count vertices of degree at least seven. If every pentagon
touches only pentagons and heptagons, an improvement exists when
**L is at most 25**, or when at most **nine** components of
pentagons contain an active vertex. An active vertex touches two
or more pentagons. These conditions concern the given instance
with its edge openings. They need no premise about a smaller
instance of this type.

#### Why the direction matters

Suppose a request reaches b. Across ax there is an extra pentagon t.
Two new repairs use one conflict on the edge from x to a specified
neighbour z. The [opening](../MettapediaFourColor/StraightAxisGain.lean)
gives the same colour to x and z, with every other edge proper.

* If b is another heptagon and an extra pentagon lies across by,
  use [opposite wings](#opposite-wings). For an extra pentagon u
  across bx instead, the rim at x reads t,a,b,u,z up to reversal.
  Hide x and all but z on this rim. [Move the seam at y](../MettapediaFourColor/LocalPortArcMiddle.lean)
  one vertex out.
* If b has degree six, its side needs no extra pentagon. With the
  same order at x, leave both u and z visible. The degrees of
  u and z are unrestricted. Again move the seam at y.

The decisive information is the triangle a,b,y. Read its three
distinct colours from the **original** opening. They avoid the
colours on three lists along the new boundary. In particular
a and b both avoid the colour of z because both touch x. For
the first case the ten positions start at z and the lists are

    a    0 2 3 4
    b    0 6 7 8
    y    4 5 6

The new position 5 touches y. Its neighbours on the boundary
also touch y. [Lean reads these constraints](../MettapediaFourColor/LocalPortArcOpening.lean)
from the embedded graph. The three lists share entries. A
separate choice for each list would lose the triangle constraint.

It suffices to check exchange and restoration **on this domain**.
[One lemma](../MettapediaFourColor/LocalPortTernaryTriangleRoute.lean)
transports the three colours through normalization of the whole
word. The computer-only part uses eight propagation rounds for
[ten positions](../MettapediaFourColor/LocalPortTernaryMiddle.lean)
and for [both orders on nine positions](../MettapediaFourColor/LocalPortTernaryTwoHeld.lean).
The initial triangle only restricts entry. Its old colours need
not survive the exchanges. The final field agrees simultaneously
with the restored seam, all retained neighbours and the filled wheel.

#### A seven-position inequality by hand

Call a pentagon 1 and every other vertex 0. Write V for the
number of positions voting, namely the 1s other than the
centres of 111. Let I and O count requests received and sent.
For a heptagon with no repair,

    3V + I ≤ 11 + O.

Each incoming request is centred on 01010, by the two wing
repairs. Every 101 with an extra 1 immediately before or after
it sends a request. At most two positions can receive, by the
[seven-cycle argument](#opposite-wings). Any three consecutive
positions give at most two votes. Thus V ≤ 4, and V ≤ 3
already suffices.

With four votes there are at least two runs of 1s. There can
be at most three. For two runs, each has length at least two,
and one gap has length one. This gap sends, and neither gap
can receive. For three runs there are exactly four 1s and three
single gaps. Two gaps border the double run and send. Only the
third can receive. These cases prove the inequality.
[Micromath](../../../tools/fourcolor/micromath/embedded/README.md#net-votes)
checks the local bounds.

#### Sum without losing a request

Every request reaches a large vertex, since reaching a hexagon
would give the second repair. At a large vertex of degree d
use the [end counts](#eight-pentagon-clusters). Write

    s = 4(d − 6) − V,    t = 2s − 3(d − 7),
    e = 0 for d = 7,    e = 1 + 9(d − 8) for d ≥ 8.

The [local inequality](../MettapediaFourColor/StraightPoleWingCapacity.lean)
is 2 + e + 2I ≤ 3t + 2O. At seven this is exactly the previous
bound. Above seven use I + V ≤ d since a requesting neighbour
cannot also vote, and V ≤ floor(2d/3) ≤ d − 3.
[Summing](../MettapediaFourColor/StraightPoleWingTotal.lean)
cancels the two ends of every request. With X and J as in
the end count we get

    2L + ∑e ≤ 3∑t,
    180 + ∑e + 6J ≤ 7L + 6X.

The [second inequality](../MettapediaFourColor/StraightPoleWingBudget.lean)
holds without any restriction on pentagon neighbours. Under
the stated contact condition X is zero, so L ≥ 26 and
∑s ≥ L/3 ≥ 26/3. The earlier component count gives at least
(48 + 26/3)/6 components containing active pentagons, hence
at least ten. [Strict gain](../MettapediaFourColor/StraightPoleWingGain.lean)
follows if either bound fails. [Universal gain](../MettapediaFourColor/StraightPoleWingRemaining.lean)
remains open when the bounds are met.

### Nine large vertices

Every finite connected simple spherical triangulation with **at most
nine vertices of degree at least seven** is four-colourable. There
is no size bound, degree ceiling or separation requirement.
[The induction](../MettapediaFourColor/ShortBoundaryNineLarge.lean)
also works [piece by piece](../MettapediaFourColor/ShortBoundaryNineLargePieces.lean).
After cutting at separating triangles one can use this test,
even degrees or a capped antiprism independently in each large
piece. Degrees for these tests are measured inside the piece.

#### Why ordinary erasure suffices

The [directed requests](#directed-requests) argument used three
colours on a triangle in the presence of a specified edge conflict.
An inductive colouring after erasing x leaves z free of the
requirement that x and z match. The [outer list test](../MettapediaFourColor/LocalPortTernaryMiddle.lean)
can forget z on **both** lists at once. For example, on a ten-site
boundary the forbidden slots for the three triangle colours become
234, 678 and 456. The two shorter [reflected tests](../MettapediaFourColor/LocalPortTernaryTwoHeld.lean)
likewise drop the common slot. The actual three colours are still
tested together. These enlarged tests pass, so the [repairs](../MettapediaFourColor/StraightPoleErasedTip.lean)
work with a complete proper colouring off x. The existing smaller
spherical maps give that colouring and strictly decrease the dart
count without increasing the number of large vertices.

#### A local account

Give a vertex of degree d an initial balance of 88(6−d). By Euler
the sum is 1,056. If no repair applies, every low vertex finishes
at or below zero and each large vertex at or below 116. Nine
large vertices can account for only 1,044.

Write A for a large vertex and X for a hexagon. S is a pentagon
with exactly one large neighbour, J any other pentagon. For
each edge let m and x count large vertices and hexagons among
its two flanking vertices. The [fees](../MettapediaFourColor/StraightPoleLocalFee.lean)
below are paid from the second vertex to the first. Use the first
applicable column in each row. All other transfers here are zero.

| Receives from | First case | Next | Next | Otherwise |
|---|---|---|---|---|
| A from J | m=2 gives 18 | m=1 gives 39 | x=2 gives 35 | 44 |
| A from S | | | | 44+12x |
| A from X | m=0 gives 20+2x | m+x=2 gives 16 | | 12 |
| X from J | m=1 gives 10 | | | 0 |
| X from S | m=1 gives 10+10x | x=1 gives 12 | | 0 |

A pentagon without a large neighbour also pays 18 to each
neighbour. Finally a requesting heptagon pays six along each
directed request. Every payment has exactly one recipient.

* **At five and six**, treating a neighbouring pentagon as S
  gives an upper bound on the ordinary fee received. A possible
  extra 18 at a hexagon needs hexagon flanks and no pentagon
  two steps to either side. Two [short repairs](../MettapediaFourColor/LocalPortTernaryAcross.lean)
  also exclude 565 around five and 5665 around six. Together
  with the earlier exclusions these give the [low inequalities](../MettapediaFourColor/StraightPoleLowFee.lean)
  on words over three letters.
* **At a large vertex**, put 44 units on each nonlarge rim site.
  Let each X on the rim give 12 to each of its rim neighbours.
  This [bounds every fee](../MettapediaFourColor/StraightPoleCyclicFee.lean)
  from above. With h large neighbours, even allowing six extra
  per such neighbour for requests gives 44d−38h. The target
  is 88d−412. This settles d ≥ 10, d = 9 with h ≥ 1, d = 8 with
  h ≥ 2 and d = 7 with h ≥ 3.
* **Short rims** use exact flanks. A pentagon next to a large
  rim site or without a hexagon flank must be J. At seven the
  same holds if a pentagon lies two steps away. For requests at
  seven count every 01010 as a possible arrival and every other
  101 as a departure, with 1 marking pentagons. At eight or
  nine allow six per 5A5. The [short tests](../MettapediaFourColor/StraightPoleShortFees.lean)
  and the earlier tight-rim repairs finish the bound.

The [sum](../MettapediaFourColor/StraightPoleTenLarge.lean) gives
a native [gain](../MettapediaFourColor/StraightPoleNineLargeGain.lean)
and adds a ten-large-vertex floor to the [remaining problem](../MettapediaFourColor/StraightPoleTenLargeRemaining.lean).
The sum and the 44-unit estimate can be checked by hand. The small
cyclic tests and ternary boundary closures use kernel computation.
[Micromath](../../../tools/fourcolor/micromath/embedded/README.md#cyclic-fees)
checks the six finite fee comparisons through their repair
alternatives. The spherical induction and the validity of the
repairs remain Lean results.

### Five independent large vertices

Every finite connected simple spherical triangulation in which
**no five large vertices are pairwise nonadjacent** is
[four-colourable](../MettapediaFourColor/ShortBoundaryFourChoices.lean).
Here large means degree at least seven. In particular four
cliques may cover all the large vertices, with arbitrary edges
between the cliques. The [piecewise result](../MettapediaFourColor/ShortBoundaryFourChoicePieces.lean)
also admits pieces with at most nine large vertices, pieces
with even degrees and capped antiprisms.

#### A discount for shared neighbours

Keep the [edge account](#nine-large-vertices) with one change
from the original nine-vertex proof. When a large vertex receives
from J with one large flank, charge 39 regardless of the other
flank. This leaves room to transfer four units along a rim
edge from a pentagon to a large site. Even a site paying for an
incoming request keeps 4 + 4 − 6 = 2 units in that case.

More precisely start each nonlarge rim site with 44, each
large site with zero. Each hexagon sends twelve to each
neighbouring site and each pentagon sends four to each large
neighbouring site. This covers the fees and six per possible
request. There is [at least one unit spare](../MettapediaFourColor/StraightPoleFeeReserve.lean)
at a large site with a nonlarge flank. In particular an octagon
with two large neighbours can retain at most 44 × 6 − 1 − 176
= 87 after adding curvature.

Let u be the positive part of the final balance, and d the number
of large neighbours. In a reduced obstruction the
[credit bounds](../MettapediaFourColor/StraightPoleClusterCap.lean) are

| d | 0 or 1 | 2 | 2 with adjacent neighbours | 3 | 4 | 5 or more |
|---|---:|---:|---:|---:|---:|---:|
| Maximum u | 116 | 100 | 87 | 64 | 36 | 0 |

For a heptagon with two adjacent large neighbours the five
remaining sites matter. In addition to four consecutive
pentagons, the new [boundary tests](../MettapediaFourColor/LocalPortTernaryFiveRim.lean)
use 55565, 55665, 55655 and their reversals. The two outer
sites stay visible in each repair. The link bounds at seven
and the ternary closure checks use finite kernel computation.

Choose a largest independent set among the large vertices
with d ≤ 4, breaking ties by greatest total u. A private
neighbour of a selected vertex belongs to no other selected
neighbourhood. Private neighbours weigh at most as much as
their owner, are pairwise adjacent and number at most two,
as in [the earlier selection argument](#four-independent-large-vertices).
Every shared neighbour has at least two large neighbours and
thus weighs at most 100. For p private neighbours the doubled
weight [charged to one owner](../MettapediaFourColor/StraightPoleDiscount.lean)
is at most

    2(1+p)u + 100(d−p).

For d ≤ 1 this is at most 464. For d = 2 the three possibilities
are at most 400, 500 and 522 since p = 2 forces a triangle.
For d = 3 and 4 the maxima are 484 and 472 respectively.
Every weight is counted at least twice and their sum is at
least 1,056 by Euler. Four owners can cover only 2,088 of
the required 2,112. Thus [five exist](../MettapediaFourColor/StraightPoleFiveSparse.lean).

The [native statement](../MettapediaFourColor/StraightPoleFiveChoicesRemaining.lean)
retains the additional bound d ≤ 4 on the five selected vertices.
Only independence is carried through the [induction](../MettapediaFourColor/ShortBoundaryChoices.lean).
An edge between surviving large vertices in the original sphere
must still be present in the smaller sphere, so independence
pulls back. The number of large neighbours can change.

### Mixed neighbourhood covers

A large vertex has degree at least seven. Cover the large vertices
by sets with nonnegative rational weights. At each large vertex
the weights of the sets containing it must add to at least one.
For a set S multiply its weight by any applicable price below.

| What is known about S | Price |
|---|---:|
| Its size | 116 times its size |
| Its largest independent subset has size at most r | 261 times r |
| Some vertex is equal or adjacent to every member | 464 |

A total **strictly below 1,056** gives a [four-colouring](../MettapediaFourColor/ShortBoundaryMixedColouring.lean)
of a connected simple spherical triangulation. Weights here are
bookkeeping. Clear denominators to get n-fold coverage by repeated
sets of total price below 1,056n, the [definition in Lean](../MettapediaFourColor/StraightPoleLocalCover.lean).
The proof works [piece by piece](../MettapediaFourColor/ShortBoundaryMixedPieces.lean).
Examples include one closed neighbourhood with five exceptions
(464 + 580), one with no three pairwise nonadjacent exceptions
(464 + 522), and nine closed neighbourhoods covering each large
vertex at least four times (9 × 464 / 4). The remote vertices can be
any distance from the centre.

**Why one neighbourhood costs four sites.** In a reduced obstruction
let m be the signed balance after the [cyclic transfers](#five-independent-large-vertices)
at each large vertex and zero elsewhere. Its sum is at least 1,056.
Put u = max(m,0). The individual bound u ≤ 116 and the independent
set estimate applied to any subset give the first two prices.
Let a centre have degree d and h large neighbours, and write S
for the sum of u on its rim. Then

    S ≤ 116h,       S ≤ 98d − 31h,
    S ≤ 48d + 20h   if the centre is large.

To check these, mark each large rim vertex. At a marked site with
two marked flanks, [u is at most 67](../MettapediaFourColor/StraightPoleTwinCredit.lean).
With a large centre and one marked flank the site lies on a large
triangle and u ≤ 87. If i is the site's mark (zero or one) and
j counts its marked flanks, these statements give

    u + 49j ≤ 98 + 67i,
    u + 24j ≤ 48 + 68i   for a large centre.

Summing counts each mark twice as a flank. For d ≤ 6 the first
two bounds on S suffice, splitting at h = 4. For d ≥ 7 the centre
itself has m ≤ 528 − 44d − 44h. Adding this to the first and third
bounds gives two estimates for m + S. Their weighted average
in ratio 1 to 3 is 528 − 8d, at most 464 for d ≥ 8. At d = 7
use the first for h ≤ 3 and the third for h ≥ 4. This proves the
[neighbourhood bound](../MettapediaFourColor/StraightPoleNeighbourCredit.lean)
for all degrees.

**Why overlaps are safe.** The potentially negative term at the
centre matters. Expand each centre set to its whole neighbourhood,
then discard redundant sets until the cover is minimal. A given
centre occurs at most n times since its expanded sets are identical.
Hence positive balances count at least n times and negative ones
at most n times. The [sum](../MettapediaFourColor/StraightPoleCoverSum.lean)
would be both at least 1,056n and strictly below it.

[Transport](../MettapediaFourColor/ShortBoundaryTransferCover.lean)
uses one injection for all sets. Edges between surviving large
vertices persist, and each former neighbourhood remains covered
by one neighbourhood or has at most four surviving large vertices.
The price 464 works in either case. The [remaining case](../MettapediaFourColor/StraightPoleMixedRemaining.lean)
requires failure of every such cover. It remains open.

The two marked-flank bounds at degrees seven and eight use finite
kernel evaluation. [Micromath](../../../tools/fourcolor/micromath/embedded/README.md)
checks these cyclic inequalities separately. Neither computation
establishes geometric coverage on its own.

### Disjoint large stars

A [reduced sphere](../MettapediaFourColor/ShortBoundaryDisjoint.lean)
is four-colourable if no vertex sees two distinct vertices of degree
at least seven. Here a reduced sphere is a connected simple spherical
triangulation satisfying [Core](../MettapediaFourColor/FourCycleCore.lean)
and [Capped](../MettapediaFourColor/ShortBoundaryFill.lean). It is one
triangle atom, has minimum degree five, has a large vertex and has no
induced four-cycle. Every induced five-cycle has a degree-five centre
joined to all its vertices. In this geometry the separation condition
means distance at least three. Adjacent large vertices would share the
third vertex of a face. No bound on the number, degrees or arrangement
at distance three is needed. The argument does not assume smaller maps
are colourable. Adding diagonals at small cuts may change distances,
so this criterion is applied to the reduced piece itself.

**Count in halves.** Call a degree-five vertex a pentagon and a
degree-six vertex a hexagon. Suppose all the repairs fail.

1. Charge two units to the large neighbour of each pentagon that
   has one. Call the other pentagons bare. Around a bare pentagon
   each of the five neighbours is a hexagon with one large neighbour.
   Mark the edge between consecutive hexagons if that large neighbour
   is the same. Charge its large vertex one unit per such mark.
2. Each bare pentagon gives [at least two distinct charges](../MettapediaFourColor/StraightPoleTwoDemands.lean).
   The same large vertex cannot occur two positions apart, since
   the resulting four-cycle has no chord. With at most one mark
   there would be three consecutive unmarked edges. On each of the
   two middle hexagons the large neighbour must sit opposite the
   pentagon. Look at the other triangle on the edge joining those
   hexagons. Its third vertex sees both large neighbours, which is
   impossible. Distinct bare pentagons cannot use the same rim edge
   because they cannot share even one hexagon.
3. At a large vertex of degree d, let F count direct pentagons on
   its rim and B count marked rim edges. The local bill is 2F+B.
   Two direct pentagons cannot occur two places apart. A mark at
   edge i to i+1 [forces five hexagons](../MettapediaFourColor/StraightPoleStripSpace.lean)
   from i−1 through i+3 and excludes marks at i+1 and i+2.
   Thus at most one of the following five claims holds at any i.

       direct at i+1 or i+3       mark at i, i+1 or i+2

   Sum over i to get 2F+3B ≤ d. With B positive this gives
   2F+B ≤ 2d−12 for d at least ten, or for d at least eight
   with two marks. At seven F is zero. With one mark at eight or
   nine only three or four consecutive places remain. At eight
   an adjacent pair also repairs, so F ≤ 1. At nine F ≤ 2 by
   pairing places two apart. With no marks the
   [direct rim bound](../MettapediaFourColor/StraightPoleDirectBound.lean)
   gives F ≤ d−6.
4. Euler gives exactly 12 + ∑(d−6) pentagons, summing over large
   vertices. At two units each, demand exceeds total capacity by
   [24 units](../MettapediaFourColor/StraightPoleStripBalance.lean).
   Consequently at least one repair succeeds.

**Why five hexagons.** Read the rim locally as b,c,z,t,e, with
a bare pentagon p on the outer side of cz. Its two neighbours c,z
are hexagons. A second pentagon one step farther would give a
capped wheel or two opposite pentagons with two intervening
hexagons. These repairs force b and t to be hexagons. Continuing
past z, the first possible pentagon closes one of three strips.
The [two longer strips](../MettapediaFourColor/LocalPortStripTransfer.lean)
use the same four triangles pxz, xzy, zyt, yts. Retain the ordered
pair of colours on t,s through the join. The two continuations
inspect that pair together. The
[passage lemma](../MettapediaFourColor/LocalPortPlatePassage.lean)
rules out a reversed boundary edge in the longer turn by using the
centre of a five-cycle. These steps force e to be a hexagon and
exclude the next two marks. The [starting field](../MettapediaFourColor/StraightPoleManyPetals.lean)
and the [strip exteriors](../MettapediaFourColor/StraightPoleStripSupply.lean)
come from the actual sphere. A single field is carried through
the component exchanges and reconstruction.

**Computer checks.** The count can be followed by hand. The wheel
and strip repairs still use finite boundary closure, including a
14-site test at the octagon and the two strip ends of lengths
11 and 12. Lean checks the links from the rotation to these tests,
the exchanges and the global count.
[Micromath](../../../tools/fourcolor/micromath/embedded/README.md#reserved-rim-space)
checks the local count independently. The [remaining gain problem](../MettapediaFourColor/StraightPoleIntersectRemaining.lean)
now requires a vertex seeing two large neighbours. The classical
assembly is unchanged.

### Overlapping rims

[Four-colour a reduced sphere](../MettapediaFourColor/ShortBoundaryIncidence.lean)
as defined under [disjoint large stars](#disjoint-large-stars).
This time allow common neighbours. The following two conditions suffice.

* In any nonempty collection of large vertices, some member a has
  at most one other member within two steps, or at most one neighbour
  adjacent to another member. This is the negation of
  [CrowdedHigh](../MettapediaFourColor/LocalPortFloodCrowded.lean).
  It supplies a starting colouring on the exterior. For example, the
  graph linking large vertices within two steps may be a forest.
* At a large vertex of degree d, count the F pentagons on its rim.
  Score zero if d is seven or eight and there is no adjacent large
  vertex. Otherwise score F+7−d clipped to the interval from zero
  to six. The sum of the scores must be **less than twelve**.

In particular, arbitrarily many pairwise nonadjacent heptagons and
octagons are allowed if the first condition holds and no degree
exceeds eight. Higher degrees with at least seven non-pentagon
neighbours also cost zero. For the [native improvement theorem](../MettapediaFourColor/StraightPoleIncidenceGain.lean),
the given single-edge witnesses replace the first condition entirely.

#### Why the sum works

Suppose no repair works. Give each pentagon six units.

1. A direct pentagon with one large neighbour sends it six.
   If shared, send three to **each** large neighbour. A bare
   pentagon sends two to each large vertex within two steps.
   There are at least three, since each hexagon around it has
   a large neighbour and no large vertex can account for three
   consecutive positions or two nonconsecutive ones.
2. On one large rim let U count the unshared direct pentagons
   and L the distinct bare pentagons arriving. The bill is
   2L+3(F+U). [Mark](../MettapediaFourColor/StraightPolePackedSite.lean)
   a last position for each arrival, where the hexagon touches
   that pentagon and the next vertex does not. No two different
   arrivals use the same position. The short strip excludes
   successive marks. An unshared direct pentagon cannot occupy
   a marked position or immediately precede it. In the latter
   case the hexagon would see two opposite pentagons and the
   [two flanks](../MettapediaFourColor/StraightPoleLastRules.lean)
   of the direct one would both have to be large. Thus 2L+U ≤ d.
3. Set A=d−F, B=F−U and C=d−U−2L. Subtract the ordinary Euler
   allowance 6(d−6) from the bill. The exact difference is

       36 − 5A − 2B − C.

   This is nonpositive for A ≥ 8. At A=7, either B is positive
   or C is odd, so it is still nonpositive. For A ≤ 6 it is at
   most six times the clipped score. In the zero-score exception
   a heptagon permits no pentagon and an octagon permits at most
   one. The [four distances](../MettapediaFourColor/StraightPoleOctagon.lean)
   for two positions exhaust the octagon up to rotation and reversal.
   Thus A ≥ 7 there too.
4. Euler leaves exactly twelve more pentagons than the sum of d−6
   over the large vertices. The [excess](../MettapediaFourColor/StraightPoleEulerDeficit.lean)
   therefore has to sum to at least 72 sixths, forcing a score
   of at least twelve. This contradicts the hypothesis.

**Computer checks.** The count is by hand. The four octagon repairs
use finite boundary closure on 14 sites. The three new distances
use the same [verified update](../MettapediaFourColor/LocalPortTernaryStageRule.lean)
through nine rounds. [Micromath](../../../tools/fourcolor/micromath/embedded/README.md#overlapping-rims)
checks the slot inequality, pair coverage and clipped arithmetic.
Lean supplies the geometric and witness arguments. The
[remaining gain problem](../MettapediaFourColor/StraightPoleIncidenceRemaining.lean)
keeps both lower bounds. They are necessary conditions for failure,
not an example of failure. No classical certificate is removed.

### Sharing a rim

The [reduced sphere theorem](../MettapediaFourColor/ShortBoundaryToll.lean)
combines the preceding two criteria. Retain the exterior hypothesis
from [overlapping rims](#overlapping-rims). In the score from that
section, **erase the entire charge** of a large vertex when none
of its neighbours sees another large vertex. A total below twelve
still suffices. For example, take any number of pairwise nonadjacent
large vertices. Those of degree seven and eight can share neighbours
while every larger one stays at distance at least three from every
other large vertex. The [native gain theorem](../MettapediaFourColor/StraightPoleTollGain.lean)
uses the single-edge witnesses in place of the exterior hypothesis.

Here is why a distant large vertex can pay for *every* bare arrival.
Let its degree be d ≥ 9. Mark the last position of each bare arrival
on its rim. Call a pentagon on the rim a direct claim.

1. Direct claims cannot be two positions apart. Their middle neighbour
   would have to see a second large vertex. There are at most d−6
   direct claims by the [rim repairs](../MettapediaFourColor/StraightPoleDirectBound.lean).
2. A last mark at position i clears the five positions i−2 through
   i+2 of direct claims. A bare pentagon touching both i−1 and i
   uses the previous [strip argument](../MettapediaFourColor/StraightPoleStripSpace.lean).
   The new case is a single contact. The two adjacent positions must
   be hexagons, since a pentagon there would see two large vertices.
   Suppose a pentagon e occurs two steps to the right. Call the bare
   pentagon p, the marked hexagon z and the next hexagon t.
   Read the triangles away from the large vertex.

   ```
   pzy   zyt   yts   tsr   tre
   ```

   Here y is next to p and hence a hexagon. Both s and r are next
   to t and cannot be large. If s is a pentagon, y sees consecutive
   degrees 5,6,6,5. If r is a pentagon, use the short strip in
   reverse. Otherwise the five triangles give a
   [turning strip](../MettapediaFourColor/StraightPoleHookTurn.lean)
   with five hexagons between the two pentagons. Its repair rules
   out e. [Reflecting](../MettapediaFourColor/LocalPortPlateBack.lean)
   the rim order proves the left case with the same colouring proof.
3. For each i, at most one of the following four events holds.
   There is a direct claim at i or i+2, or a last mark at i or i+1.
   Summing gives 2F+2L ≤ d for F direct claims and L distinct bare
   arrivals. Each direct claim takes six units and each arrival two.
   For d ≥ 11 the bound implies 3F+L ≤ 3(d−6) by integrality.
   For d = 9 or 10 with a mark, only four or five consecutive slots
   remain. Pair the first and third, then the second and fourth.
   This gives F ≤ 2 or F ≤ 3, respectively, and the same inequality.
   Without a mark use step 1. Thus the whole bill fits.

The counting proof is by hand. **Computer checks remain** in the
repairs. The new [five-triangle repair](../MettapediaFourColor/LocalPortStripHookReach.lean)
uses five rounds of closure for an eleven-position boundary. It keeps
both colours on the common edge when combining the final triangles
and reconstructs one complete field. [Micromath](../../../tools/fourcolor/micromath/embedded/README.md#sharing-a-rim)
checks the slot inequality and both short arcs. The
[residual equivalence](../MettapediaFourColor/StraightPoleTollRemaining.lean)
requires a total of at least twelve from intersecting neighbourhoods
alone. It leaves unrestricted supply open. The classical ledger is unchanged.

### Paying for shared hexagons

Use the [same reduced sphere and exterior condition](#overlapping-rims).
At a large vertex a of degree d, let H count its large neighbours.
Count one junction J for each degree-six neighbour t of a which
has another large neighbour and lies in a triangle with a and a
pentagon. Count t only once even if two triangles qualify.
Let S be the preceding [score](#sharing-a-rim) at a, with zero
for a centre whose neighbours see no other large vertex.

Assign a the least of the following three numbers, keeping negative
values so that spare capacity can help elsewhere.

    6S,    3(12 + J − d),    2(18 − d − 2H).

A sum **strictly below 72** gives a
[four-colouring](../MettapediaFourColor/ShortBoundaryFunded.lean).
For example, one can mix the earlier zero-cost centres with any
centres satisfying d ≥ 12+J or d+2H ≥ 18. Every centre of degree
at least eighteen contributes at most zero. In the
[native gain problem](../MettapediaFourColor/StraightPoleFundedGain.lean)
the single-edge witnesses suffice for the exterior. No restriction
on overlap is needed for either local estimate.

#### How the extra payments cancel

Keep F direct pentagons, U of them private (one large neighbour),
and L distinct bare arrivals. Mark last visits as before.
Consider three consecutive positions z, t, u. Record each of the
following as zero or one.

    Is z a pentagon?       Is u a pentagon?
    Is z marked?           Is t marked?

Among the three events other than a pentagon at u, at most one can occur.
Indeed a mark is on a hexagon, two successive marks are impossible,
and the [predecessor of a mark](../MettapediaFourColor/StraightPoleBeforeLast.lean)
cannot be a pentagon. Two events therefore require a pentagon at u.
If t is small, it must then see another large vertex. With two
pentagons this is the protected middle site. A mark at t uses the
two large flanks forced by the opposite pentagons. For a mark at z,
[read the strip](../MettapediaFourColor/StraightPoleLastTurn.lean)
toward u. The strip argument only needs that t sees no second
large vertex, which gives the contradiction.

A double event pays one extra. If t is a hexagon, charge its
junction. If t is a pentagon, charge that shared pentagon. If t is
large, charge the shared pentagon u. **The latter two charges never
use the same pentagon twice.** A double event with a pentagon in
the middle requires a small predecessor, since its predecessor is
either marked or a pentagon. Thus at most F−U of the charges are
to pentagons. Each direct claim and each mark belongs to two
windows. [Summing cyclically](../MettapediaFourColor/StraightPoleRimCredit.lean)
gives

    2F + 2L ≤ d + J + F − U,
    3(F+U) + 2L ≤ 3(d+J) − 4L.

There is a second bound. Each private pentagon has a neighbouring
unmarked hexagon. Its neighbours on the rim are small, cannot both
be pentagons, and neither can carry a mark. Each available hexagon
serves at most two pentagons, so
[U ≤ 2(d−F−H−L)](../MettapediaFourColor/StraightPolePrivateBill.lean).
Consequently 3(F+U)+2L ≤ 4(d−H)−2L−(F−U).
Subtract 6(d−6) from the two bounds and use the earlier estimate
6S. Euler requires the total to be at least 72 if every repair
fails. Counting only the last bound would already require

    sum of large degrees + 4 × edges between large vertices + 36
        ≤ 18 × number of large vertices.

[Lean](../MettapediaFourColor/StraightPoleFundedRemaining.lean)
adds both necessary inequalities to the remaining problem.
[Micromath](../../../tools/fourcolor/micromath/embedded/README.md#paying-for-shared-hexagons)
checks the two local accounting rules. The sum is by hand and the
earlier finite strip and rim repairs still use computer verification.
Universal supply is open. The classical ledger is unchanged.

### Trimming triples

Consider the [same reduced sphere and exterior condition](#overlapping-rims).
A large vertex a with **no large neighbour** can pay for its rim
whenever the following two features are absent.

* Four consecutive pentagons on the rim.
* A contested hexagon t on the rim. It sees another large vertex and
  at least one of its rim neighbours is a pentagon. In addition,
  either both its rim neighbours are pentagons or a bare pentagon
  touches t or one of its two rim neighbours.

The conditions only matter at degrees nine through seventeen.
They allow overlap at pentagons and at other hexagons.
In fact the [colouring theorem](../MettapediaFourColor/ShortBoundaryTrimmed.lean)
allows **up to three exceptions**, even adjacent ones. To count
exceptions, first set aside every site that can already pay under
[the preceding test](#paying-for-shared-hexagons). In particular
this removes sites with d+2H ≥ 18, d ≥ 12+J or d ≥ F+7.

#### Why three pentagons can count as two

Here is a rim with a run x, y, z. Suppose the repairs fail.
Two pentagons two positions apart force a second large neighbour
at their middle site. A hexagon there would be contested, so the
middle is a pentagon. Thus every pair two positions apart is part
of a triple. Different triples are disjoint since four consecutive
pentagons are excluded.

The [five neighbours of y](../MettapediaFourColor/StraightPoleTripleEnd.lean)
occur in the following cyclic order, up to reflection.

    a   z   v   w   x   (a)

One of v and w is large. In the first case z is shared, in the
second x is shared. Together with y this gives two shared claims.
So the triple costs at most 3+3+6 = 12 units.

Remove the first position of every triple **from the count**.
No vertex or edge is removed from the map. The remaining K claims
satisfy F+U ≤ 2K and no two are two positions apart. The
[fitted wheel](../MettapediaFourColor/StraightPoleSubsetBound.lean)
only requires the selected positions to be pentagons. Its other
low positions may still be pentagons, so the bound K ≤ d−6
continues to hold.

For each last visit, the [same five positions](../MettapediaFourColor/StraightPoleClearZone.lean)
are free of claims as in the separated case. An adjacent claim
would force the marked hexagon itself to be contested. A claim
two positions away would need a contested intervening hexagon by
the strip argument, read from either side. Hence the earlier
spacing and short-arc argument gives 3K+L ≤ 3(d−6) for d ≥ 9.
The bill of 3(F+U)+2L fits.

Finally, each remaining site costs at most eighteen extra units.
For d ≥ 9 this follows from 2(18−d−2H). For seven and eight the
site must touch another large vertex to have any excess, so H ≥ 1
gives the same bound. Three sites can therefore pay at most 54 of
the required 72 units. The [native remaining problem](../MettapediaFourColor/StraightPoleTrimmedRemaining.lean)
requires at least four candidates and keeps the full signed sum.

**Computer checks.** The selection and payment argument is by hand.
[Micromath](../../../tools/fourcolor/micromath/embedded/README.md#trimming-triples)
checks the two local selection laws. Lean handles cyclic order,
the global inequality and reconstruction. The wheel and strip
repairs still use their earlier finite checks. The universal
implication and the classical ledger are unchanged.

### Counting the ends of runs

A run of pentagons on a large rim can be **arbitrarily long**.
Its interior vertices can use other rims. Here is a sufficient
[geometric test](../MettapediaFourColor/ShortBoundaryEndpoints.lean)
on the [same reduced spheres](#overlapping-rims), with the same
exterior hypothesis. Use the definition of a [contested hexagon](#trimming-triples).

* Count R large vertices of degree below eighteen which either
  touch a large vertex or have degree at least nine and a contested
  rim hexagon.
* Count B pentagons p with three or more pentagon neighbours
  satisfying the following condition. On the rims of two distinct
  large vertices a and b, p is flanked by pentagons. One of these
  flanks x is common to both rims and is itself flanked by
  pentagons on the rim of a. Count each p just once.

The condition **11R + 3B < 36** suffices for a four-colouring.
In particular eleven such pentagons are allowed when R is zero.
An example of the shape counted by B is

    rim at a      y — p — x — w
    rim at b      z — p — x

Here y, p, x, w and z are pentagons. The orders can be reversed.
A single long run at a need not contain any such p.

#### Why only the ends matter

Suppose no repair works. An end on the rim of a is a pentagon
without pentagons on both sides. A one-site run has one end.
A ring consisting entirely of pentagons has none. Give six units
to each end. At an isolated large vertex of degree seven or eight
(no adjacent large vertex), retain the [old charges](#overlapping-rims)
instead. Such a rim has at most one pentagon. Bare pentagons pay as before.

If p is interior at a, it sees another large vertex b by the
[flank repair](#two-pentagon-neighbours). In the five-cycle around p,
the two neighbours of a are pentagons. Either remaining position
for b is next to one of them, say x. Thus **both** rims contain
the pair p, x. Neither rim uses the special seven or eight rule.
If p is an end at b it therefore receives six units. A direct
pentagon that is never interior already receives six from a
single rim or at least three each from two rims.

What if p is interior at both? Two positions in a five-cycle
cannot share both their neighbours, so p has at least three
pentagon neighbours. The common flank x is either another
interior at a or b, which counts p in B, or an end at both.
In the latter case x receives twelve units and has **no other**
pentagon neighbour. To see this, read the link of x starting
with a, p, b. Each of the two remaining positions is beside a or b
and would make x interior there if it were a pentagon. Thus
[no surplus is spent twice](../MettapediaFourColor/StraightPoleSpareEnds.lean).

#### Why the ends fit

At a large vertex of degree d at least nine with no large neighbour
and no contested hexagon, two pentagons two positions apart force
a pentagon in the middle. Count every pentagon except the middles
of triples. [Shifting by one](../MettapediaFourColor/StraightPoleShiftedEnds.lean)
gives the same number as counting every pentagon except the
**first** of each triple. This remains true for overlapping triples.
The latter selection has no two positions at distance two.
Therefore the [fitted wheel and spacing argument](#trimming-triples)
pays for all ends and bare arrivals, within 6(d−6).

On **any** other rim charged by ends, write E for the end count and
L for bare arrivals. In three successive positions count the ends
and the last-visit marks on the final two positions. There are at
most two events. Three ends are impossible, a mark excludes an end
there and at its predecessor, and two marks cannot be consecutive.
The [cyclic sum](../MettapediaFourColor/StraightPoleEndWindows.lean)
gives 3E + 2L ≤ 2d. Thus 6E + 2L ≤ 4d. This pays for every
d ≥ 18 and costs at most 22 extra units at a smaller large vertex.
Euler requires 72 extra units. Failure therefore requires
22R + 6B ≥ 72.

The [stronger signed test](../MettapediaFourColor/StraightPoleDoubleMiddles.lean)
keeps the savings at degrees above eighteen and counts *all*
double middles and double ends, using only full-price rims for
double ends. Both tests reach the [native gain theorem](../MettapediaFourColor/StraightPoleEndpointsGain.lean).
The [remaining implication](../MettapediaFourColor/StraightPoleEndpointsRemaining.lean)
requires both to fail, along with the earlier necessary conditions.

**Computer checks.** The count is by hand. The earlier finite
wheel, flank and strip repairs still use computer verification.
[Micromath](../../../tools/fourcolor/micromath/embedded/README.md#ends-of-runs)
checks the three local counting rules. Lean proves their
geometric application, the simultaneous sum and reconstruction.
The argument supplies a sufficient condition and leaves the
classical proof unchanged.

### Pairing shared pentagons

The [new sufficient condition](../MettapediaFourColor/ShortBoundaryPairing.lean)
on the [same reduced spheres](#overlapping-rims), with the same
exterior hypothesis, has **no bound on double middles**.

* Large vertices are pairwise nonadjacent.
* At large vertices of degrees nine through seventeen, no rim
  hexagon is [contested](#trimming-triples).

No distance beyond nonadjacency is required between large vertices.
We can even allow exceptions. Start with the difficult sites of the
[trimming test](#trimming-triples). Drop each site of degree at least
nine whose rim has neither large vertices nor contested hexagons,
provided no pentagon on that rim has two adjacent large neighbours.
At most three remaining sites suffice. The
[signed sum](../MettapediaFourColor/StraightPolePairedBill.lean)
also keeps savings elsewhere, such as at very large degrees.

#### Why rounding down is legitimate

Read the rim of a large vertex a eligible for the new bound.
Write F for the number of pentagons and U for those with no
other large neighbour. Mark an edge between successive pentagons
when a second large vertex sees both endpoints. Let P count the
marked edges.

    Rim at a          x --- y --- z
    Neighbours of y   a  z  v  w  x  (a)

When x and z are pentagons the flank law forces a second large
neighbour at y. A hexagon at y would be contested. Thus y is a
pentagon and one of v, w is large. This marks at least one of
the two edges. In fact the [marked edges are disjoint](../MettapediaFourColor/StraightPoleDomino.lean).
The other common neighbour across each edge is determined by
the facial triangles. Two marks at y would make both v and w
large, yet they are adjacent.

Write K for the pentagons without another pentagon two steps
ahead. Each of the F−K remaining positions starts a triple, and
each marked edge can cover at most two such starts. Its two
endpoints are shared. Consequently

    F−K ≤ 2P ≤ F−U
    F+U ≤ 2(F−P) ≤ F+K.

This is why one may round (F+K)/2 **down** before charging six
units per pair. For L distinct bare arrivals the
[five-position clearance](../MettapediaFourColor/StraightPoleTrimPayment.lean)
gives F+K+2L ≤ d. Count a pentagon two steps ahead, a retained
position here, and a last-visit mark one or two steps ahead.
At most one of these four events can occur. Sum around the rim.

Thus 3(F+U)+2L ≤ 6⌊d/2⌋. This pays within 6(d−6) from
degree eleven onward. At nine and ten the earlier argument
handles rims with no run of four pentagons. Anchor such a run
at positions 0 through 3. At nine it already gives a repair.
At ten, a rotated pattern with pentagons at 0,1,2,3,6,7 gives
a repair. In its absence the [six remaining bits](../MettapediaFourColor/StraightPoleDecagonWords.lean)
give F+K ≤ 9, improving to 7 if there is a bare arrival. With
F+K+2L ≤ 10 this fits the available 24 units.

**Computer checks.** Lean checks the six-bit split and the two
repairs on fourteen boundary positions, at
[nine](../MettapediaFourColor/LocalPortTernaryRunNine.lean)
and [ten](../MettapediaFourColor/LocalPortTernaryRunTen.lean),
in addition to the earlier finite work.
[Micromath](../../../tools/fourcolor/micromath/embedded/README.md#disjoint-rim-pairs)
checks three local counting inequalities. Lean proves the
geometric hypotheses, the sums, [reconstruction](../MettapediaFourColor/StraightPolePairingGain.lean)
and the [residual equivalence](../MettapediaFourColor/StraightPolePairingRemaining.lean).
Universal coverage still requires dealing with four or more
exceptional rims when the earlier tests and the signed sum fail.

### Thirty units per heptagon

Suppose each pentagon touches only pentagons and heptagons.
Count the **distinct pentagons** on triangles of pentagons.
At most **32** suffice for [strict gain](../MettapediaFourColor/StraightPoleLeafGain.lean)
in the [native residual setting](../MettapediaFourColor/LocalGeometric.lean).
There is no bound on the number, degrees or mutual contacts of the
large vertices. The [original triangulation version](../MettapediaFourColor/ShortBoundaryLeaf.lean)
uses the reduced sphere hypotheses and `FewerWithStars`. The latter
supplies colourings of strictly smaller spheres with the specified
vertex injection and star and edge conditions. It would take a further
argument to close induction on the pentagon test alone.

Here is the [more general test](../MettapediaFourColor/StraightPoleLeafDeficit.lean).
Call a pentagon clean when all its neighbours have degree five or
seven. Let M count the other pentagons, T the clean pentagons on
triangles of pentagons, and Q the sum of d−6 over degrees d ≥ 8.
A repair exists if

    30 M + 11 T < 30 (12 + Q).

Indeed the number of pentagons exceeds the number of heptagons
by 12 + Q, by Euler. Under failure every heptagon can receive
at most 30 units. Clean pentagons can send at least 30 each, or
at least 19 on a triangle. [Sum by both ends of each edge](../MettapediaFourColor/StraightPoleLeafTotal.lean)
to obtain the opposite inequality.

#### Split fifteen, keeping the facing vertex

Say an edge has a mark if one of its two flanking vertices is
a pentagon. Consider consecutive heptagons A,B around a pentagon p.
Let t be the vertex across AB from p. The two triangles determine
the **same** t on both readings. Define

    s(t) = 10    for a nonpentagon
            4    for a pentagon touching no pentagon
            5    for every other pentagon.

If pA is marked and pB is unmarked, send s(t) to A and 15−s(t)
to B. If both are marked, send 10 to each. Also send 10 to any
heptagon with two pentagons flanking its edge to p. A pentagon
touching no pentagons sends 6 to each heptagon. When several
[claims](../MettapediaFourColor/StraightPoleLeafClaim.lean) reach the
same edge, use only the largest. This convention is safe because
the lower bounds below always sum over distinct recipients.

For a clean pentagon p the link gives the whole calculation.
Use x,y for pentagons and A,B,C,D,E for heptagons.

    A B C D E    five times six
    x A B C D    split fifteen on AB and on DC
    x A y B C    ten at A and twenty on BC
    x A B C y    fifteen on AB and at least four at C

The last row has xy closing the link. At most three neighbours
are pentagons by the [branch argument](../MettapediaFourColor/StraightPoleBranchShape.lean).
With three, the two heptagons either split twenty or each have
two flanking pentagons. These are all the [pentagon bounds](../MettapediaFourColor/StraightPoleLeafCredit.lean).

#### Why the seven slots suffice

Read the rim of a heptagon, separating runs of pentagons by gaps.
Four consecutive pentagons already give a repair. An interior
position receives at most 10. An end of a run of length at least
two receives at most 10, dropping to 5 across a single gap, or 4
if the facing pentagon touches no pentagons. Indeed with pentagons
p,t flanking AB, a second mark on the receiving side is forbidden
by the [wing repairs](#directed-requests).

A singleton with no pentagon neighbours receives 6. Every other
singleton takes at most the larger of its two allowed remainders.
A double gap offers 5. Facing another singleton across one gap
offers 10, or 11 if that singleton has no pentagon neighbours.
Facing a longer run across one gap offers **nothing** in that
direction, by the [same two wing exclusions](../MettapediaFourColor/StraightPoleLeafGap.lean).

* One run fits. For runs of lengths 3 and 2, both gaps are single,
  so the four ends cost at most 20 together. Two runs of length
  two share at least one single gap, saving at least 10.
* For 3 and 1 there is one single gap. Its two ends cost at most
  5 + 5 or 4 + 6. For 2 and 1 a single gap saves at least 5
  on the pair, and without one the singleton costs at most 6.
* Three runs have lengths 2,1,1 or 1,1,1. The double, if present,
  costs at most 10. Each singleton costs at most 10 unless one
  receives 6, in which case every other singleton costs at most 11.

**Computer checks.** [Lean](../MettapediaFourColor/StraightPoleLeafPrices.lean)
also checks the seven ternary positions directly.
[Micromath](../../../tools/fourcolor/micromath/embedded/README.md#sharing-fifteen-units)
checks the capacity and the two readings of the split.
The earlier finite wheel and wing repairs still enter through
the geometric premises. The [remaining universal problem](../MettapediaFourColor/StraightPoleLeafRemaining.lean)
includes the reverse weak inequality and all previous restrictions.

### Six sites around three pentagons

In the dual triangulation take **any triangle of degree-five
vertices**. Remove the three centres. Each saw the other two
centres and a triple of the remaining six boundary sites.

    corner 0 --- 1 --- corner 2
          /                    \
         5                      3
          \                    /
              ---- corner 4 ---

The triples are 012, 234 and 450. [Locate the triangle](../MettapediaFourColor/StraightPoleTriangleDart.lean)
and [read all six distinct sites](../MettapediaFourColor/StraightPoleTriangleRim.lean)
in the actual rotation. Keep the entire exterior, including any chords.

Start with any proper exterior colouring. Either whole Kempe
switches let us fill the triangle or **the boundary image of this
one class is exactly the following language**. The rule tests a
single proper rim word. An opposite pair has indices three apart.

* All corners equal. The intervening sites agree, so the rim alternates.
* Two corner colours. Either the intervening sites agree, or the
  corner with the unrepeated colour agrees with its opposite.
* Three corner colours. At least two opposite pairs agree.

Every such word can be requested with its actual colour names.
Different requests can take different routes from the same start.
The [exact image theorem](../MettapediaFourColor/LocalPortThreeFivesClass.lean)
and the [filling alternative](../MettapediaFourColor/StraightPoleTriangleClass.lean)
keep one joint exterior field throughout each route.

#### Hand proof of the language

List the colours missing from each of the three triples. We need
one distinct representative from each list. With equal corners all
lists have size two, and only the alternating rim fails. With
distinct corners every list is a singleton. The only possible
repeated entry is the fourth colour, forced when the intervening
site agrees with its opposite corner. For corners A,A,B the two
arcs between A and B have singleton lists. If the two intervening
colours on those arcs agree, the singletons coincide. Otherwise
they use both spare colours and the remaining list must contain B.
Thus the only extra failures beyond the stated language have A,A,B,
equal intervening colours C on the two mixed arcs and the other
spare colour D between the A's.

Up to renaming and symmetries preserving the set of corners these
failures give seven shapes. There are 33 words with sites 0 and 5
fixed to 0 and 1. Six are the extra shape X.

    X 012321      A 010101      B 010121       C 020121
    D 020321      E 021031      F 021021

Partition the colours into {0,s} and its complement. Choose gap i
after site i where the pair changes. The disk gives another change
j such that each two-colour component stays on one side of the
cut. On the interval after the smaller gap up to and including the
larger, we may interchange either pair or both by whole components.
Renaming colours globally is also allowed.

Here are all replies needed. Each row gives the source, s, i, then
the possible j's. A minus gives one obtainable word that would
already fill, or be X after X has been excluded. A plus gives an
obtainable word to use next. One checks an entry by interchanging
the pairs as above and renaming to restore the endpoint colours.
For example at A with s = 2 a reply j = 1 lets us change just site
1 from 1 to 3, which fills. At j = 5, exchanging 0 and 2 on sites
1 through 5 gives 012121, a copy of B.

    X 2 0    1-032321 2-010321 3-010321 4-010301 5-010301
    A 2 0    1-030101 2-030101 3-030301 4-030301 5+012121
    B 2 4    0-030321 1-010321 2-010301 3+010101 5-030321
    B 3 0    1+020121 2-013121 5-013121
    C 3 0    1+010121 2-013121 5-023121
    C 2 2    3+020321 4-020101 5-020101
    D 2 2    3+020121 4-020101 5-020301
    D 3 0    1-010321 3-010321 5+023021
    E 2 5    1-021231 2-021231 3+023031
    C 1 1    0-030121 3+021021 4-020131
    F 1 0    1+031021 3-030121 4+020121

Consequently X cannot persist. In a class that cannot fill,
the rows force the following transitions.

    A <--> B <--> C <--> D <--> E
                  |
                  v
                  F ----> C or E

Every shape reaches A. Since A is invariant under every corner
symmetry, one may then read the same argument with any corner
chosen first and either orientation. Thus every copy of every
surviving shape is obtainable. No symmetry of the exterior graph
is required.

#### What a second switch must change

Choose the alternating reading 010101 in that class. Work with
unused colours a,b in either order. The three 1's are
[connected in the pair 1,b](../MettapediaFourColor/LocalPortThreeFivesSplit.lean).
Otherwise a switch at one of them spoils alternation with all
corners still equal. By separation the three 0's are in different
0,a components. This holds with a and b interchanged too.

Switch the 0,a component of corner i. The other two corners
[must now be connected](../MettapediaFourColor/LocalPortThreeFivesJoin.lean)
in 0,b. Otherwise a switch at one of them gives three different
corners with all intervening sites equal. Trace this new path from
corner j to its first changed vertex. That vertex now has colour 0
and previously had colour a. The preceding vertex has colour b and
is still connected to j in the **original** 0,b component. So the
original field contains an [actual edge](../MettapediaFourColor/LocalPortThreeFivesContact.lean)
from the 0,a component of i to the 0,b component of j.

For fixed a,b, the six ordered pairs of different corners require
[six distinct edges at once](../MettapediaFourColor/LocalPortThreeFivesNetwork.lean).
Their end colours determine the direction and each end identifies
its own corner. Components for different colour pairs can overlap.
This argument gives no disjoint branch sets for a graph minor.

In the [native residual setting](../MettapediaFourColor/StraightPoleTriangleGain.lean)
failure forces this interaction at every pentagon triangle.
When pentagons touch only fives and sevens, at least **33 distinct
pentagons** must support it, by the heptagon bound. That counts
vertices, not disjoint patches. Colourings for different holes
need not coincide. [The remaining selection problem](../MettapediaFourColor/StraightPoleNetworkRemaining.lean)
still includes the possibility that all the required interactions
exist, and maps without a pentagon triangle.

**The contacts really can coexist.** A [replay on 67 vertices](../../../tools/fourcolor/constructive/triangle_contacts.py)
builds a sphere with these three pentagons and six heptagons on
their rim. It checks every cycle of length at most five, both
orders of the two unused colours, and all six contacts in the
starting exterior. No single switch fills the hole. Changing a
lone vertex at the far pole from 2 to 0 leaves the rim unchanged
but separates sites 1 and 3 in the pair 1,2. Interchanging 1 and
2 in the new component at site 1 gives 020101. Now 1,2,3 fill the
three centres. Thus the contacts in **one** field cannot certify
permanent failure. This is a program check of one example.

**Computer checks.** Lean checks the six-site [sweep](../MettapediaFourColor/LocalPortThreeFivesChoice.lean)
and [pattern conversion](../MettapediaFourColor/LocalPortThreeFivesPattern.lean)
in the kernel. [Micromath](../../../tools/fourcolor/micromath/embedded/README.md#three-pentagons)
checks the finite support argument. Lean separately proves the
disk cuts, actual switches, shared paths, reconstruction and native
gain. The hand proof above addresses the new six-site calculation.
It does not replace the earlier computer checks in the native application.

### A fill or a new stripe in three switches

Take the six-site hole left by a triangle of degree-five vertices.
Start with **any** proper exterior colouring with rim 010101.
The [three-switch theorem](../MettapediaFourColor/StraightPoleTriangleReturn.lean)
gives one of two outcomes in at most three whole Kempe switches.

* The three deleted vertices can be filled. Every live site keeps
  its colour from the end of the sequence.
* The rim reads 010101 again. Some two live sites have changed
  whether they agree. No permutation of colour names explains this.

The [disk argument](../MettapediaFourColor/LocalPortThreeFivesDensity.lean)
uses the six ordered sites, noncrossing cuts, proper colouring and
fewer than $3n-6$ exterior edges on $n$ live vertices. The
[embedded application](../MettapediaFourColor/StraightPoleTriangleExterior.lean)
reads the sites in the rotation. Euler gives $3(n+3)-6$ edges
before deletion. Removing three vertices of degree five removes
twelve edges because the three internal edges were counted twice.
The remaining $3n-9$ suffice. No assumption of permanent failure
or of a minimal counterexample enters this alternative.

#### Hand proof

Assume neither outcome occurs. Write $a,b$ for 2,3 in either order.

1. The three midpoints of colour 1 are connected in each of 12
   and 13. Otherwise a single switch leaves equal corners and
   unequal midpoints, which fills. By planarity the three corners
   are in different $0a$ components. Every other $0a$ component
   could be switched without touching the rim, changing agreement
   with a corner. So there are exactly three. For the same reason
   the complete 01, 12 and 13 graphs are each connected. In 01
   the rim itself connects the terminals.
2. Switch the $0a$ component at corner $i$. The remaining two
   corners must be connected in $0b$. Otherwise a second switch
   at one of them gives three different corners and identical
   midpoints, which fills. As in the six-contact argument, each
   original $0a$ component has a vertex of colour $a$.
3. Suppose another $0b$ component remains in this new field.
   Switch it. The rim still has corner $i$ coloured $a$, two
   corners coloured 0, and all midpoints coloured 1. The midpoints
   immediately beside $i$ must now be connected in $1b$. If they
   were separate, switching one of them would give different
   missing colours on the two mixed triples. The third triple
   can use $a$, so this would fill. The $1b$ path separates $i$
   from both other corners for $0a$. Switch $0a$ at $i$ again.
   This [restores the stripe](../MettapediaFourColor/LocalPortThreeFivesReturn.lean).
4. The resulting field differs from the original because undoing
   the third switch recovers the field after the second. Undoing
   it on the original would give the field after the first.
   The two intermediate fields differ at a live vertex. To see
   why the change survives renaming, take a vertex originally
   coloured $a$ on another corner's $0a$ component. It keeps $a$
   for the first two switches. It ends in $a$ or 0, never $b$.
   The stripe fixes 0 and 1, so a renaming must fix $a$ and hence
   all four colours. This proves that the supposed extra
   [component](../MettapediaFourColor/LocalPortThreeFivesSpare.lean)
   would have given the second outcome.

Now count twelve connected subgraphs with repetitions. Use 01,
12 and 13 twice each. Add the $0b$ graph after each of the six
possible first corner switches. They are all graphs on subsets of
the **same exterior**, though their colours can differ.

    Original vertex          0    1    a    b
    Three new graphs         2    0    1    3
    Reverse a,b              2    0    3    1
    Six old graphs           2    6    2    2
    Total                    6    6    6    6

Each edge appears twice. An edge meeting 1 occurs only in the two
old copies of its pair. An $ab$ edge occurs once in each order.
A $0a$ edge never occurs when $a$ is switched with 0 because the
two ends switch together. In the reverse order it occurs twice.
This also accounts for $0b$.

Adding the elementary bound $e ≥ v-1$ over the twelve graphs now
gives $2e ≥ 6n-12$, a contradiction. This count works without
a bound on the length or overlap of the switched components.

#### Replays and scope

The [64-vertex replay](../../../tools/fourcolor/constructive/triangle_contacts.py)
checks all sequences of length at most two and finds neither outcome.
One three-switch path fills via 210101, 213131, 203131. Another
changes 18, 8 and 22 vertices successively, returns to 010101 and
separates the previously equal sites 0 and 14. This is a computer
check of sharpness for the local disk alternative. It makes no
claim about distance from other starts.

Lean checks the small [word tests](../MettapediaFourColor/LocalPortThreeFivesWindow.lean)
and the [incidence counts](../MettapediaFourColor/LocalPortThreeFivesWeights.lean)
in the kernel. [Micromath](../../../tools/fourcolor/micromath/embedded/README.md#stripe-returns)
checks the two finite counts. In the [native residual](../MettapediaFourColor/StraightPoleReturnGain.lean)
failure forces two inequivalent striped fields with all six contacts
at every such triangle. The same 33-pentagon threshold applies when
pentagons touch only fives and sevens. [Universal gain](../MettapediaFourColor/StraightPoleReturnRemaining.lean)
still requires an escape from possible cycles of distinct stripes,
or progress elsewhere. A change of stripe alone gives no descent.

### Paths and barriers for shared switches

On the six-site exterior of a pentagon triangle start with the
alternating boundary 010101. Pick any nonzero Klein difference
$d$. A switch with this difference interchanges the two colours
of a whole component. The two complementary colour pairs give
the same difference.

Here is a [test for a batch of switches](../MettapediaFourColor/LocalPortThreeFivesRephase.lean).
It makes one choice per component, leaves all six sites fixed
and then needs at most three individual switches. Either of
two geometric proposals suffices. Use the unused colours $a,b$
in either order and two distinct corners $i,j$.

* **Path.** Specify a path joining the corners. Require every
  path edge to have difference $a$ after the batch. The corners
  then lie on one $0a$ component. A disk cut separates some of
  the midpoints in the complementary pair. A switch there gives
  unequal midpoints with all three corners still equal.
* **Barriers.** Specify two vertex sets $U,V$ containing $i,j$
  respectively. They may overlap. Require that no $0a$ or
  complementary edge leaves $U$, and likewise for difference
  $b$ and $V$. Forbid an edge from a site of colour $a$ in $U$
  to a site of colour $b$ in $V$. This removes one of the six
  required directed contacts. If the corners stay separate,
  changing corner $i$ cannot create the required connection
  from $j$ to the third corner. So we can give all three corners
  different colours while retaining the same midpoint colour.

The [embedded theorem](../MettapediaFourColor/StraightPoleTriangleRephase.lean)
obtains the order from the rotation and restores the three deleted
vertices from the final field. There is no bound here on component
size, the number of components selected or the length of the path.

#### How to choose all switches at once

Give every vertex one bit. Equal bits on each old difference-$d$
edge make this a single switch decision on each whole component.
Pin the six rim bits to zero. Read a proposed new colour by adding
$d$ precisely where the bit is set. Every condition above now
concerns at most two bits on one edge. Forbid each pair of bit
values that violates it.

Forbidding $x,y$ together says both $x$ implies the opposite of
$y$ and $y$ implies the opposite of $x$. Follow these arrows.
The [binary implication criterion](../MettapediaFourColor/LocalPortThreeFivesBinary.lean)
is the usual 2-SAT argument. A choice is impossible if some bit
has paths from zero to one and back. Conversely take a consistent
set closed under arrows, initially empty. For a new bit pick a
value that cannot reach its opposite and include everything it
reaches. A collision with an old choice would already have forced
the opposite by reversing and negating the path. A collision
between two new choices would give a path to the opposite of
the chosen value. This proves sufficiency by induction.

For each fixed proposal this criterion is exact. It also loses
nothing in describing these two ways to escape. If a batch links
two corners, take a path in that component. If a contact is
missing, use the actual two components for $U,V$. Thus failure
forces [opposing implications](../MettapediaFourColor/StraightPolePhaseGain.lean)
for every such proposal at both inequivalent stripes in the
previous result. Finding the path or barriers is a separate
geometric problem. [The remaining gain statement](../MettapediaFourColor/StraightPolePhaseRemaining.lean)
also includes maps without a pentagon triangle.

#### Why the midpoint colour matters

On a [49-vertex sphere](../../../tools/fourcolor/constructive/phase_contacts.py)
freeze the entire colour class 1. Its removal leaves three
groups of triangles and the three tips. Within each group the
triangles meet along edges, so a first triangle determines the
rest using three colours. The tip sees two different colours
and must take the third. Write the three roles in group $i$ as
$(t_i,p_i,q_i)$, with $t_i$ the tip. They are a permutation of
the three remaining colours. Between any two groups the only
constraints are

    p_i differs from q_j      q_i differs from p_j.

Thus two groups must agree in the $p$ position or in the $q$
position. If some two disagree in $p$, both have the same $q$
and the third must have that $q$ too. Otherwise all three agree
in $p$. In either case the three tips cannot be rainbow.
With equal midpoints this prevents a fill. This explains the
obstruction for **every** colouring fixing the class. Allowing
a change of that class gives a fill in two switches.

**Computer checks.** The replay constructs the triangulations,
checks vertex links, Euler counts, short separators and complete
colourings, and checks the triangle groups and their joins on the
49-vertex sphere. It reaches 42 fields with the frozen class, two
for each of the 21 non-rainbow tip assignments. Three further
checks separate the scope of the tests.

* On 61 vertices the two sets $U=\{0,6\}$ and $V=\{4,18\}$
  suffice after changing one component. The tips stay separate.
* On 88 vertices no single switch fixing the rim joins two
  corners. Switching two components of the same difference
  joins them along a 16-edge path. All six contacts survive.
* On 64 vertices the only available off-rim component exchanges
  the names of the two unused colours. Neither test succeeds
  from this start, although three individual switches fill.

[Micromath](../../../tools/fourcolor/micromath/embedded/README.md#shared-binary-choices)
checks the edge identity and exact elimination of one common
choice. Lean handles arbitrary implication paths, simultaneous
selection, the embedded moves and the gain consumer.

### A distance law for component switches

Write the four vertex colours as pairs of bits. An edge is
proper exactly when at least one of the two bits separates
its endpoints. This gives a description of a whole Kempe
class using **one cut at a time**.

Take a finite graph G and any spanning subgraph H. For instance
H can keep the deleted vertices as isolated sites. Start with a
proper colouring p of H. A round picks one nonzero difference d
and switches any subset of whole two-colour components of that
difference. Empty rounds are allowed. Write $b_d$ for the bit
with value zero on $0,d$ and one on the other two colours.

1. Begin at the cut $b_d(p)$ for your first direction d.
2. Join two cuts when together they separate every edge of H.
3. Accept a cut when each of its two sides induces a bipartite
   graph in **G**, including the edges to be restored.

[Exactly k + 1 rounds](../MettapediaFourColor/LocalPortBatchSchedule.lean)
suffice, allowing padding, if and only if a walk of k joins
reaches an accepting cut. Adjacent directions must be distinct
in this statement. Repetitions merge. After fixing the first
direction, **all** such schedules of equal length work whenever
one does. The resulting complete colourings may differ.

**Hand proof.** A d-round keeps $b_d$ fixed. Conversely, if
two proper fields agree on this bit, their differences at each
vertex are zero or d. On an edge of difference d the choices
must coincide, or the new ends would agree. Thus the changes
are exactly a union of whole components. Next, two distinct
nonzero directions give independent coordinates on the four
colours. Keep the first coordinate and prescribe the second
by the next cut. The join condition makes this unique field
proper. The last round uses a bipartition on each side as
the complementary bit. This constructs a single field through
every join. Reading the fixed bits from an actual sequence
proves necessity.

With unlimited rounds even the starting and ending directions
are arbitrary. [Two prescribed proper fields](../MettapediaFourColor/LocalPortBatchClass.lean)
are connected by whole component switches exactly when their
chosen cuts lie in the same connected component of the cut
graph. Each join of cuts is a complete proper field, and
two successive fields share a coordinate. This also handles
prescribed colour names at both ends.

#### What a permanent obstruction must do

Every reachable cut has bipartite sides on H. If only edges
incident to a deleted set are missing, permanent failure means
[every reachable cut has an odd closed walk](../MettapediaFourColor/LocalPortBatchOdd.lean)
on one side in G visiting that set. For one deleted vertex x,
[on each side](../MettapediaFourColor/LocalPortBatchPair.lean)
two neighbours of x must already be joined in H by an odd walk
on that side. Indeed the bit of isolated x can be reassigned.
If one side lacks such a walk, orient the bipartition in each
component there so that all neighbours of x have the same second
bit, and give x the opposite one. This produces an actual
[improvement on the sphere](../MettapediaFourColor/StraightPoleBatchGain.lean).
The [remaining implication](../MettapediaFourColor/StraightPoleBatchRemaining.lean)
retains this necessary condition at every low neighbour of
a large vertex. Existence of an escape in general is open.

**Computer checks.** Run
`python3 -B tools/fourcolor/constructive/batch_distance.py`
from the repository root. For the [four examples](#paths-and-barriers-for-shared-switches)
the respective minimum numbers of rounds from the specified
starts at 49, 61, 64 and 88 vertices are 2, 3, 3 and 2.
On 64 vertices the second cut must separate the old d-edges.
There are respectively 16, 64 and 64 candidates up to complement,
including all assignments at the three missing vertices.
None passes the two bipartition tests together. On both three-round
examples the replay reconstructs all four schedules starting in the
successful first direction, checking each switched component.
This is a lower bound for those starts alone.
[Micromath](../../../tools/fourcolor/micromath/embedded/README.md#prescribing-a-second-coordinate)
checks the edge algebra. The graph and spherical results are in Lean.

### Reversible diameter switches

Delete a triangle of pentagons as in [the six-site argument](#six-sites-around-three-pentagons).
Suppose a whole class of exterior colourings fails to fill. We can
reach the rim word **012012**. A diameter joins opposite sites
of the same colour. Call it linked if there is a path between
them using that colour and 3. We prove two properties in this
single class.

* For any one diameter, exactly half the fields with this rim
  have it linked. There is a [reversible six-switch circuit](../MettapediaFourColor/LocalPortDiameterToggle.lean)
  toggling its status and returning to the same rim. The other
  diameters can change at the same time.
* From **any** of these fields we can [reach two linked
  diameters](../MettapediaFourColor/LocalPortDiameterVisits.lean)
  in at most 12n + 6 switches, with n the number of vertices
  including the three hidden ones. We can instead reach two
  unlinked diameters with the same bound. The bound starts at
  012012 and counts one successful route. Finding it may cost more.

#### The six switches by hand

Use sites 0 through 5. For difference d split the colours into
pairs x and x XOR d. Each pair occupies two runs on the rim.
Sites i and k represent the two runs of one pair, j and l those
of the other. Switch the whole component at i. The two right
columns show what switching at j would give if j and l were
separate, reading the row forward or backward respectively.

    source  target   d   i k   j l     forward    backward
    012012  312012   3   0 3   1 4       -        321012
    312012  212013   1   0 2   1 3     302012     202013
    212013  012013   2   0 2   1 4     232013     032013
    012013  021013   3   1 4   0 3     312010     321010
    021013  021012   1   5 1   0 2     121013     121012
    021012  012012   3   1 4   0 3     321012       -

Start at the top if sites 0 and 3 are unlinked, so i and k
are separate. If linked, start at the bottom and read upward.
In this case j and l are connected. In every subsequent row
j and l must be connected too. Otherwise the indicated word
would be obtainable, violating the six-site language. The two
pairs occupy alternating runs. Disjoint paths across the disk
cannot connect both pairs, so i and k are separate. The switch
at i affects exactly its own run on the rim.

In the last forward row the link 0 to 3 survives, since the
difference stays the same during the switch. In the last
backward row sites 0 and 3 remain separate for the same reason.
Reversing the switches recovers the entire field. Rotate the
indices by two and cycle the colour names 0,1,2 to obtain the
other two circuits. [Conjugation](../MettapediaFourColor/LocalPortDiameterLength.lean)
adds no moves.

#### Why two links must occur together

Suppose we never see two linked diameters. Choose two of the
unlinked ones and branch on which to toggle. In the new field
the single linked diameter identifies our last choice. Its
inverse recovers the predecessor. Thus all branches at each
depth end at different fields. At depth 2n + 1 there would be
more than 4^n fields. This [doubling argument](../MettapediaFourColor/LocalPortDiameterSearch.lean)
also works with the roles reversed.

Any paths witnessing the two links have alternating ends, so
[they meet](../MettapediaFourColor/LocalPortDiameterJunction.lean).
Their only common colour is 3, absent from the rim. This supplies
a shared interior vertex even if we choose the two paths after
seeing the field. In the [native residual problem](../MettapediaFourColor/StraightPoleDiameterGain.lean)
where pentagons meet only fives and sevens, at most 32 distinct
pentagons supporting such a junction suffices for strict gain.
[Universal supply](../MettapediaFourColor/StraightPoleDiameterRemaining.lean)
remains open.

**Limit of the converse.** In an [88-vertex sphere](../../../tools/fourcolor/constructive/diameter_switches.py)
all three circuits work from one field. With diameters ordered
by sites 0,2,4, the initial links are 011. Their three images
are 100, 000, 000. Each circuit runs backwards through the very
same fields. Yet switching the component at site 0 first with
1 and then with 3 gives 302012. The three centres take 1,3,0.
Even testing every circuit at one field misses this escape.

**Computer checks.** Lean verifies the finite rim arithmetic,
the geometry and the argument for arbitrary finite exteriors.
[Micromath](../../../tools/fourcolor/micromath/embedded/README.md#diameter-switches)
checks the two rim rules. The 88-vertex example is a separate
Python replay, including the spherical embedding, short cycles,
all intermediate fields and the final full colouring.

### One connected cut for two rounds

Delete a facial triangle of degree-five vertices as above.
Let H be the exterior. Start with **any proper exterior field
reading 012012** on the six sites. A round switches any subset
of whole components with one XOR difference. For first
difference 3 and either other second difference, the following
test is [necessary and sufficient](../MettapediaFourColor/StraightPoleBondArc.lean)
for a fill. Rotating the rim by two or four sites and renaming
colours gives the other first directions.

    bits on sites 0 to 5    terminals to separate
           001010                   2,4
           001101                   2,5
           010001                   0,3
           010110                   1,4
           010101                   0,2 or 2,4 or 1,5

Choose a row and one indicated pair. Split the component of H
containing the rim into two connected sides separating those
terminals. Each side occupies one rim interval by planarity.
Put irrelevant components on the first side. Form a test graph
on the same vertices, with the following edges.

1. Keep all old edges of difference 3.
2. Add every edge of H crossing the split.
3. Join each pair of rim sites with different bits in the row,
   even when those sites were nonadjacent.

The test passes if some such graph is bipartite. Only the two
sides of the split must be connected. The test graph can be
disconnected or nonplanar. For the successful second round,
**one terminal component on the live graph suffices**.

#### Hand proof

For difference d write the bit of colours 0 and d as zero,
the other two as one. In the first round keep the bit for 3.
We may prescribe the next bit y for difference 1 precisely
when it separates the old edges of difference 3. Indeed the
two bits specify one colour at each vertex. On every old
3-edge the two colours must still differ, forcing agreement
on the decision to switch the component. All other edges
remain proper by the retained bit. The same argument for the
last round allows either remaining direction. Once y is fixed,
a fill just asks for the other bit to separate the edges
with equal y on the full map.

Normalize y at site 0 to zero by translating all colours by 3
if necessary. On the first rim, y differs at 1,2 and at 4,5.
Here are all possibilities with the number of successful
six-bit final masks before testing exterior connections.

    y       intermediate colours   masks
    001001          012012            0
    001010          012021            8
    001101          012312            8
    001110          012321            0
    010001          021012            8
    010010          021021            0
    010101          021312           36
    010110          021321            8

To check the table, keep each mask constant on a run of equal y.
The mask adds 1 by XOR. Complementing all mask bits in either
colour pair is a global renaming. Pin one run per pair, leaving
at most four masks to try per ordinary row and sixteen for the
alternating row. Each valid choice contributes four masks.
For triples 012, 234, 450 of sites, list the omitted colours.
The three lists allow distinct choices exactly when each pair
has union of size at least two and all three together have
union of size at least three. In each successful mask the
two bits differ on at least one indicated terminal pair.
Conversely that difference suffices for any legal mask acting
within just one colour pair.

Thus we need two listed terminals disconnected along equal-y
edges. Necessity follows because the second mask is constant on
these components. For sufficiency switch just the component A
of the first terminal. To see the [connected cut](../MettapediaFourColor/LocalPortDiameterBond.lean),
let B be the component of the second terminal after deleting A,
now using **all** edges. On the active component the complement
of B is connected since every remaining component attaches to A.
Every crossing edge goes to A and therefore changes y. This gives
the required test graph with y as a bipartition. Conversely any
bipartition of that graph supplies y with the prescribed rim up
to complement, and no equal-y path can cross the cut.

The [embedded consumer](../MettapediaFourColor/StraightPoleBondGain.lean)
restores the deleted triangle and yields strict gain. If no full
colouring exists under the opening hypotheses, **every** test
on **every** such field has an odd closed walk, including at a
field with two linked diameters. Existence of a passing cut
somewhere remains open.

#### When two rounds fail

[Replay](../../../tools/fourcolor/constructive/bond_repair.py)
compares two spherical triangulations on 61 vertices. In the
first, all three first directions fail. Switching the interior
component at vertex 14 to colour 3 keeps the six names fixed
and opens row 001101 at 2,5. The final rim is 013212 and the
triangle takes 2,0,3.

Change four diagonals and take the second specified field.
Every component of every difference now touches the rim.
Even a whole round preserving the three opposite equalities
only permutes colours globally. Such preparation can be repeated
arbitrarily and never helps, since global permutations preserve
the available rounds up to renaming differences. Each first
direction has three components, giving four intermediate bit
choices up to complement and eight choices on the hidden
vertices. All 32 fail for each direction. Yet the three switches
at (site, new colour) (0,1), (1,2), (1,3) give 130213.
Fill with 2,3,0. This rules out a two-round strategy from every
such start even after the stated preparation. It leaves open
unrestricted changes and selection of another start.

**Computer checks.** Lean proves the cut equivalence, the
geometry and the reconstruction, using finite computation
for the rim implications. [Micromath](../../../tools/fourcolor/micromath/embedded/README.md#two-rounds-and-seven-terminal-pairs)
checks those two implications. The example geometries, the
exhaustive lower bounds and the particular successful paths
are separate Python checks.

### Independent interfaces

**One round can satisfy any number of compatible edge requests.**
Here is the precise test. In the cubic sphere delete the edges
internal to a connected patch. Work on its dual exterior H, with
two face vertices adjacent for each surviving edge. The theorem
also applies to any graph on which every symmetric binary edge
labelling summing to zero around triangles is a vertex difference.

Write the given proper colouring as two bits $(s,w)$. The round
keeps s and can change w. A region is a connected component of
one side of s. An interface consists of *all* edges between
the same two regions. The following test concerns those actual
components, even when a region visits the rim several times.

An edge xy may request a specified final difference a of the
second bit. Compute its requested change by addition modulo two,

    b(xy) = a + w(x) + w(y).

* A request inside a region must have b = 0.
* Two requests across the same interface must have the same b.

[These conditions are necessary and sufficient](../MettapediaFourColor/LocalPortContourConflict.lean).
A failure has a witness consisting of one request or two,
together with the paths showing that the regions really are the
same. The paths can be arbitrarily long.

#### Why the local checks suffice

A phase is a bit saying whether to flip the second bit of a
region. Each request prescribes the sum of its endpoint phases.
Necessity follows. For sufficiency, give each interface its
requested change, defaulting to zero. Give internal edges zero.
In every triangle, two vertices have the same first bit and
hence lie in the same region. The edge between them carries
zero, and the other two labels agree. The triangle sum is zero.

To [integrate these labels](../MettapediaFourColor/LocalPortContourDisk.lean),
read them back on cubic edges and temporarily give deleted edges
zero. At every vertex off the patch the sum vanishes by the
triangle check. Choose one root in the patch. From each vertex
of odd sum, add one along any internal path to the root. Each
path changes only its endpoint sums. The last sum vanishes since
every edge is counted twice. The closed labelling on the sphere
is a face difference. Equivalently, every closed dual walk sums
to zero, so a phase can be propagated from any starting face.
This phase is constant on each region and realizes all the
requests at once. XOR it into w to get the complete new colouring.

In particular the simple graph obtained by contracting the regions
has no cycle. Otherwise requesting a change on just one edge of
that cycle and zero on the others would violate telescoping.
Connectedness of the deleted patch matters. Take an even ring of
at least four columns, each two vertices high. Join consecutive
columns by the two horizontal edges and a diagonal. Put the
alternating first bit on the columns and use the height as the
second bit. The two removed caps leave an annulus. One change and
all other changes zero around this ring pass the interface checks
but cannot be integrated.

#### A failed cut needs at most two requests

In the [connected cut test](#one-connected-cut-for-two-rounds)
ask every edge across the cut to differ in the next bit.
Ask each actual rim edge for the difference prescribed by its
row. The rim cycle pins all six bits up to complement, so no
extra nonedges are needed. The [equivalence](../MettapediaFourColor/LocalPortContourBond.lean)
replaces the odd-walk test by the interface test above.
[The spherical consumer](../MettapediaFourColor/StraightPoleContourGain.lean)
uses the same reconstruction and gives strict gain.
If gain fails, [each candidate cut](../MettapediaFourColor/StraightPoleContourSupply.lean)
at every 012012 field has a conflict. The open problem is to
force an escape somewhere, possibly by first changing the field.

[Replay the change of interface](../../../tools/fourcolor/constructive/contour_repair.py)
on the first 61-vertex sphere. Use row 001010 and terminals 2,4.
The rim requirements alone are feasible. Edges 7–8 and 18–19
both cross the proposed cut and must differ in the new bit.
Their old differences are zero and one. They join the same two
regions, so their requests conflict. Switch the component at
vertex 34 to colour 2. All six rim colours and the colours at
7,8,18,19 stay fixed. Sites 8 and 18 now lie in different regions.
The previously impossible requests are jointly feasible. One
terminal switch gives rim 013021 and the three restored colours
are 2,1,3.

**Evidence.** The argument by triangles and paths is hand-checkable.
Lean proves integration, simultaneous realization, the application to
[wheel exteriors](../MettapediaFourColor/LocalPortContourWheel.lean)
and the reduction to conflicting requests. [Micromath](../../../tools/fourcolor/micromath/embedded/README.md#binary-interfaces)
checks the two local rules. The specific spheres and annulus examples
are separate Python checks. The application still uses the finite
six-site calculations above.

### Shared targets

Write each colour as two bits. A round preserves one binary cut
and may exchange any union of whole components in its direction.
Two cuts are compatible on an exterior if each retained edge is
separated by at least one of them.

#### Count on the other side of the map

Let J be the triangulation dual to a spherical cubic map.
For a subgraph H of J and a binary assignment a, keep a primal
edge if the link it crosses is absent from H or has different
bits in a. Write E(H,a) for this spanning graph.

**Common-cut law.** Given any nonempty family (Hᵢ,aᵢ), there is
one second bit compatible with every assignment on its exterior
exactly when every connected component of the intersection of
the E(Hᵢ,aᵢ) has even order. An isolated vertex counts as one.
The deleted sets can be disconnected.

By definition the other primal edges must see a change of the
second bit. Put a 1 on each of them. Around each cubic vertex
the incident labels must sum to zero modulo two. Equivalently,
mark the *zeros* on the free edges so that each vertex has odd
marked degree. Each component therefore needs even order.
Conversely pair the vertices of each even component and take the
symmetric difference of paths joining the pairs. The resulting
edge labels integrate on the sphere. In dual language the sum
around every triangular face vanishes, so sums along paths from
a chosen origin give a well-defined bit. The argument works
even when the required edges come from different openings.

[Lean](../MettapediaFourColor/LocalPortOverlapFamily.lean)
uses the earlier conservation and integration lemmas.
[Skipping every other cut](../MettapediaFourColor/LocalPortOverlapTrace.lean)
gives the exact test for any prescribed reduced schedule.
[Reachability](../MettapediaFourColor/LocalPortOverlapEscape.lean)
allows arbitrarily many switches. On opening a single primal
edge xy the final test simplifies further. For every reachable
cut a the open graph has even components. Passing to E(J,a)
can remove only xy. Failure means exactly two odd components,
one containing each end. It suffices to make the component
at x even, for instance by joining x to y.

#### Three alternatives at a vertex

Choose three distinct neighbours of x and delete a different
spoke in each experiment. If one binary assignment c works as
a coordinate of a proper colouring in each experiment, it
works in the whole graph. To see why, first remove x. Within
the side of c containing x, any obstruction to restoring x
is an odd path between two of its neighbours. Without such
a path, flip the bipartitions of the separate components to
align all these neighbours, then put x on the opposite side.
Any such path survives at least one of the three experiments,
since it uses just two spokes to form an odd cycle. This
contradicts the assumed bipartition in that experiment.

Thus the [intersection test](../MettapediaFourColor/LocalPortOverlapWindow.lean)
on three first cuts already yields a **common complete target**
for two rounds with the same last direction, provided each first
direction differs from the last. No target is an input.
For [three specified Kempe classes](../MettapediaFourColor/LocalPortOverlapClasses.lean),
allow an arbitrary path of even intersections in each opening
before applying the common test. The result is necessary and
sufficient for a single complete colouring reachable in all three.
[Actual entries](../MettapediaFourColor/StraightPoleThreeEntries.lean)
come from the one-zero flows of the residual. Each successful
test [strictly improves the original state](../MettapediaFourColor/StraightPoleOverlapGain.lean).

**A choice that matters.** On an icosahedron use poles 0 and 11,
pentagons 1–5 and 6–10 and cross-edges joining each lower vertex
to the corresponding upper vertex and its successor. Open
0–1, 0–2 and 0–3 respectively. The three starts are
001213303012, 010232310102 and 012023313102. Every pair can
reach one total colouring in two rounds with last direction 2.
The targets differ between pairs. Across all three starts,
26 of the 27 first-direction choices force an odd triangle
in the required separations. Choice 332 forces the odd cycle
0,2,3,4,8,7,6,1,5,0. A repeated direction can always be merged
and preceded by an empty round, so this also rules out shorter
schedules with a common last direction. Now switch difference
2 on the component {0,2,3,4} in the third start. First directions
1,3,1 then last direction 2 give the *same* 310202313102 in all
three. The intersection has eight pairs and one component of
order four. [Python replay](../../../tools/fourcolor/constructive/shared_target.py)
checks the specific map, odd cycles, fields and whole-component
moves. This example does not obstruct unrestricted exchange.

#### An unbounded obstruction and a short repair

Open both poles of a bipyramid on an odd rim of length n ≥ 5.
For each rim edge i, begin a bit at 0 at the vertex just after i
and alternate all the way around. Its unique equal pair is i.
In the other bit set 1 at the vertex just before crossing i and
at the vertex two steps later, with 0 elsewhere. Each resulting
start uses all four colours. Neither pole can be restored directly.

Use directions 2 then 1. Each start forces the target high bit
to change across its own edge. All n starts together would
force alternation around an odd cycle. Omit any start j, and
the alternating bit with equal pair j works for every remaining
one. Distinguish the two ends of j by setting just its first
vertex to 1 in the other bit. Both poles receive 11 in binary.

[Three fixed rounds](../MettapediaFourColor/LocalPortOddRimSync.lean)
in directions 2,1,2 work for **every** proper start on the open
rim. Set the target low bit to the alternation with seam j.
The starting low bit must change somewhere else, say at i.
Indeed it cannot be constant, and a cyclic bit changes an even
number of times. Use the alternation with seam i as the middle
high bit. The two seams are different, so every intermediate
edge is safe. Alternatively [two rounds](../MettapediaFourColor/LocalPortOddRimAdaptive.lean)
suffice with target high seam j and last direction 1. Choose
first direction 2 or 3 by inspecting the ends of j. One of the
two retained bits must distinguish them.

**Scope.** These counting and seam arguments are hand-checkable.
Lean proves the general laws and the odd-rim family, including the
spherical realization. [Micromath](../../../tools/fourcolor/micromath/embedded/README.md#handoff-at-three-spokes)
checks the local edge and odd-path arguments. The fixed icosahedron
is checked separately. What remains [open](../MettapediaFourColor/StraightPoleOverlapRemaining.lean)
is to force a successful choice somewhere in an arbitrary residual,
or to improve it by another operation. The results here preserve the
classical counts.

### When every pair succeeds

Three repairs can agree in pairs but fail to share a target even
with **unlimited** Kempe moves. Use the same icosahedron as in
[Shared targets](#shared-targets) with three different starts.
Positions 0 and 11 are the poles. Upper and lower pentagons
are numbered 1–5 and 6–10, with vertex 6 seeing 1 and 2, and
so on cyclically.

| Open spoke | Start | Required in every reachable field |
|---|---|---|
| 0–1 | 001212203031 | 2 and 5 different |
| 0–2 | 010123323021 | 1 and 3 equal |
| 0–3 | 012012013032 | 2 and 4 different |

#### Why the constraint is permanent

A proper colouring off 0–1 in which 2 and 5 have colour X connects
them by an X,Y path for each other colour Y. Here is a short proof.

* If 0 or 1 has Y, use that vertex. Otherwise Y occurs on 3 or 4,
  and on 6 or 10. Each of these pairs forms a triangle with its
  endpoint, avoiding X on both members.
* Consider the paths 7,3,4,9 and 7,6,10,9. They avoid X and
  their respective centres 8 and 11. If a centre has a colour
  other than X, the corresponding path alternates, so 7 and 9
  differ. If both centres differed from X, then 7 and 9 would
  both have to take the fourth colour, since 8 and 11 are adjacent.
* Suppose 8 has X. The other case interchanges the two paths.
  Vertex 11 sees Y on the second path. The ends 7 and 9 have
  different colours and avoid X and the colour of 11. One has Y.
  Consequently 3 and 9 or 7 and 4 have Y, since 3 sees 7 and
  4 sees 9. Use 2,3,8,9,5 or 2,7,8,4,5 respectively.

An exchange therefore changes both equal flanks together or neither.
Exchanges are reversible, so unequal flanks also stay unequal.
Rotate the argument at the other two spokes. In any shared target
the vertices 1,2,4,5 would use all four colours, leaving none for 0.

#### Checking the positive side by hand

Each row below gives the two routes to one complete target.
A step in direction d changes colours by XOR with d at a set of
vertices. Check that the fields are proper away from the listed
spoke and that each changed digit differs by d. That suffices.
Across an edge of difference d changing just one end would create
a clash, so the chosen set is a union of whole components.

| Pair of spokes by tip | From the first start | From the second start |
|---|---|---|
| 1 and 2 | 1→001213303021, 3→002123303021, 1→012123303021 | 2→012123303021 |
| 1 and 3 | 2→003212203031, 3→003212103032, 1→012313012023 | 1→012013012023, 3→012313012023 |
| 2 and 3 | 1→010132232130, 2→012132030132 | 2→012032031032, 1→012132030132 |

[Lean](../MettapediaFourColor/LocalPortFlankLast.lean) checks the
sphere, initial defects, routes and impossibility together.
The [two-fan lemma](../MettapediaFourColor/LocalPortFlankRoute.lean)
also holds in an arbitrary ambient graph containing the indicated
edges. [Micromath](../../../tools/fourcolor/micromath/embedded/README.md#flank-invariance)
checks two local steps. The obstruction concerns these three
specified starts. Every one repairs individually, and no assertion
about three starts obtained from a single punctured field follows.

### Keeping a spoke

Use the **same exterior field** for all starts. Remove a vertex x
of degree five, leaving its five neighbours in place. A colouring
with a colour missing on those neighbours finishes immediately.
Otherwise one colour occurs twice and the others once. At any of
the three singletons y we may restore x in the colour of y and
leave just xy open.

A round adds one fixed nonzero two-bit difference d to any
collection of entire components with edge difference d. Allow
arbitrarily many such rounds on the punctured graph.

**Fixed-spoke law.** Suppose the first vacancy occurs after k
rounds, k positive. At least 4−k of the initial openings can follow
the repair with their edge fixed, reaching the same complete
colouring. At arbitrary length we can use at most
max(0, floor((k−2)/2)) changes of opening. These bounds refer to
the given exterior sequence. One round can encode many switches.

1. [Persistence](../MettapediaFourColor/LocalPortPersistLoss.lean).
   Suppose a singleton y loses uniqueness but all four colours
   still occur. Take another site with its new colour and a third
   site with the paired colour. Both had to carry the old partner
   of y. Hence the old colour at y was the partner of the unique
   repeated colour. Only one singleton can be lost.
2. [Lift](../MettapediaFourColor/LocalPortPersistLift.lean).
   If y stays unique, make x copy it. The two lifted fields are
   proper away from xy. They differ pointwise by zero or d, so
   across an edge of difference d both ends change together.
   This proves legality on the actual graph with xy open.
3. [Last round](../MettapediaFourColor/LocalPortPersistFinish.lean).
   Suppose m goes missing. First do the part of the round on
   the colour pair containing m. If the hub belongs to that
   pair, move it to m in this round. Otherwise y stays unique
   and its colour stays put. Now x can take m by itself on the
   open graph. Do the rest on the full graph with x fixed.
   All choices give exactly the prescribed exterior and x in m.
4. [Composition](../MettapediaFourColor/LocalPortPersistPack.lean).
   The first k−1 rounds cost at most k−1 of the three positions.
   For long sequences group these rounds in twos. Each group can
   keep one spoke. Between groups only the hub changes name and
   the exterior is literally identical. Use the last group's
   opening for the final round, or any opening when k is one.

[Geometric supply](../MettapediaFourColor/StraightPolePersistField.lean)
starts from the actual one-defect hypothesis. At every pentagon
it gives a gain or three different openings on one field. An
[arbitrary successful Kempe sequence](../MettapediaFourColor/StraightPolePersistGain.lean)
now yields strict improvement. Under permanent failure all
reachable fields are saturated and each consecutive two rounds
admits one fixed spoke. This strengthens the hypotheses of the
[remaining implication](../MettapediaFourColor/StraightPolePersistRemaining.lean).
Existence of a successful path somewhere, or another gain, is open.

**Sharpness along a prescribed sequence.** Take three pentagonal
rings 1–5, 6–10 and 11–15, with poles 0 and 16. Each lower vertex
sees its upper counterpart and that vertex's successor. Flip the
diagonal 6–7 to 2–11. This spherical triangulation has minimum
degree five. With 0 removed, use directions 1,3,1,3.

    exterior          openings     surviving since start
    1230231210030312  1 3 4        1 3 4
    1320221310020213  1 2 4        1 4
    2023111020323120  2 4 5        4
    3023111020323120  2 3 5        none
    3013112020313120  restore 0 in colour 2

The [replay](../../../tools/fourcolor/constructive/persistent.py)
checks the embedding, fields, legal marks and whole-component changes.
Going back and forth along the first three transitions before
finishing forces arbitrarily many changes for a follower of that
trace. This says nothing about a shortest repair or an optimally
chosen starting field. [Micromath](../../../tools/fourcolor/micromath/embedded/README.md#keeping-a-spoke)
checks the local loss and split rules.

### When can all the useful choices coexist?

Let F be a perfect matching of the cubic sphere. A partner N is a
perfect matching with just one common edge d, the mark. A matching
is ready when it has a disjoint perfect matching. The two disjoint
matchings and the edges left over give the three edge colours.

**Keeping every continuation.** Suppose F leaves the marked ends on
different circuits. On each of these two odd circuits the partner is
forced by alternation from the mark. On every other circuit it can
choose either phase. Call those other circuits spare. Moving to a
different possible mark of F and copying all spare phases gives a
[bijection of complete partners](../MettapediaFourColor/LocalPortRegionBalance.lean).
On a pentagon this holds separately for each choice at the protected
exterior vertex. Include the partners that finish immediately.

There is a useful consequence for a proposed perpetual failure. Take
a finite set of unfinished ordered states closed under **all** allowed
choices, with no successful continuation omitted. Copying all phases
is injective on the set, hence [a permutation](../MettapediaFourColor/LocalPortRegionSaturation.lean).
Any other predecessor of a member has the same options as its
predecessor under this permutation. Its own copying step must therefore
land inside the set. Injectivity places that predecessor inside too.
Consequently [success propagates in both directions](../MettapediaFourColor/LocalPortRegionBoundary.lean)
along every legal transition, although a single transition need not
have a legal inverse. The successful walk itself goes forward.

**A route with shared choices.** Fix any partner N at d. Give the
faces a bit, equal across edges of N and opposite across all other
edges. This is possible on the sphere because every cubic vertex has
two other edges. Normalize the two faces at d to one. The third face
at each end, called a tip, has bit zero. Group faces into regions
by crossing only edges of F.

* Two partners differ by a constant flip on each region. Regions
  containing either tip or a face at d are pinned. Conversely every
  selection of flips on the other regions gives a
  [complete partner](../MettapediaFourColor/LocalPortRegionRepaint.lean).
* A ready partner exists at this mark exactly when there is a dual
  path between the tips that can be made entirely zero. Each visited
  face requests its original bit as the flip of its region. Requests
  in one region must agree and a pinned region must keep its bit.
  This [path criterion](../MettapediaFourColor/LocalPortRegionRoute.lean)
  allows arbitrarily many visits to the same region.

**The geometric test.** Say a spare circuit is facial when the corners
opposite F at consecutive vertices on it name the same face. A single
partner realizes every individually possible zero face **if and only
if every spare circuit is facial**. Here is a proof.

1. Such a largest zero set exists exactly when every unpinned region
   is a single face. Indeed, each unpinned face can individually be
   zero. Two neighbouring faces joined across an F edge in that region
   must have opposite bits, so they cannot both be zero. For singleton
   regions just flip the ones.
2. Suppose all spares are facial. Label the faces of one unpinned
   region by one and all others by zero. The two labels next to each
   matching edge agree. At each vertex record this common label.
   Across a complementary edge the jump of the face labels is the
   recorded bit plus the opposite corner bit, modulo two. It is
   constant around the circuit. On each marked circuit the jump is
   zero, since all faces at a marked end are pinned. Thus the recorded
   bits agree along that circuit. They also agree on a spare circuit
   by the common corner condition. They agree across F by definition.
   Connectivity [forces them all to be zero](../MettapediaFourColor/LocalPortRegionFacial.lean).
   No matching edge touches the chosen region.
3. Conversely, each spare edge can be taken or omitted, so one of
   its incident faces must be unpinned. If unpinned regions are
   singletons that face touches no F edge. It is therefore the
   [opposite corner at both ends](../MettapediaFourColor/LocalPortRegionSpares.lean).

This gives an [ordinary path test from one pair](../MettapediaFourColor/LocalPortRegionOpen.lean).
Keep the edges outside N and open every edge incident to a spare
circuit of F. With facial spares, the marked ends are connected in
this graph exactly when **some one complete partner** finishes.
For the nontrivial direction choose the partner with the largest
zero set. Label its zero component at the first tip. Any extra edge
that this partner takes but another spares has two zero sides and
two opposite corners of bit one. It preserves the jump of the
component label, just as every omitted edge does. A path between
the marked ends then forces the tips into the same zero component.

There is also a short [two-pentagon exit](../MettapediaFourColor/LocalPortRegionFork.lean)
that needs no facial assumption on spares. On the rim i j k l m
take the two possible marks ij and kl of the unfinished F. Suppose
the exterior neighbours of i and m have a common neighbour x. If
the exterior neighbour of m is off the i-circuit, it lies on a
spare circuit. Its spoke belongs to F. The edge from the exterior
neighbour of i to x also belongs to F, since otherwise the i-circuit
would reach the far end of that spoke. Choose the partner at kl
that spares the edge from x to the exterior neighbour of m. This
joins the ends and finishes. Thus in the residual geometry that
spoke must return to the i-circuit and its outside choice is forced
across the change of mark.

The [replay and Boolean composition law](../../../tools/fourcolor/micromath/embedded/README.md#one-choice-per-region)
include an example where two individually possible faces require
opposite flips. Another example has facial spares but no open path.
We still need a geometric argument supplying a successful mark or a
different improvement somewhere on every residual map.

### Moving one gap and keeping one matching

A gap is a deleted edge of the triangulation. Its endpoints have the
same colour at a stalled opening. Fix a nonzero Klein difference
`a`. Mark the gap and every edge with difference `a`. For a pair of
perfect matchings one of the two matchings gives precisely these marks.

Pick a second marked edge. [Delete both](../MettapediaFourColor/LocalPortDoubleGap.lean)
and follow the remaining edges of difference `a`. Can one still walk
between the endpoints of the first gap?

* **Yes.** Along this path every step adds `a`. Any colouring keeping
  the marks and moving the gap would still give equal colours to the
  old endpoints, even though their edge must now be proper.
* **No.** Add `a` on the component of just one old endpoint. Its edge
  is now proper, with difference `a`. Every surviving edge stays
  proper and keeps its marked or unmarked status. Leave the second
  edge out and read the complete four-port field there.

This is an [equivalence](../MettapediaFourColor/LocalPortCarry.lean)
for opened fields. A split at the new gap finishes the colouring.
Any prescribed field there with these marks is reachable by further
whole edge exchanges fixing `a`. The two-gap step itself is a vertex
exchange on the common exterior. On a shared face of size five or
six the [transport](../MettapediaFourColor/LocalPortSiteCut.lean)
also admits a tour with only one opening at a time. At a short
contact the four alternative marks supplied by the two matchings
give [four reversible detours](../MettapediaFourColor/LocalPortDetour.lean)
from one named colouring. Each can return to that very colouring.

### Fifteen pentagons with a route to a large face

Work in the reference least counterexample. An entrance is a five
touching a high vertex with score at most eleven and also touching
either a five or at least three sixes. Count each entrance once.

Here is the [count](../MettapediaFourColor/LocalPortEntryCount.lean).
At a high vertex of score at least twelve, triple the score. At a
high vertex of smaller score keep these tripled charges, raising the
charge from each adjacent five to at least four, or to at least five
if it is an entrance. Each non-five contributes six. An adjacent
pair of rim vertices contributes at least ten, since two neighbouring
fives here are both entrances. Take one non-five followed by three
disjoint pairs to get at least 36. Subtract twelve per high vertex.

A five with `k` high neighbours contributes at most `6(k−1)` plus
five if it is an entrance. To [check the allowance](../MettapediaFourColor/LocalPortEntryBound.lean),
a five without a short contact has `k ≥ 3` and pays at most four per
neighbour. One with only high scores uses the old bound. At an
entrance each charge is at most five, except that for `k ≥ 3` one
incidence can cost six. Summing and applying the earlier Euler
identity gives

    24h ≤ 6(4h − 12) + 5 × number of entrances.

Thus there are at least fifteen. The low score forces the selected
high face to have size seven through thirteen. At each entrance
there is a legal start. From any trajectory reaching it one can
[visit the short contact and continue to the chosen high face](../MettapediaFourColor/LocalPortPassage.lean)
with a compatible pair throughout the two stops. The intermediate
moves may use more general opened fields. A start anywhere can reach
some large face, since a missed large face surrounded by reachable
hexagons could not border an entrance. This latter argument gives
no prescribed destination. The remaining question is which of these
passages must supply a finish.

### Choosing an exit by counting actual colourings

Take an edge of the dual triangulation. An *opening* is a labelled
colouring with exactly one conflict, at that edge. Count these
colourings, keeping the labels even when a permutation would identify
them. The count can also be taken inside **one Kempe class of a common
exterior**. This restriction lets us steer a particular witness.

Take a six with two consecutive neighbours of degree five. Remove
those three vertices, leaving their colour coordinates free. Keep all
other edges, including any chords. Start with a conflict between the
two fives. Choose either spoke immediately flanking them. Then
[whole-component exchanges on this exterior](../MettapediaFourColor/LocalPortMomentEscape.lean)
and refilling the triangle give a proper colouring or move the conflict
to the chosen spoke. Here is why.

Suppose the class admits no proper filling. Write the numbers of
openings at the spokes of the six in cyclic order as

    neighbour      five   five    2    3    4    5
    openings         T      T     U    V    W    Z

The [pentagon identity](../MettapediaFourColor/LocalPortMomentShort.lean)
makes the count constant around each five. In particular T also counts
openings on their shared edge. Compare the constancy of Kászonyi numbers
on a pentagon in [Bradley, Theorem 4.5](https://arxiv.org/pdf/1302.2655#page=19).
Here the counts refer to actual vertex colourings in the stated class.
The hexagon identity and the
[seven-position triangle identity](../MettapediaFourColor/LocalPortMomentFlanks.lean)
give respectively

    T − V = U − Z = W − T       U + Z = 3T.

Consequently `2U = 2T + W` and `2Z = 2T + V`. Since we started with
an opening counted by T, **both** exits are available. In a least
counterexample every edge has an opening by the one-zero flow theorem,
so in the unrestricted count both exits strictly increase the count.

Now suppose neighbour 2 is a third five. Isolate that vertex too.
An opening at spoke 4 forces W positive in its own exterior class.
The third five gives U = T, contradicting `2U = 2T + W`. Thus
[every such start can be repaired](../MettapediaFourColor/LocalPortMomentApply.lean).
The native application obtains the opening from a one-zero flow,
integrates it on the sphere and recovers strict progress for a
deficient sign assignment. The exchange theorem itself uses no
minimality. These are exchanges on a common exterior with three
or four vertices removed. They give no length bound for walks
at a fixed four-port opening.

**Why the counts compose.** A switch with fewer removed centres
restricts to a sequence of whole-component switches on the common
exterior. Thus [the same class](../MettapediaFourColor/LocalPortMomentClass.lean)
works for each identity. Filling a free coordinate averages over
exactly four choices. This accounts for a factor of 64 when the
triangle is filled. The [native disk proof](../MettapediaFourColor/LocalPortMomentDisk.lean)
checks cyclic order, the boundary and the surviving exterior graph.

**Finite checks.** Split the colours into two pairs by a fixed
nonzero Klein difference. Select two positions from each side of
the split and score each pair +1 for agreement or −1 for disagreement.
For each specified binary boundary pattern, planarity separates at
least one of the selected pairs. Switching the component through its
first position reverses the product of the two scores. This
[involution](../MettapediaFourColor/LocalPortMoment.lean) preserves
the split, the component partition and the chosen pair. The sum
therefore vanishes within the class. Lean checks the finite linear
identities expressing the required differences of filling counts
using these scores. The pentagon uses three tests, the hexagon
eight and the triangle 24 plus their reflections. These last
identities currently use kernel computation. Which contacts force
a finish on arbitrary spherical maps remains open.

## A loop of blocked contacts cannot amplify forever

There is a way to combine the counts even when the next opening is
not specified in advance. Isolate a chosen set of centres S and keep
one actual Kempe class on the remaining graph. A switch on a less
punctured graph restricts to switches of whole components here. All
counts below use this **same class**, including when regions overlap.
Write X(e) for the number of complete named assignments in the class
with just one conflict, at e. Suppose the class gives no full colouring.

* At a five, all spokes have equal counts.
* At a six, X₀ + X₁ = X₃ + X₄. In particular if X₀ ≤ X₁ and X₄ ≤ X₃,
  then X₀ ≤ X₃. This lets a comparison pass between two opposite
  pairs of fives even when the pairs do not touch.
* At a six with fives at 0 and 1, the two flanking spokes together
  have count 3X₀. Each has count at least X₀.
* At a seven with fives at 0,1,2, the **opposite** spokes at 4 and 5
  together have count **at least 3X₁**. The other four degrees are free.

In the last two rules at least one exit has strictly larger count if
the input has positive count. An opening at the input gives positivity.
[Follow comparisons](../MettapediaFourColor/LocalPortTripleLead.lean)
to such a split. If both branches lead back to the active set and this
works from every active edge, take an edge of maximum count in that
finite set. Its count would have to increase. Thus the original class
contains a complete colouring. This argument works for an arbitrary
[network](../MettapediaFourColor/LocalPortTripleNetwork.lean), with
no bound on the number of centres or the length of the exchanges.

For example, read `555*55*` around a seven, where each star denotes
one unrestricted degree. From an opening at the middle of the triple,
a path from the opposite pair back to the triple suffices. It may
follow edges between fives and cross sixes with two opposite pairs
as above. [The path theorem](../MettapediaFourColor/LocalPortTriplePathways.lean)
gives a complete colouring reachable with those centres isolated.
Alternatively select a set of fives. Let each travel to a triple with
both opposite petals in the selected set. They can go to different
sevens. The [selection theorem](../MettapediaFourColor/LocalPortTripleSelect.lean)
gives a colouring or points to a selected vertex for which that
geometric condition fails, with a reachable opening there.
The [strict gain](../MettapediaFourColor/LocalPortTripleGain.lean)
uses a single zero on the initial edge. The [native application](../MettapediaFourColor/LocalPortTripleNative.lean)
supplies all the disks and separates the two groups in a minimal
counterexample. The existence of such a returning network on an
arbitrary remaining sphere is open.

### Why the seven amplifies

Write the neighbours of H in order as u,y,x,U,V,W,Z. Erase x,y,u
of degree five, keeping H. The seven boundary sites are H,U, four
seams, Z in that order. Write their colours as w₀ through w₆.
Fill the path x,y,u with a,b,c. Consecutive colours must differ,
a avoids w₁,w₂,w₃, b avoids w₃,w₄ and c avoids w₄,w₅,w₆.
Count two things for each word.

* D counts fillings with b = w₀. These open just the middle spoke.
* O counts fillings together with a new hub colour avoiding
  w₁,w₆,a,b,c. If the old hub colour works we are already done.

Summing over the same exterior class gives ΣO ≥ 3ΣD by the test
below. When using assignments to all vertices the three free labels
give the same factor 64 on both sides. Each offer now conflicts with
exactly one of V,W. Otherwise the colouring is complete, since V and
W are adjacent. There is no double counting. The new hub colour is
different from U,Z and occurs at V or W. If U and Z differ this
exhibits three colours. If they agree, U,V,W already use three.
Thus the [old hub colour](../MettapediaFourColor/LocalPortTripleCount.lean)
is forced as the missing fourth. This proves the claimed bound.

### Finite check for the seven

The [kernel check](../MettapediaFourColor/LocalPortTripleWeigh.lean)
currently uses computation. Here is a small arithmetic reproduction.
Name the four colours 0,1,2,3 in order of first use. Of 91 proper
cyclic words, 60 have no immediate filling. For each of the three
splits of the palette into pairs put a mark at every site whose
layer differs from that at the preceding site, cyclically. In the
following tests `1` and `.` both require a mark, `-` requires no
mark. Read positions from 0 to 6.

```
1..11-1    7     1---111  -12     -.1111.    4     1111---   12
1111..-    2     -11--11   -6     111-..1   -4     .11-11.   -3
-11-11-   -6     1--1-11  -12     11-11..    4     .1-111.    4
..-1111   -2     1-111..    3     1-11..1    1     1-..111    6
1-111--   -6     --1111-  -12     --1-111    4
```

For each matching test take the four sites marked `1`. Multiply
the coefficient by +1 if the first and third colours agree and by
−1 otherwise. Do the same for the second and fourth. Sum over
tests and splits, then add the score of the reversed word starting
at the same hub. Each summand cancels by the four-position
involution above. Subtract this total score from 4(O − 3D).
The remainder vanishes except for +4 at 0101231 and 0123101,
+8 at 0120321 and 0123021, and six negative cases.

These six [have an immediate exchange](../MettapediaFourColor/LocalPortTripleExit.lean).
A request a/i starts just after site i in the split into layer 1
with colours 0,a and layer 0 with the other two. The actual return
gap j crosses in the opposite direction. For the listed j/layer
add a by bitwise XOR on that layer **outside** the interval
(min(i,j), max(i,j)]. This switches whole components. The new
word admits a direct filling in each case.

```
word       a/i       j/layer
0101201    2/3       0/0  2/0  5/1
0101212    2/3       0/0  2/0  4/1
0102101    2/0       1/0  4/1  6/1
0120312    1/4       1/0  3/0  5/1
0121202    1/1       2/0  4/1  6/1
0123012    2/0       1/0  3/1  5/1
```

Thus no negative remainder occurs in a class without a finish.
The cancellation on assignments uses actual component involutions.
It would not follow from a list of possible boundary colours alone.

### A forced repair one step outside the seven

The factor 3 above can be improved to **9/2**. This changes which
patterns force a repair. In the following diagram list the seven
neighbours of H in cyclic order. The extra five Y sits across the
edge xU from H. The question mark is completely unrestricted.

```
               Y(5)
               /  \
    u(5) y(5) x(5) U(6) V(5) W(5) Z(?)
                   H(7)
```

With a single opening at Hy, the [eight-centre theorem](../MettapediaFourColor/LocalPortHingeRead.lean)
gives a sequence of whole component exchanges on the exterior
isolating H,u,y,x,U,V,W,Y and a complete proper colouring at the end.
The reflected case uses a six at Z and a five across Zu instead.
Here is the argument.

1. Open at HV and suppose the class cannot finish. Write A for
   the common colour of H,V. In the graph with H isolated, no
   component on a pair of colours avoiding A can join U to W.
   Such a connection would separate V from all other rim vertices
   of its complementary colour pair. Switching that component at V
   would remove A from the rim and finish.
2. Keep the **entire closed neighbourhood of W** fixed. Switch U
   to the colour of W and then to any prescribed colour other
   than A. Each switch uses the colour of W. Touching a neighbour
   of W would put W in the same component, which step 1 forbids.
   Either switch can be the identity. The first step together with
   the old colour of U is reversible. Hence for each fixed reading
   at W and all its neighbours, the three choices for U occur
   [equally often](../MettapediaFourColor/LocalPortHingeUniform.lean).
3. An offer landing at HV must have U equal to W or Z. Indeed
   U,W,Z all avoid the old and new hub colours, and W differs from Z.
   Both W and Z were fixed in step 2. At most two thirds of the HV
   openings can therefore arise this way. The same holds at HW.
   Thus 3T ≤ 2(X(HV) + X(HW))/3 for T = X(Hy). The two counts
   agree because V,W are adjacent fives. Each is at least 9T/4.
4. At U the consecutive neighbours Y,x,H,V give
   X(UY) + X(Ux) ≥ X(UV) by the opposite sums for a six.
   Now X(Ux) = T and X(UV) = X(HV). So **X(UY) ≥ 5T/4**.
   This [strict increase](../MettapediaFourColor/LocalPortHingeBend.lean)
   holds before the degree of Y is known. When Y is a five,
   X(UY) = X(Yx) = T, impossible because we started with T positive.

With an arbitrary Y, the [same argument](../MettapediaFourColor/LocalPortHingeEscape.lean)
either finishes or supplies a reachable opening at UY. Any proved
comparison back to Hy is enough. In the [native geometry](../MettapediaFourColor/LocalPortHingeNative.lean)
a minimal counterexample must therefore have degree at least six
at Y. The calculation uses the seven-site check above. It adds
no search over exterior colourings. Whether every remaining map
supplies a successful pattern is still open.

### Both opposite exits have the same count

**W can have any degree.** The equality X(HV) = X(HW) holds in
each stalled class when only H,u,y,x are isolated, and continues to
hold when additional vertices are isolated. The exterior need have
no reflection symmetry. The proof compares two extensions of the
same exterior assignments.

Erase H and the path x,y,u together. In order around the opening
there are four seam vertices followed by Z,W,V,U. Fix the hub to
the colour of W and count compatible fillings of the path. Do the
same for V. The [boundary calculation](../MettapediaFourColor/LocalPortOppositeWords.lean)
counts every triple of colours on x,y,u, including multiplicity.
[Reconstruction](../MettapediaFourColor/LocalPortOppositeBudget.lean)
is bijective for each choice of exit. The two counts on a single
eight-letter word can differ.

The computer-only part is a [signed identity](../MettapediaFourColor/LocalPortOppositeWeigh.lean)
on this octagon. Exclude words that fill immediately or after one
legal interval exchange. Four times the difference of the two counts
is a weighted sum of 54 alternating tests minus their reflections.
Each signed test sums to zero over the class by a whole-component
involution. Both sums vanish **separately**. No reflected exterior or
assumed uniform distribution on boundary words enters the argument.
[The disk proof](../MettapediaFourColor/LocalPortOppositeDisk.lean)
justifies the cuts on the actual spherical dual.

Consequently either exit, chosen in advance, has at least 9T/4
openings. In the example above choose V and repeat step 4, with
no condition on W. This gives a [seven-centre repair](../MettapediaFourColor/StraightOppositeGain.lean)
on H,u,y,x,U,V,Y. The unused exit W is outside the patch.

More generally a [directed step](../MettapediaFourColor/LocalPortOppositeRoute.lean)
may turn across a six, losing part of the factor but retaining at
least 5/4. Use the same exterior class along every step. A nonempty
closed walk of any length from a positive opening would strictly
increase its own count. Hence a complete colouring is reachable in
the original class. A [return along fives](../MettapediaFourColor/LocalPortOppositeRelay.lean)
is one way to close the walk.

There is also a [simultaneous system](../MettapediaFourColor/StraightOppositeMass.lean)
on the entire dual. If the matching cannot improve, count all
labelled assignments with just one specified conflict. Every edge
has a positive count and all comparisons above hold together, even
on overlapping patches. The theorem `persist_of_loads` exposes
this necessary condition together with the lower bound of ten large
faces. Proving that every remaining sphere admits an improvement
is open. The count argument gives no bound on exchange length.

### When pentagons form triangles

A pentagon is a degree-five vertex in the triangulation. Mark it if
its neighbours in cyclic order have degrees 5,5,A,B,C with A,B,C
at least seven, in any rotation. This puts **no upper bound** on the
other degrees. Let N count the unmarked pentagons. If all the
[junctions](../MettapediaFourColor/LocalPortJunctionPayment.lean)
below are absent, we have

```
3 N ≥ 36 + 2 sum over vertices of max(degree − 9, 0).
```

For example, avoiding every junction costs at least twelve unmarked
pentagons, or sixteen in the presence of a vertex of degree fifteen.
This is a supply theorem on the embedded graph before any colours
are chosen.

**Why four units?** Euler gives twelve more pentagons than the sum
of d − 6 over the high vertices (d ≥ 7). Give each such vertex room
for 4(d − 6) units. Each marked pentagon sends a unit to A,B,C and
at least one extra. Send the extra to B when B ≥ 8 or A = B = C = 7.
Otherwise B = 7 and send an extra to each of A,C of degree at least
eight. The formal rule also accepts some payments from unmarked
pentagons. [Counting at both ends](../MettapediaFourColor/LocalPortJunctionBalance.lean)
shows that the shortfall below four equals 48 plus unused capacity
plus overpayments. Each unmarked pentagon accounts for at most four
units of the shortfall.

**Why is there room?** Read the runs of fives around a recipient.

* At seven a run contributes at most two, one at each end or two
  from an isolated five. Overloading needs three runs. With seven
  positions, either three isolated fives or two isolated fives and
  a pair can occur. The extra payments force the neighbours that
  supply the [two charts](../MettapediaFourColor/LocalPortJunctionThreeRuns.lean).
* At eight a contributing end sends at most two. Overloading needs
  five contributing positions. Only two pairs and a singleton fit.
  At least four send two, forcing tips on the pairs and a seven by
  the singleton. This supplies the [third chart](../MettapediaFourColor/LocalPortJunctionOctagonSupply.lean)
  in one of two orientations.
* For d ≥ 9 at most two of any three consecutive positions can
  contribute. Counting each position three times gives load ≤ 4d/3,
  leaving at least 8(d − 9)/3 unused. This gives the extra term.

**From a chart to a repair.** Erase one pentagon, retain an actual
colouring outside the centres and use the cyclic order to place
the boundary. The [elimination order](../MettapediaFourColor/LocalPortPlateEliminate.lean)
selects mutually compatible colours on the centres. Exterior
exchanges act on whole components. The same boundary vertex can
occur more than once. Its colour always comes from one assignment.
The computer-only parts are the finite chart and cyclic pattern checks
and the boundary exchange calculations at widths eleven and twelve.
The [native consumer](../MettapediaFourColor/StraightJunctionGain.lean)
gets the erasure from the single-conflict hypothesis and a strict
improvement from the resulting full colouring. The
[remaining problem](../MettapediaFourColor/StraightJunctionResidual.lean)
still includes spheres with many unmarked pentagons. This argument
does not remove a certificate from the classical assembly.

### How two refusals pay for each other

The [stronger supply theorem](../MettapediaFourColor/LocalPortJunctionShortfall.lean)
counts a smaller set. Let N count pentagons that touch a six or
have two pentagonal neighbours two positions apart. Count each
pentagon once, even if it satisfies both tests. In the same
embedded geometry a repair is forced unless

```
3 N ≥ 36 + 2 sum over vertices of max(degree − 9, 0).
```

This covers the case of isolated fives, pairs and triangles in any
combination, with no six touching a five. Sixes elsewhere are
unrestricted. The repair uses an actual colouring with a low vertex
erased, supplied by a single-conflict field in the persistence problem.
The graph inequality itself uses no such field.

Here is the extra argument. Give each isolated five or member of a
pair one unit at each high neighbour. At seven and eight the only
issue is a crowded rim.

* **Seven.** Three runs are still needed to exceed capacity. With a
  pair and two singletons, a double receipt at either singleton
  forces [opposite wings](../MettapediaFourColor/LocalPortJunctionSeven.lean).
  With three singletons, two double receipts suffice for the
  [two placements of the extra tips](../MettapediaFourColor/LocalPortJunctionTips.lean).
  The third singleton needs no prescribed continuation.
* **Eight.** The two pairs and singleton are still forced. If the
  singleton sends only one, all four ends must send two. This
  forces sevens on either side of the singleton. A single pentagonal
  tip beside either seven suffices for the [same repair](../MettapediaFourColor/LocalPortJunctionEight.lean).
  If neither tip exists, the singleton is isolated. The eight is
  allowed to refuse its unit in precisely the prescribed neighbourhood.
* **Larger vertices.** The three-position bound still applies.

A member of a pair with four high neighbours therefore pays four.
For an isolated pentagon with five high neighbours, look at any
three consecutive neighbours. An eight can refuse only between
sevens. The only possible way to take less than two units is for
both ends to refuse. Here the two full neighbourhoods interact.

```
        8     7     8       on the pentagon
         \    |    /
          pentagon

  pentagon 8 5 x y 5 8      cyclically around the common seven
```

Each refusal forces an [arm](../MettapediaFourColor/LocalPortJunctionArms.lean).
Together they give the displayed row with x and y different from
five. The other two fives touch an eight, so neither is eligible for
a second unit there. The common seven has room for **two** from the
original pentagon. This [bonus](../MettapediaFourColor/LocalPortJunctionBonus.lean)
depends only on its own row. Thus every three consecutive neighbours
take at least two. The five triples take at least ten, counting each
receipt three times. The integer total is at least four.

The [degree count](../MettapediaFourColor/LocalPortJunctionFunded.lean)
and [strict matching gain](../MettapediaFourColor/StraightPentagonGain.lean)
are uniform. The finite corner checks, the run classifications and the
two new boundary calculations at widths eleven and twelve remain
computer-assisted. The argument does not establish that the class
is closed under erasure. The [open implication](../MettapediaFourColor/StraightPentagonResidual.lean)
requires a further improvement when the inequality holds and no
repair has yet been supplied.

### Twenty branches or a repair

Work in the internally six-connected cubic sphere of the persistence
problem. Read degrees in its triangulation. Suppose that every five
sees only fives and sevens. Call a five a **branch** if at least
three of its neighbours are fives. With the one-edge defect fields,
**at most nineteen branches suffice for a strict improvement**.
There is no bound on the number of unbranched triangles or chains of
pentagons. Vertices away from the pentagons can have arbitrary degree.

The new step uses the way a colouring enters a hole. Consider the
following seven and three singletons in its rim.

```
      a   p   c   d   u   g   q     cyclic order
      7   5   *   *   5   7   5
      ^               |   ^   |
      |               +---+   |
      +-----------------------+
```

An arrow from a five to a seven means they share a pentagonal
neighbour. Suppose u points at g and q points at a. Erase q. The
given field still colours seven of the eight cells in the
[chart](../MettapediaFourColor/LocalPortJunctionForwardTips.lean).
Consequently the word on the twelve boundary sites must extend to
those seven cells **together**. Five passes of the exchange rule
suffice on this entry domain. The [entry theorem](../MettapediaFourColor/LocalPortPlateErased.lean)
reads the complete field and returns a route of actual component
switches and a full colouring. Colours can change even on cells used
to justify entry. Testing every proper boundary word would discard
the information that those seven cells were coloured.

Here is how this gives a global count.

1. Give each pentagon ten units. Send two to each neighbouring
   seven, plus one per pentagon they have in common. This pays ten
   except that each adjacent pair of fives on the rim costs two.
   The earlier reductions exclude three consecutive fives around a
   five, so there is at most one pair. If none of the three fives
   in that triangle branches, pay the missing two to the middle
   of the three sevens.
2. On a seven, the initial charges from a pair or triple of fives
   are six or ten. A singleton costs two, or four with the bonus.
   Through a one-vertex gap between runs, [send](../MettapediaFourColor/StraightPoleHingeCrossing.lean)
   two for one nonsingleton end and three for two. Deduct one just
   once if a sending end carries the triangle mark. A gap receiving
   a transfer has singletons on both sides by the wing exclusions.
3. [Every seven retains at most ten](../MettapediaFourColor/StraightPoleHingeSeven.lean).
   The delicate case has three singletons, charged six before
   bonuses. A bonus forces an arrow across each incident gap. Two
   successive arrows give the chart above or its mirror. Two outer
   arrows pointing inwards give the earlier outer chart. Thus a gap
   receiving three leaves the other gap empty. With a bonus the two
   gaps together receive at most two, and two bonuses are impossible.
   A triple facing a pair with a further shared pentagon gives a
   [nine-site repair](../MettapediaFourColor/LocalPortJunctionTripod.lean).
4. The transfers cancel in the sum. Euler leaves a deficit of at
   least 120. A branch and its two possible triangle neighbours can
   account for at most six. Taking the union, even with overlaps,
   gives the [lower bound of twenty](../MettapediaFourColor/StraightPoleHingeBranches.lean).

The [general inequality](../MettapediaFourColor/StraightHingeGain.lean)
also handles mixed neighbourhoods. Each five pays two directly to an
eight, three to a nine and four to each higher neighbour. At an eight
a transfer needs a five beside it, so two consecutive positions take
at most five. Let B count branches and U be the sum of positive
shortfalls from ten at fives touching a six or a vertex above seven.
In any surviving obstruction,

```
6 B + U ≥ 120 + 3 (number of nines) + 6 sum of max(degree − 10, 0).
```

The [remaining implication](../MettapediaFourColor/StraightHingeResidual.lean)
still requires an escape when this inequality holds. The proof uses
a low vertex erasure supplied by the single-conflict fields. It gives
no induction that keeps all pentagons surrounded by fives and sevens.
The new boundary calculations at widths nine and twelve, the chart
incidences and the small cyclic classifications are computer checked.
The complete classical proof retains its existing coverage and repair
counts.

### Any number of branches

The [new gain theorem](../MettapediaFourColor/StraightBranchGain.lean)
removes the limit of nineteen in the preceding result. As there, assume
the internally six-connected cubic sphere and the one-edge defect fields
of the persistence problem. In its triangulation suppose each neighbour
of a five has degree five or seven. The theorem supplies a strict
improvement of the signed matching. It actually finds a proper colouring
from the weaker input of low vertex erasures.

The main idea is to reserve two units of capacity for a branch
**across the opposite edge**. Consider a triangle of fives. Its
two wings x and y have just two pentagonal neighbours each. The
centre z has a third. The earlier small move and the five-position
count force this shape whenever a branch belongs to such a triangle.

```
                 u                 five
                 |
                 z                 branch
               /   \
              x-----y              wings
               \   /
                 h                 seven
```

Look at the seven h on the other side of xy. Here is its rim.

```
    position      0   1   2   3   4   5   6
                  x   y   .   .   ?   .   .
```

* No other five fits at 2 or 6. Each wing already has two.
* A five at 3 or 5 gives the [fringe repair](../MettapediaFourColor/LocalPortJunctionFringe.lean).
  Its eleven boundary sites need only admit the field with one wing
  erased. This qualification matters for this disk.
* A five at 4 that itself belongs to a triangle as a wing gives the
  [span repair](../MettapediaFourColor/LocalPortJunctionWideSpan.lean).
  Here the exchange works from any proper colouring of the exterior.

So without a repair the pair contributes six and the only possible
other five contributes at most two. There are no transfers across a
single gap. The [spare two units](../MettapediaFourColor/StraightBranchSite.lean)
go to z. There is only one adjacent pair on that rim. The edge xy has
just two incident triangles, so [two different branches](../MettapediaFourColor/StraightBranchReserve.lean)
cannot spend the same reserve.

Here are the changes needed to balance the other heptagons. Give the
two-unit bonus at the middle seven to every wing, including wings
beside a branch. Keep the one-arm rule from the preceding proof.
For two arms send four units, reduced to two if either end is a wing.
The five potentially expensive rim patterns are the same.

* In a triple facing a pair, the tripod repair excludes a triangle at
  the pair. Both ends of the triple cannot be wings. That would give
  its middle three pentagonal neighbours in triangles, exceeding two.
  Thus the two gaps send at least six of the sixteen units.
* A pair and two singletons send at least one on either side of the
  pair. If the opposite gap receives more than two, both arms are
  present and the fork repair excludes a triangle at the pair.
  Both sides then send two, enough even for a receipt of four.
* For three singletons the two directional exclusions still apply.
  If the middle singleton is a wing, neither partner can branch.
  Otherwise one of the outer singletons supplies exactly the fringe
  above. For two singletons a wing bonus discounts any double receipt.
  Four consecutive fives still supply an earlier repair.

Every seven now carries at most ten, including any reservation. Every
five accounts for at least ten. Euler requires at least twelve more
fives than sevens. The [accounting contradiction](../MettapediaFourColor/StraightBranchBalance.lean)
therefore has no branch-count hypothesis.

The finite chart, word and cyclic-pattern checks remain computer
assisted. The [residual implication](../MettapediaFourColor/StraightBranchResidual.lean)
now asks for an improvement in the presence of a five touching a six
or a vertex of degree at least eight. The hypothesis on neighbours is
used on the original triangulation. We have no claim it survives
deletion. Classical coverage and certificate counts are unchanged.

### Thirty contacts with sixes

[The next theorem](../MettapediaFourColor/StraightWideGain.lean)
keeps the same internally six-connected sphere and erasure hypotheses.
Now **only fives lying in a triangle of fives** must see exclusively
fives and sevens. Other fives may touch vertices of any degree.
With fewer than thirty edges between fives and sixes the map admits a
complete colouring. With the one-edge defect fields this gives a strict
gain in the matching problem.

Here is the count. Use ten units per five. Keep the rules at sevens.
A five pays each neighbour of degree six or at least eight two units
plus one per pentagon beside their edge. If the five is outside all
pentagon triangles, each neighbour that is also a five is isolated
on its rim. Skipping that neighbour saves two and adds one to each
neighbouring payment. The sum stays ten. The argument for triangles
is unchanged.

A large vertex of degree d has capacity 10(d−6). In one position
on its rim it can receive at most four units. A five pays directly.
A seven can transfer across a gap between two fives, at most two
units from each side. All other positions receive zero. Thus when
d is at least ten, 4d fits, leaving at least 6(d−10) units spare.

The smaller rims have an extra restriction. A pentagon can point
into a neighbouring gap if it shares an outside five with the
seven there. It cannot point both ways. Those two outside fives
would be consecutive neighbours of the pentagon. Their triangle
would touch the large vertex.

To check the count by hand, write 5 for a pentagon and a dot
for any other neighbour. Count two per 5, two per adjacent pair
of fives and at most four per gap of one dot between fives. Five
consecutive fives at an eight or six at a nine give a repair.
For the remaining words exceeding capacity under this coarse bound,
rotation leaves the following possibilities.

| Rim | Direct | Why the excess disappears |
| --- | ---: | --- |
| 5555.55. | 20 | Every possible pointer gives a repair by the quartet or the pair. |
| 555.555. | 20 | The two triples give a repair directly. |
| 555.5.5. | 14 | A specified end of the triple cannot point into its gap. The other end and the two singletons add at most six. |
| 55.55.5. | 14 | The pairs cannot both point inward or both outward. At most three pointers remain. |
| 5.5.5.5. | 8 | Each singleton points at most once. |
| 55555.55. | 24 | One end of the pair cannot point inward. The three other ends add at most six. |
| 5555.555. | 24 | The two runs give a repair directly. |

The geometry for the [long runs](../MettapediaFourColor/StraightBranchReadLong.lean),
[split runs](../MettapediaFourColor/StraightBranchReadSplit.lean),
[three runs](../MettapediaFourColor/StraightBranchReadSeparated.lean)
and [nines](../MettapediaFourColor/StraightBranchReadNines.lean)
identifies the same shared vertices in the actual cyclic orders.
Ten disks use one [entrance and reconstruction law](../MettapediaFourColor/LocalPortPlateContract.lean)
in either orientation. Nine accept every proper exterior. The
[trailing triple](../MettapediaFourColor/LocalPortWideTrailing.lean)
uses the remaining interior when the end five is erased.
The disk incidence and exchange checks at widths 9 through 13
are computer-assisted, as is Lean's short binary word classification.

Euler now forces at least 120 units onto the sixes, plus the
unused capacity above degree ten. A seven cannot transfer to a six
under the earlier exclusions. Each incident five supplies at most
four, giving the [thirty-contact bound](../MettapediaFourColor/StraightBranchWideEuler.lean).
The [remaining implication](../MettapediaFourColor/StraightWideResidual.lean)
keeps the sharper weighted inequality. It allows a triangle of
pentagons touching a six or an eight-plus vertex, or sufficiently
many contacts with sixes. It still asks for an improvement on
those maps. This argument leaves classical coverage and the
independent certificate count unchanged.

### Twenty contacts of two kinds

Keep the internally six-connected sphere and erasure hypotheses.
Allow arbitrary neighbours even on triangles of pentagons.
Mark a pentagon if it belongs to at least one such triangle.

Count one for each of the following edges.

* A pentagon meets a hexagon.
* A marked pentagon meets a vertex of degree eight through fourteen.

If the total is **below twenty**, the
[native map has a full colouring](../MettapediaFourColor/StraightBorderGain.lean).
With a single-edge defect field at every edge this supplies a
strict gain. The count is of edges, so different contacts on the
same face count separately.

#### One reservation shared by two wings

Call a pentagon clean when every neighbour has degree five or seven.
Give a wing its earlier bonus only if the wing itself is clean.
The [one-sided repair](../MettapediaFourColor/StraightBranchShield.lean)
at its fringe needs two sevens on this side alone.
Reserve two units opposite a branching triangle only when both wings
and the centre are clean.

A marked pentagon p that is not clean now pays **six in total**
on each edge to a six or to a vertex of degree at least eight.
The ordinary fee on such an edge lies between two and four.
The increase therefore covers the two units that p itself can lack.

Suppose a clean centre loses its reservation. At least one of its
two wings sees a neighbour of degree other than five or seven.
Each wing has just two pentagonal neighbours by the
[branch geometry](../MettapediaFourColor/StraightBranchPair.lean).
So neither can be a centre, and the same wing cannot need to help
two centres. Take one exceptional edge of the wing. The centre
cannot flank that edge because it is clean.

* If the other wing is clean too, neither flank is a five. Raising
  two to six pays two for the wing and two for the centre.
* If both wings see exceptional edges, at most one flank of each
  is a five. Raising at most three to six pays two for each wing
  and one from each for the centre.

These [transfers](../MettapediaFourColor/StraightBranchBorder.lean)
[cancel in the sum](../MettapediaFourColor/StraightBranchBorderSource.lean).
Every pentagon now accounts for at least ten units.

#### Which vertices can absorb the surplus?

At a vertex of degree d at least eight, let m count its marked
pentagonal neighbours. Each position costs at most four, or six
if marked. Subtract the capacity 10(d−6) to get 60 + 2m − 6d.
A second estimate comes from the earlier rim argument. Raising
the fee adds at most four per marked pentagon. On an octagon only,
a singleton can also point both ways. This costs two further units
and the two outer tips prove the singleton is marked. The
[rim calculation](../MettapediaFourColor/StraightBranchBorderLoad.lean)
therefore bounds the excess by

    d = 8      min(6m, 60 + 2m − 6d)
    d ≥ 9      min(4m, 60 + 2m − 6d).

In particular, at d ≥ 15 even m = d gives a nonpositive excess.
Keep negative terms. A seven still fits its budget. Each contact
with a six costs at most six. Unless there is a repair, the
[sum of these bounds](../MettapediaFourColor/StraightBranchBorderEuler.lean)
must reach 120 by Euler's identity. This proves the twenty-edge
test and a stronger weighted version. For example, at d = 12
even six marked neighbours contribute at most zero.

The [remaining implication](../MettapediaFourColor/StraightBorderResidual.lean)
retains both tests. It still needs an improvement where enough
such edges coexist. The argument reuses the earlier computer-assisted
disk and rim checks. It adds no disk tables or classical certificates.

### Where two octagons share a load

Here is a second way to locate the obstruction. In the internally
six-connected sphere setting, count edges from fives to sixes or
sevens. Write s for the number of sevens. Add up d−12 over vertices
of degree d above twelve to obtain L. The
[geometric supply theorem](../MettapediaFourColor/StraightBranchReliefEuler.lean)
says that if

    E56 + E57 < 24 + 2s + L

then a repair window or a disk occurs. It uses Euler and the
geometry alone. In particular it works if **every five touches
only fives and vertices of degree at least eight**. There is no
upper bound on the other degrees. The
[native consumer](../MettapediaFourColor/StraightReliefGain.lean)
uses low vertex erasures to obtain a colouring. With a one-edge
defect field at every edge it gives a strict matching improvement.

#### The rule at a five

Send to each neighbour of degree other than five. Look on both
sides of that edge and count the flanking fives.

| Flanking fives | 0 | 1 | 2 |
| --- | ---: | ---: | ---: |
| Sender outside all triangles of fives | 2 | 3 | 4 |
| Sender on a triangle of fives | 4 | 3 | 5 |

Three consecutive fives around a five give the crown window. In
its absence the five sends at least ten. With no two consecutive,
each skipped five saves two and adds one to both adjacent fees.
With a consecutive pair the fees are 3, 4, 3. If there is a third
five it must be isolated and the fees become 5, 5.

#### One unit through each gap

A vertex of degree d at least seven has capacity 10(d−6).
Read its cyclic rim, writing a dot for any neighbour other than a five.
On an eight, four fives opposite two can cost 22 against capacity 20.
Pass one unit to the neighbour at each dot.

```
           5 5 5 5
           .  8  .    each dot receives one
             5 5
```

The same recipient could receive from several such octagons.
The [joint disk argument](../MettapediaFourColor/StraightBranchReliefAcross.lean)
shows why this works. On a receiving eight the sending position
has a five on each side. If a run of three extends from either of
these fives away from that position, one of two disks occurs,
according to which side of the sending octagon it faces. The disks
share *both* hubs and the two intervening fives. The cyclic orders
identify these vertices in the actual graph, also after reflection.
Thus, without repair, an incoming gap at an eight touches no triple.

To check the rest by hand, a singleton costs at most four, a pair
six and a run of length k ≥ 2 at most 5k−4. At any degree assign
each incoming unit to the next five. Its preceding flank is a dot,
so it costs at most four before that unit. This bounds the receipt
by five times the number of fives, including all transfers.

* At eight, four or fewer fives fit. A run of five or two triples
  gives a disk. Six fives leave only the paying pattern above.
  For five fives the possible run lengths are 4+1, 3+2, 3+1+1,
  2+2+1. Their direct totals are at most 20, 17, 19, 16.
  At 4+1 no gap can receive. At 3+1+1 only the gap between
  singletons can receive. In the other two cases even three
  receipts fit.
* At nine, six fives fit. Six successive fives give a disk. Seven
  fives leave 5+2 or 4+3. Both cost at most 27 plus two receipts.
* At ten, nine fives force seven successive ones. At eleven,
  eleven fives force eight successive ones. Each run gives a disk.
  All other words fit by the five-per-five estimate.
* For d ≥ 12, even 5d leaves at least 5(d−12) unused.

The transfers cancel between senders and receivers. Each five
supplies at least ten and Euler gives twelve more fives than
the total degree excess above six. So sixes and sevens together
must receive at least 120 + 10s + 5L. Divide by five to get the
claimed test. The [remaining implication](../MettapediaFourColor/StraightReliefResidual.lean)
also keeps the stronger inequality using the actual receipts.

**Computer-assisted steps.** Lean checks the small binary rim
inequalities and the disk incidences and boundary exchanges. This
uses the crown, consecutive runs at degrees eight through eleven,
two triples on an eight and the two new joint octagon disks. The
largest of these seven disks has twelve boundary sites. The proof
uses neither the classical catalogue nor the earlier heptagon
reservations. The remaining implication assumes both contact bounds.

### The same pentagon must see both kinds of large face

One could try to defeat the two arguments in separate regions.
Use sevens in one region and put all the larger neighbours of
triangles of fives in another. The following test rules this out
when there are few contacts with sixes.

Count every edge from a five to a six once, and call that count E.
Count each **pentagon with neighbours of all three kinds 5, 7 and
8 or more** just once, and call that number J. Keep the internally
six-connected sphere and erasure hypotheses above. Then

    E + J < 20   implies a full colouring.

In particular, without a 5–6 edge, twenty distinct pentagons
must each see all three kinds or the method already succeeds.
The [selection theorem](../MettapediaFourColor/StraightBranchMixSelection.lean)
uses just geometry. The [colouring and gain theorem](../MettapediaFourColor/StraightMixGain.lean)
uses the selected operation. The matching version uses the
defect fields as a source of erasures.

#### Count the cost of crossing between the two rules

Use the heptagon bill and its two-unit reservations at sevens.
Use the octagon rule from eight upwards. On an edge to a six
spend six when the pentagon sees no eight or larger neighbour,
and otherwise use the octagon fee. The estimates at each
receiving vertex continue to hold. The possible difficulty is
that a transfer leaving a seven can go to an eight or larger,
or a transfer leaving an eight can go to a seven. The two
estimates account for different transfers across such an edge.

                     p
                   /   \
                  7 --- H       H has degree at least eight
                   \   /
                     q

Both transfers require fives at p and q. Around p read the
consecutive neighbours x, 7, H, y in either orientation.
Allow two units if x is a five and one if y is a five. Do the
same on q's side. These allowances cover the cost of taking
out the transfers where the two rules meet. At a single pentagon
add the allowances over its five angles to obtain D. This uses
the actual neighbouring hubs and their shared fives. Its upper
bound can also be read on the five positions alone, by charging
even for a missing q and treating six like H.

With the crown excluded, D is at most four. Each run of
non-fives of length at least two can contribute only from its
two ends. Each end contributes at most two and the pentagon
has room for at most one such run.

A pentagon off triangles of fives already sends ten. A pentagon
on a triangle might also need to restore two units for the
lost reservation of a neighbouring branch. It can owe this to
at most one branch. Here is why the total deficit, including D,
is at most six.

* With a single consecutive pair of fives and three other
  neighbours, each end pays at least three. A seven in the
  middle pays two, and then each end contributes at most one
  to D. Otherwise the middle pays four and D is at most four.
* With an additional isolated five, the other two neighbours
  each pay at least four and D vanishes.

Thus even if twelve units are required, the fees plus six cover
twelve and D together. Outside this mixed case the earlier
one-sided estimates apply.

#### Keep the full inequality

Let T be six for a pentagon on a triangle of fives seeing both a
seven and an eight or larger. Else let T be its actual D. A
nonzero T requires all three kinds in the definition of J.
On summing, transfers within each system cancel. The
[combined Euler calculation](../MettapediaFourColor/StraightBranchMixEuler.lean)
forces, in the absence of a repair,

    120 + 5 L ≤ 6 E + sum of T ≤ 6 (E + J).

The [remaining implication](../MettapediaFourColor/StraightMixResidual.lean)
keeps the sharper first inequality as well as the simpler test.
It still requires a proof of progress when all the lower bounds hold.

**Computer-assisted steps.** The extra local check in Lean is
the [five-position inequality](../MettapediaFourColor/StraightBranchMixRates.lean)
over three symbols per position. The earlier finite rim checks and
disk exchange proofs are reused. There is no new colouring table.


### Only a branch beside another five can overload a seven

A pentagon can be part of a long path of pentagons. Its two sides may
touch different sequences of large faces. There is a way to count the
cost without following the path to its ends.

Use the same internally six-connected sphere and erasure hypotheses.
Let E count edges between a five and a six, and L be the sum of
max(degree − 12, 0). Count a seven once in C if its neighbours contain
this path, read either way.

    w   g   x   p   y
    5   .   5   5   5
            \ /
             5

The dot has degree different from five. The central p has at least three
pentagonal neighbours. The extra five shares the edge x,p on the side
away from the seven. The [exact incidence test](../MettapediaFourColor/StraightBranchAxisPosition.lean)
uses just adjacency, degrees and distinct successive neighbours.
With every triangle facial, the path follows the rim of the seven.

**If 2E + C < 48 + 2L, the geometric tests supply a repair.** In
particular, when E vanishes a surviving obstruction needs at least 48
distinct sevens of this type, however many other large faces it has.
This criterion and the preceding tests can all be used together.

#### Pay for a whole path with one rule

Call a five marked if it lies on a triangle of fives. Each five pays
one to each non-five neighbour. Double this payment between two fives.
Also double it opposite the edge of a triangle of fives, where neither
flank is a five. In the absence of the crown repair no five has three
consecutive pentagonal neighbours.

| Number of adjacent fives | Total paid | Where the extra units go |
|---|---|---|
| 0 | 5 | None |
| 1 | 4 | None |
| 2 | 4 | Between them if separated, opposite their edge otherwise |
| 3 | 4 | Both non-pentagonal positions |

At a receiving hub a single five thus costs one, or two if marked.
A consecutive run of k ≥ 2 costs 2k − 2. Only a seven can transfer
part of its bill. It can do so across an edge to another non-five
only when the two flanks of that edge are fives.

The two flanks choose a **single amount**. For each flank record
whether it is marked, whether it continues along the sending rim,
and whether it continues along the receiving rim. Here continuation
means that the next vertex on that side is another five. Call a
flank active if exactly one of the first two answers is yes.

* To a seven, send one if both flanks are unmarked and at least one
  continues on the sending side. Otherwise send zero.
* To an eight, normally send one if either flank is active. Send two
  for a marked singleton paired with an unmarked flank continuing on
  the sending side alone. Send zero for a marked singleton paired with
  an unmarked flank continuing on the receiving side alone. Also send
  zero if a marked run end is present without a marked singleton.
* Elsewhere send one per active flank.

The [same three bits](../MettapediaFourColor/StraightBranchAxisSend.lean)
read from the other hub interchange the last two answers.
Every incoming unit fits on a distinct neighbouring five that paid
only one directly. For example, at an isolated five two incoming
claims from opposite sides would require an unmarked five with both
outer arms present. Those arms form a pentagonal triangle with it.
This proves the [bound of two per five](../MettapediaFourColor/StraightBranchAxisBound.lean).

#### Why just this branch remains

Compare the load with 4(d − 6) at degree d. Twelve and above have
room, with 2(d − 12) to spare. At ten at least two neighbours are
missing from the run of fives, and at eleven at least one is missing,
by the earlier long-run repairs. At nine, eight and seven only rims
with at least seven, five and three pentagons respectively need
closer inspection.

For example, at a seven a triple costs four and a pair costs two.
In the arrangement `555.55.` one must pass on two units.
The pair cannot be marked by the tripod repair. Both ends of the
triple cannot be marked since that gives a crown. Each unmarked end
pays one across its gap. The sole possible missing unit is therefore
at a marked end of the triple. Its middle has a third pentagonal
neighbour across the marked edge. The other arrangement that can
lose a unit is `555.5..` or its reflection, by the same mechanism.
The [remaining rim estimates](../MettapediaFourColor/StraightBranchAxisCrowded.lean)
allow no loss. The geometric matches use the cyclic order in the
actual embedding.

The transfers cancel in the total. Euler gives twelve more units of
positive curvature than the large faces can absorb, each worth four.
A six costs at most two per incident five. Hence
[the precise inequality](../MettapediaFourColor/StraightBranchAxisEuler.lean)
in the absence of a repair is 48 + 2L ≤ 2E + C.

[Native colouring and gain](../MettapediaFourColor/StraightSpikeGain.lean)
use a common exterior field through the selected exchanges.
[Restriction of the remaining problem](../MettapediaFourColor/StraightSpikeResidual.lean)
keeps the previous inequalities too. A case above the new threshold
still needs a successful operation.

**Computer-assisted steps.** The direction inequalities at a gap use
two three-bit descriptions and three receiving degree categories.
The rim classification checks the 128, 256 and 512 binary masks for
sizes seven to nine. Nine additional disk proofs check exchanges on
rings of length 10 to 13. Two start from a colouring with one specified
cell erased. The other seven allow any proper exterior. All use the
same disk and exchange theorems. Those finite proofs and the earlier
window tests remain part of the argument.

### Starting from any spoke at a seven

At a vertex h of degree seven, take three consecutive neighbours of
degree five. The other four degrees are unrestricted. Consider one
class of assignments under exchanges of two colours on connected
components with the patch vertices isolated. The isolated vertices
can be recoloured individually. Use the same class throughout.

Let X(e) count the complete labelled assignments in the class which
are proper except at the single edge e. If the class contains no
proper colouring, [the seven counts in cyclic order](../MettapediaFourColor/LocalPortResponseExchange.lean)
must have the following form.

    degree       5     5     5     *     *     *     *
    X            T     T     T     N     F     F     N

                N + 9F = 23T
                9T/4 ≤ F ≤ 5T/2

Thus T/2 ≤ N ≤ 11T/4. Starting from a single conflict on **any**
spoke, one can either finish or obtain a single conflict on **any
specified** spoke. The [route theorem](../MettapediaFourColor/LocalPortResponseExchange.lean)
also works for an arbitrarily long chain of these choices and the
earlier transfers, with one common set of isolated vertices. The
underlying exchange sequence need not stay in single-conflict states.

There are two ways to finish.

* Follow a transfer of factor at least 9/4, then one of factor at
  least 5/4 arriving at any spoke of a qualifying seven. If the
  middle five there leads back to the start without decreasing its
  count, the arrival must have at least 45/16 times the starting
  count and at most 44/16 times that count. A positive starting
  count is impossible in a class with no proper colouring.
* Suppose the first N lies at a six u and the next F at a five v.
  If the other triangle along uv has a five at its tip, the
  [six-spoke balance and adjacent pair](../MettapediaFourColor/LocalPortResponseCorner.lean)
  give 2N + T = 4F. This would require N ≥ 4T. The reflected
  arrangement works too. Earlier tests already exclude this rim
  pattern under stronger erasure inputs. Here a single opening on
  any spoke suffices.

[The closing argument](../MettapediaFourColor/LocalPortResponseClose.lean)
returns a proper colouring in the same class. The [spherical application](../MettapediaFourColor/StraightResponseGain.lean)
gives strict gain. [The remaining existence question](../MettapediaFourColor/StraightResponseResidual.lean)
keeps the previous geometric restrictions and all these count
equations. A route to either finish has yet to be supplied in general.

**Computer-assisted steps.** The proof isolates h and the three
fives. For each assignment at the eight exposed sites it counts
ways to put back the three fives and tests for a unique occurrence
of a colour on the rim. [The counting identity](../MettapediaFourColor/LocalPortResponseCount.lean)
cancels the common multiplicity 64 × 4 of the isolated choices.
[Signed tests](../MettapediaFourColor/LocalPortResponseTest.lean)
use 160 terms for the equation and 30 for a lower bound, together
with their reflections and the earlier opposite-exit and five-spoke
lemmas. Each signed sum vanishes by a reversible component exchange.
[A verified index](../MettapediaFourColor/LocalPortMomentIndex.lean)
skips zero contributions. No enumeration of surrounding maps is
needed.

### Ten large vertices and an incidence test

Every finite connected simple spherical triangulation with **at most
ten vertices of degree at least seven** is four-colourable. Their
degrees are unrestricted. [The same proof](../MettapediaFourColor/ShortBoundaryCapacity.lean)
allows eleven if at least three of the eleven each have at least
three large neighbours.

The idea is to bound the charge a large vertex can receive by how
many of its neighbours are large. Two large neighbours pay each
other nothing. When a large vertex has many such neighbours its
allowance falls sharply.

#### The payments

Give each vertex of degree d a balance of 36(6−d). Euler gives 432
in total. Write A for a vertex of degree at least seven. Label an
edge by the degrees at the opposite corners of the two triangles
on it, grouping all large degrees together. Use the column of that
unordered pair in this [account](../MettapediaFourColor/StraightCoinAccount.lean).

| Payment | 55 | 56 | 5A | 66 | 6A | AA |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Five to its only large neighbour | 18 | 17 | 18 | 18 | 18 | 18 |
| Five to any other large neighbour | 18 | 15 | 15 | 4 | 12 | 8 |
| Six to large | 18 | 14 | 7 | 10 | 7 | 14 |
| Five to six | 0 | 5 | 9 | 0 | 14 | 8 |

A five with no large neighbour also pays eight to each neighbour.
These transfers cancel in the total. If no repair applies, the
[low vertex tests](../MettapediaFourColor/StraightCoinLow.lean)
leave fives and sixes with nonpositive balances. A large vertex
with k large neighbours has the following upper bound on its
**final** balance.

| k | 0 | 1 | 2 | 3 | 4 | ≥5 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| allowance | 43 | 43 | 42 | 26 | 12 | 0 |

For example, the coarse bound is 36(6−d) + 18(d−k), or 216−18(d+k).
It suffices for d ≥ 10, for nines with a large neighbour and for
eights with at least two. A seven with no large neighbour sees
only sixes in the surviving case. Its balance is at most 70−36.
The [remaining comparisons](../MettapediaFourColor/StraightCoinRows.lean)
use the actual cyclic order.

Two [open rows at a seven](../MettapediaFourColor/LocalPortTernaryShortPass.lean)
are 555665 and 556665 with one more neighbour. At an eight use
[5555565 and 5556565](../MettapediaFourColor/LocalPortTernaryLongPass.lean)
with one more neighbour. Reflections also work. Where all eight
neighbours have degree five or six, two layouts use a pair of
consecutive fives and a third five with [one gap on the right](../MettapediaFourColor/LocalPortTernaryPairedShort.lean)
or [one gap on the left](../MettapediaFourColor/LocalPortTernaryPairedLong.lean).
The other sites may be fives or sixes. These repairs use the shared
boundary method, with at most thirteen boundary positions. The
finite cyclic comparisons and repair checks still use computation.
[Micromath](../../../tools/fourcolor/micromath/embedded/README.md#counting-missing-payments)
checks the six numerical comparisons separately.

#### Why the induction works

[Summing](../MettapediaFourColor/StraightCoinEuler.lean) over the
sphere leaves at least 432 for the large vertices. Ten can absorb
at most 430. With eleven and the stated three incidences the
maximum is 11 × 43 − 3 × (43−26) = 422.

For the [general test](../MettapediaFourColor/StraightCoinCapacity.lean),
take **every subset** of the large vertices. Within the subset
count each vertex's neighbours in that subset, look up its
allowance and require the sum to be below 432. A smaller map may
lose large neighbours. Testing only the original full set would
miss precisely that problem. Each surviving subset injects into
the original large vertices retaining their mutual edges. Extra
edges can only lower the allowances. The same test therefore
passes to every smaller sphere used in the induction. All proper
subsets in the eleven-vertex example already pass the ten-vertex
test.

The induction descends in actual darts, uses planar erasures and
reconstructs one compatible colouring. [Different pieces](../MettapediaFourColor/ShortBoundaryCapacityPieces.lean)
cut at separating triangles may independently use this test,
the bound of four independent large vertices, even degrees or the
capped antiprism construction. [In the unrestricted problem](../MettapediaFourColor/StraightCoinResidual.lean)
a surviving obstruction must have at least eleven large vertices
and absorb at least 432 on the full large set. The allowance
argument alone leaves open how to escape when it can do so.

### Eleven large vertices by sharing outer contacts

[This induction](../MettapediaFourColor/ShortBoundaryCredit.lean)
colours every finite connected simple spherical triangulation with
**at most eleven vertices of degree at least seven**. It also permits
twelve if three of them each have at least three large neighbours.
The graph and the exceptional degrees can be arbitrarily large.

Here is the obstruction to treating every five independently.
Consider six consecutive neighbours of a seven with degrees
6, 6, 5, 5, 6, 6. Call a five private if it sees only one large
vertex. If both middle fives are private, look one layer farther out.

```text
             6    c    6
              \  / \  /
        6 -- 6--5---5--6 -- 6
                \   /
                  7
```

The two triangles on the edge between the fives determine one
common c on the outside. Neither private five sees another large
vertex. The [low-vertex restrictions](../MettapediaFourColor/StraightCoinPrivate.lean)
force the other two outer degrees to be six. Both choices for c,
five or six, give [a repair](../MettapediaFourColor/StraightCoinAdjacent.lean).
The proof reads the actual rotations, identifies the common corner
and uses a single colouring of the exterior for the whole patch.

The other row is 5, 6, 6, 5, 6, 6 or its reverse. If the middle five
is private, each of its two outer neighbours has degree five or six.
[All four choices](../MettapediaFourColor/StraightCoinApart.lean)
give a repair. In the absence of repairs these rows therefore have
to pay at least one of the smaller shared fees.

#### Where the factor 57 comes from

Use the same edge columns as above, with [these rates](../MettapediaFourColor/StraightCreditRates.lean)
and initial balance 57(6−d).

| Payment | 55 | 56 | 5A | 66 | 6A | AA |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Five to its only large neighbour | 29 | 29 | 29 | 29 | 29 | 29 |
| Five to a large neighbour when it has several | 29 | 21 | 22 | 6 | 21 | 13 |
| Six to large | 29 | 21 | 9 | 14 | 12 | 24 |
| Five to six | 0 | 7 | 14 | 0 | 21 | 16 |

A five with no large neighbour sends an extra twelve along each
edge. In the absence of repairs a five or six ends with at most zero. A vertex of degree d
with k large neighbours can receive at most 29(d−k). That bound
alone gives the following allowances for d ≥ 10, for nines with
k ≥ 1 and for eights with k ≥ 2.

| k | 0 | 1 | 2 | 3 | 4 | ≥5 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Final balance at most | 62 | 62 | 60 | 40 | 16 | 0 |

For a seven with no large neighbour, the only surviving row has
seven sixes. For [other sevens](../MettapediaFourColor/StraightCreditSeven.lean)
the two outer contact arguments above reduce the bill by at least
eight or twenty-three respectively. The [short rim checks](../MettapediaFourColor/StraightCreditRows.lean)
also use four [rows at an eight](../MettapediaFourColor/LocalPortTernarySplitPass.lean)
and a pattern of fives at a nine with [two](../MettapediaFourColor/LocalPortTernaryPairedNear.lean)
[orientations](../MettapediaFourColor/LocalPortTernaryPairedFar.lean).
The cyclic tests and patch exchanges are computer-assisted. The
new disk checks have at most thirteen boundary sites.
[Micromath](../../../tools/fourcolor/micromath/embedded/README.md#checking-shared-outer-contacts)
checks the arithmetic and the alternatives in the cyclic tests.

Now [sum all the balances](../MettapediaFourColor/StraightCreditEuler.lean).
Euler requires 684. Eleven vertices can absorb only 682. With
twelve and the stated three incidences they can absorb at most
12 × 62 − 3 × (62 − 40) = 678. Every proper subset of the twelve
has at most eleven vertices.

#### One surviving set must meet both demands

In general consider any subset of the large vertices and count
neighbours inside it. The theorem applies if **no single subset**
has both total allowance at least 684 and five pairwise nonadjacent
vertices. Each step into a smaller sphere preserves the test.
The surviving large vertices come from a subset of the original
large vertices and keep all their mutual edges. Adding edges can
only lower the allowances and remove independent choices. In the
reduced sphere, either the balance argument or the earlier theorem
on at most four independent choices therefore applies.

[Piecewise assembly](../MettapediaFourColor/ShortBoundaryCreditPieces.lean)
also allows different maximal pieces to pass this test, to have
all degrees even, or to be capped antiprisms. Degrees are measured
in the piece. [The remaining gain problem](../MettapediaFourColor/StraightCreditResidual.lean)
now requires at least twelve large vertices and capacity at least
684 on the dual, in addition to the earlier joint constraints.
These are necessary conditions. Universal gain is still open.

### Simultaneous choices at blocked pentagons

Choose any independent set of degree-five vertices in the triangulation.
Remove their spokes and keep the vertices as isolated sites. Their
neighbouring five-cycles may share vertices and edges. Fix **one**
Kempe class on this common exterior. A step swaps two colours on a
whole connected component of those colours.

Suppose every rim uses all four colours throughout the class. Each
rim then has exactly one diagonal with equal ends. Specify a diagonal
at each of the k holes, in advance. The
[product law](../MettapediaFourColor/LocalPortFiveProduct.lean)
says that exactly one field in 5^k has all the prescribed repeats.
The product is a conclusion about a joint distribution. There is no
assumption that a swap near one hole leaves the other rims alone.

1. For a single rim the [pentagon identity](../MettapediaFourColor/LocalPortMomentShort.lean)
   makes the counts of singleton positions equal. Each word has three
   singletons, so each position is a singleton three times in five.
   Number the rim 0 through 4. Among positions 3 and 4 there is always
   one singleton and a second one precisely when 0 and 2 agree.
   The [fraction](../MettapediaFourColor/LocalPortFiveFraction.lean)
   with this repeat is therefore twice 3/5 minus one, or 1/5.
2. First impose *inequalities* on earlier diagonals. Draw those chords.
   The old class restricted to fields proper on the new graph is closed
   under its swaps. A component can split on forgetting the chords,
   and swapping all the parts gives the same field. The geometric
   [separation proof](../MettapediaFourColor/LocalPortFiveChords.lean)
   at a fresh hole still works. For each chord copy the colour of one
   end to the old centre. Ends on the same side of a two-colour cut
   are connected through that centre by the two original spokes.
   Each successive inequality therefore retains four fifths.
3. Subtract the counts with an inequality from those without it.
   This imposes the corresponding equality, preserving the four-fifths
   identity at every remaining hole. Repeat until all prescribed
   equalities hold. This avoids identifying vertices in the graph.

For example, consider an odd rim of length 2n+1 with a degree-five
neighbour at every odd index. Open these n holes. At each hole choose
the diagonal joining its predecessor and successor on the rim.
All even positions would have to agree, yet the last and first are
adjacent. Thus in *every* starting class
[one hole can be filled](../MettapediaFourColor/LocalPortFiveOdd.lean).
The proof gives a sequence of actual component exchanges and one
proper field on the enlarged graph. It gives no bound on the number
of exchanges.

Now [restore as many centres as possible](../MettapediaFourColor/LocalPortFiveOptimal.lean)
within the starting class. Work in the orbit that keeps the restored
spokes proper. The product law holds on the remaining holes, or we
could restore one more. Even a [subset](../MettapediaFourColor/LocalPortFiveSubfamily.lean)
of them cannot occupy alternate positions of an odd rim.

#### Why there are several pentagons to test

In the [surviving dual geometry](../MettapediaFourColor/StraightBareResidual.lean)
let H count the large vertices (degree at least seven), L sum their
degrees in excess of seven and D count distinct pentagons touching
large vertices. Write B for the other pentagons. Let R count both
directions of large-to-large edges plus the large neighbours of each
pentagon beyond its first. Euler gives B + D = 12 + H + L.

Mark a six touching a pentagon counted by B. The local exclusions
ensure that it touches just one such pentagon and sees a large vertex.
Charge two per incident large vertex if there is just one, one otherwise.
Two consecutive marks from different pentagons
[force another large neighbour](../MettapediaFourColor/StraightBarePair.lean)
at both ends. Three consecutive marks cannot have the same source
by the four-cycle condition. Thus a mark paying two has an unmarked
six next to it on the rim. Give each unmarked six room two and every
other vertex room zero. For consecutive rim positions x, z, y we have

    3 pay(z) + 2 room(z) ≤ 4 [degree(z) = 6] + room(x) + room(y).

[Sum around the rim](../MettapediaFourColor/StraightBareWindow.lean).
The room terms cancel for every rim length. Each of the B pentagons
has five marked neighbours costing at least ten in total. Hence
15 B ≤ 2 E, where E counts edges from large vertices to sixes.
[Counting incidences](../MettapediaFourColor/StraightBareCount.lean)
gives E + D + R = 7 H + L and therefore

    180 + H + 13 L + 2 R ≤ 13 D.

With H at least twelve, D is at least 15 + L. To get D below sixteen
we would need L = 0 and R at most one. A seven without a large
neighbour cannot see a five under the surviving local exclusions.
More generally D ≤ 6 R + 8 L, ruling out that possibility.

[Select a pentagon of least remaining degree](../MettapediaFourColor/StraightBarePack.lean)
among the D, deleting it and its neighbours in that set. A step
removes at most four. If four are removed, the pruning lemma says all
four see a vertex of degree at least eight, since no leaf remains.
At most 8 L pentagons do. Hence for k selections, D ≤ 4 k and
D ≤ 3 k + 2 L. Together the bounds force at least five independent
pentagons. [Low erasure](../MettapediaFourColor/StraightBareGain.lean)
supplies an actual starting field for every nonempty subset of these.

The last hole remains the difficulty. Starting from a field proper
except at one centre already permits every other centre to be restored.
The product law on that last hole gives all five repeats in its class.
It does not produce a missing colour there or put the starts for
different holes in the same class. The argument retains the earlier
computer-checked local exclusions and the five-position word checks.
No classical catalogue entry is removed here.

### How many pentagons can remain open together?

Start from **any** proper colouring outside the chosen independent
pentagons. Keep one field with as few holes as possible in its Kempe
class. The next bounds all apply to that field.

Take any vertex h of degree d beside k remaining holes. Use the
product law to repeat the two positions flanking h on the rim of
each hole at once. The field witnessing these ties may depend on h.
The set of remaining holes stays the same.

* If k is positive, h is now the sole occurrence of its colour at
  each of these holes. Its other neighbours must use all three
  remaining colours. Otherwise [recolour h](../MettapediaFourColor/LocalPortFiveForced.lean)
  with the missing colour by a singleton swap. Its old colour then
  fits in a hole, contradicting minimality.
* Walk around h and temporarily write the common flank colour at
  each hole. This word is just for counting. Each hole prevents
  two colour changes and these pairs of edges are disjoint.
  Every colour in a nonconstant cyclic word has a [last occurrence
  before a change](../MettapediaFourColor/LocalPortFiveEnds.lean).
  There are at least three changes, so [2 k + 3 ≤ d](../MettapediaFourColor/LocalPortFiveDensity.lean).
  For k zero this follows from minimum degree.

Consequently any vertex of degree five or six touches at most one
remaining hole. Of three alternating holes around a six, at least
two are restored. If m such vertices together see all the selected
holes, [at most m remain](../MettapediaFourColor/StraightPentagonCapacity.lean).
For [weights](../MettapediaFourColor/LocalPortFivePrice.lean), give
each vertex h a nonnegative integer weight w(h). If every remaining
hole sees total weight at least r then

    r × holes ≤ sum over h of w(h) × floor((degree(h) − 3)/2).

There is also a [global bound](../MettapediaFourColor/LocalPortFiveCeiling.lean).
In the sum of 2 k + 3 ≤ d, each hole is counted at five neighbours.
Each even degree gives one more unit of slack. At a hole itself the
degree is five and k is zero, giving two units. Using the spherical
degree sum 6 N − 12 at N vertices gives

    12 × (holes + 1) + number of even degrees ≤ 3 N.

These bounds give simultaneous restoration in a single class. A final
isolated hole can still satisfy all of them.

### Moving the remaining holes and choosing their diagonals

The [mobility theorem](../MettapediaFourColor/StraightPentagonTravel.lean)
allows **any** set of pentagons in the spherical dual. Remove their
spokes and take a proper colouring of the resulting graph. All moves
below stay in the Kempe class of this field on that graph. A restored
vertex can change colour.

For a pentagonal hole x choose a neighbour y. Ignore y for a moment.
If the other four neighbours have four distinct colours, the two
alternating pairs cannot both be connected by their respective
two-colour paths in the disk. Interchange one component to make one
pair equal. The colour freed fits at x, with a possible conflict only
at y. This [sends the hole](../MettapediaFourColor/LocalPortFiveSend.lean)
to y. In particular two adjacent holes cannot survive at a minimum.

There is also a [move across a common neighbour](../MettapediaFourColor/LocalPortFiveJump.lean).
At a five choose another selected pentagon incident to it. At a six
offer two such pentagons. Reopen just the offered sites after making
the two flanks of the common neighbour agree. This frees a colour
there, which releases the original hole. At most one offered site
can remain open by the local bound above. At a minimum exactly one
must remain open, and every other hole stays in place.

Link selected pentagons that touch or have a common neighbour of
degree five. Choose a minimum in the given class.

* Each connected component of links has at most one remaining hole.
  Choose **any destination in its component** for each hole. The
  [path theorem](../MettapediaFourColor/LocalPortFivePath.lean) moves
  all the holes to these destinations in one field.
* At every destination choose the diagonal that should have equal
  ends. The [joint theorem](../MettapediaFourColor/LocalPortFivePlan.lean)
  realizes all these requests together. In the orbit with every
  other vertex restored, exactly one field in 5ᵏ realizes each
  specified tuple for k holes.
* Charge the entire closed neighbourhood of each component carrying
  a hole. A vertex of degree d belongs to at most ⌊(d − 3)/2⌋ of
  these neighbourhoods. To see this, move every hole that can reach
  a neighbour of that vertex to one there, then use the local bound.
  Inside a selected component only the hole of that component can
  count. For N vertices the [sum of neighbourhood sizes](../MettapediaFourColor/LocalPortFiveArea.lean)
  B, counted with multiplicity, satisfies

      6 k ≤ B,     2 B + 12 + number of even degrees ≤ 3 N.

This transports vacancies and puts restrictions on several surviving
vacancies. A single surviving vacancy can still satisfy the bounds.

### Steering vacancies through a region of triangles

Take any set of sites and cut all their incident edges. Start with **any**
proper colouring of what remains. Keep its Kempe class on this fixed
exterior throughout. An open site is a vacancy. All edges away from the
current vacancies must be properly coloured, including those restored
since the cut. Minimize the number of vacancies in this class once.

A vacancy at a five can move to a specified neighbouring site. At a six
offer two distinct neighbouring sites. The vacancy can move to at least
one of them. The destination can depend on the colouring. There are two
ways to see what the second rule costs.

* For consecutive exits, look at the other four neighbours in cyclic
  order. If they have all four colours, the two pairs in opposite
  positions cannot both be connected by their respective two-colour
  paths in the exterior of the hole. Exchange one component to make one
  pair equal. A colour is free on the four and can conflict with at most
  one of the two adjacent exits. The [four-position lemma](../MettapediaFourColor/LocalPortFourSites.lean)
  also deals with other vacancies on the rim.
* For **any** two exits use the [six-position law](../MettapediaFourColor/LocalPortSixClosed.lean).
  If all four colours always occur, count the fields where a position
  alone carries its colour on the rim. If the first count is zero the
  counts in order must be

      0, 2t, t, t, t, 2t     with t > 0.

  Indeed the [two differences](../MettapediaFourColor/LocalPortSixRatio.lean)
  between the third count and the next two are sums of signs that cancel
  by planar separation and a component exchange. This step uses a finite
  kernel check on rim words. There are thirteen possibilities up to
  renaming when the first colour occurs more than once. The hexagon
  balance and its rotation now give the two factors of two. Some position
  must be unique since six places carry four colours. So at most one
  exit is unavailable. Use a unique colour at the centre to put the
  only conflict on its spoke.

The [joint steering theorem](../MettapediaFourColor/LocalPortVacancyJoint.lean)
takes a different target set for each vacancy. Mark the targets, then
mark a five with a marked neighbour or a six with two marked neighbours.
Repeat this for each request separately. If each starting site gets
marked for its own request, all the vacancies can be placed at distinct
requested destinations **in one colouring**. Carry out a request, then
choose the next route in the resulting field. A collision would fill an
extra site and contradict minimality.

This gives a geometric application with no bound on width. In a region
of fives and sixes spanned by triangles joined across edges, start with
the two ends of any such edge. All sites get marked by crossing triangles,
so at most two vacancies remain. If the region has a five, mark just
one neighbour of that five on such an edge. The five gets marked next
and the entire argument runs again, with **at most one vacancy**.
Each choice of destination has its own continuation from the same
minimum field.

[Geometric supply](../MettapediaFourColor/LocalPortVacancySupply.lean)
holds, for example, in a connected region of fives and sixes with at most
one neighbour outside the region per site. The remaining neighbours at
each vertex form one run, so triangles propagate along every path.
In the [native dual](../MettapediaFourColor/StraightVacancyGain.lean)
the result either gives a strict improvement or forces actual openings
around the neighbours of every five in that region, in the starting
class. The argument does not eliminate the last vacancy.

### Where the last vacancy can go

Keep the same exterior colouring and allow actual two-colour component
switches on that exterior. Call a site *visited* if we can restore every
other vertex. A fully proper colouring visits every site. Different
destinations can use different continuations from the same start.

In a connected region of fives and sixes containing a five, with at
most one neighbour outside per site, **at least four sites in five are
visited**. Indeed, the preceding steering law visits one end of every
edge. A missed site can only have visited sixes as neighbours within
the region, since a visited five could send the vacancy to it. Two
missed sites cannot share a neighbour, since a six can send to one of
any two. Each missed five needs four distinct visited sixes and each
missed six needs five. This is a [packing bound](../MettapediaFourColor/LocalPortTenPacking.lean)
on simultaneous failures in a single starting class.

There is more information at each such six. Call it x and call the
missed site y. Open both. List the other neighbours of x in order
starting just past y. Every field reached by further switches with
both sites open must use all four colours on this five-term list.
Otherwise restore x in a missing colour and arrive at y.

* The ends of the list always differ. If they agree, each interior
  colour occurs just once. The second and fourth sites must be linked
  in their two colours, since a separate switch would remove a colour.
  The middle site must also be linked to one of the ends in their two
  colours. Either choice crosses the first link, impossible in the
  punctured sphere. Now a separate switch making the ends equal is
  impossible as well, so they are always linked in their own two
  colours. See the [five-site argument](../MettapediaFourColor/LocalPortFiveArc.lean).
* Starting with only x open, the five-term list repeats one of the five
  nonconsecutive pairs other than its ends. There are two ways to colour
  y for each pair. The [signed crossing equations](../MettapediaFourColor/LocalPortTenSigns.lean)
  give [equal frequencies](../MettapediaFourColor/LocalPortTenUniform.lean)
  for all ten possibilities within that orbit. The
  [twelve short equations](../../../tools/fourcolor/micromath/embedded/README.md#ten-choices-at-a-missed-exit)
  can also be checked by hand.

The [native conclusion](../MettapediaFourColor/StraightTenGain.lean)
gives strict gain or all these restrictions. Reaching a prescribed
vacancy still leaves the problem of filling it.

### Moving inward through a pentagonal star

A star here consists of a degree-five vertex and all five neighbours.
Take **any** set of open sites and any proper colouring away from
them. Minimize the number of remaining vacancies within its exterior
Kempe class. Suppose the entire star belongs to the original set and
each neighbour has degree five or six.

**Inward move.** A vacancy on any neighbour can move to the centre
while every other vacancy keeps its position. The field may change
far away. All choices belong to one sequence from the supplied start.

This reverses a previously available outward move. Join each such
centre to its spokes. By [following paths](../MettapediaFourColor/LocalPortSeamTravel.lean),
each connected component of this graph holds at most one vacancy
at a minimum. Prescribe any destination in each occupied component.
All prescriptions can be met in a single field, including along
chains of stars sharing just one spoke. More generally
[Guide](../MettapediaFourColor/LocalPortSeamGuide.lean) interleaves
these moves with the two-exit rule. The proof uses the field after
the previous move, so a change of exterior connectivity is allowed.
Two vacancies arriving at one site would contradict minimality.

**Supply on the sphere.** In a connected region of fives and sixes
with at most one outside neighbour per site, every interior five can
be the last vacancy. First use the spanning triangles above to reach
one of its incident edges, then move inward. If the starting class
does not yield a complete colouring, every edge at that pentagon
can in turn carry the only conflict. A missed five has exactly one
outside neighbour. These [native conclusions](../MettapediaFourColor/StraightSeamGain.lean)
place a vacancy. Filling that last site remains a further obligation.

#### Why the other vacancies do not get in the way

The [spoke argument](../MettapediaFourColor/LocalPortSeamSpokes.lean)
steers to any specified neighbour of the centre. Go round the ring,
offering the centre and the next neighbour at every six. The centre
itself can go straight to the specified neighbour. If a neighbour
is a five it can send the vacancy inward. If some second vacancy
touches the ring, steer to a spoke next to it and offer that site and
the centre. Minimality forbids landing on the occupied site.

This leaves a pentagon surrounded by hexagons with its next ring
clear. Open the whole star. Its ten outer vertices, in the order
read from the rotation system, are

```text
          u0 v0 u1 v1 u2 v2 u3 v3 u4 v4
petal i avoids  ui vi u(i+1)   and its two neighbouring petals
```

The u are corners and the v are hats. Choose an exterior field
reachable from the given one that minimizes the number of turns,
positions with unequal consecutive corners. Throughout the argument
a cut in the exterior acts on whole two-colour components. The
[installation lemma](../MettapediaFourColor/LocalPortSeamInstall.lean)
uses the actual vertices of a wheel of arbitrary size. The
[decagon application](../MettapediaFourColor/LocalPortSeamPatch.lean)
checks each attachment and returns to the original class.

#### Why turns can be controlled together

Suppose the corners at a turn are A and B. Switch the C,D component
at its hat, where C,D are the other two colours. If the component
reaches another boundary site, no A,B component crosses between the
two intervening arcs. Hence one can instead switch A,B on precisely
one arc. This erases the first turn and can add a turn only at the
other end. To keep the count minimal, the other end must be a hat
at a tie. This [alternative trade](../MettapediaFourColor/LocalPortTrade.lean)
proves that the original C,D switch fixes every corner and every
other turn hat. One may [prescribe the hats at all turns](../MettapediaFourColor/LocalPortSeamPreserve.lean)
in a single field. A changed tied hat always offers the alternative
of sliding the turn there. This part works at any length.

#### Five corners by hand

Use the colour names 0,1,2,3. There are eleven cases up to rotation
and renaming. With all corners equal the existing constant-corner
argument applies. When all five positions turn, use petals 23201
for corners 01012 and 23101 for 01023. Prescribe the other available
hat at each turn. For corners 00102, 00121 and 00123 use the last
four digits of 13213, 12032 and 12012 respectively. The two neighbours
of petal zero now agree, leaving room even after seeing its actual hat.

For 00012 prescribe petals 303 at positions 2,3,4. The two tied sites
block only with hats 11 or 22. In the first case switch at position 2,
leaving both fixed because 1 is a corner there. Use petals 23203.
In the second switch at position 4 and use 31301.

For 00112 prescribe hats 2,0,3 at positions 1,3,4. Failure forces
hat 0 to be 2. Switch positions 4 then 3, preserving hat 0. Another
failure forces hat 2 to be 2. Switch at 1. Touching either tied hat
would allow a slide to the preceding case. Finally switch at 4,
preserving both tied hats, and use petals 32301.

The three remaining cases use both 0 and 1 on the corners. Mark
hats in 2 or 3. Steering turns preserves the marks. A slide even
preserves the colours of all marked hats. The
[direct filling rules](../../../tools/fourcolor/micromath/embedded/README.md#when-the-five-petals-cannot-be-coloured-directly)
give the following deductions.

* At 00001, set turn hats 23. Unless we can fill, the tied hats
  are 111, 122 or 331. Thus a marked outer tie has a marked middle
  neighbour and an unmarked opposite end. At 00011 setting equal
  turn hats shows that the two long ties have the same mark status.
  Sliding either turn of 00001 to a marked outer tie violates one
  of these two facts. That hat must stay fixed. Replacing 23 by 32
  would require it to change. Hence all ties at 00001 are unmarked.
* At 00011 the short tie cannot change, as a slide there gives
  00001 with a marked tie. If marked, set both turn hats to the
  other marked colour d. Now change the first turn hat. To block
  both choices the long tie next to that turn has to change to its
  new colour. Sliding the turn onto that tie instead gives 00011
  again with equal turn hats d and with the old short tie now a long
  tie forced to be d, impossible. With the short tie unmarked the
  adjacent long tie cannot change either. A slide would give 00001
  with a marked tie or 00011 with unequal mark status on the long
  ties. The prescriptions 22 and 33 therefore force both long ties
  to be unmarked.
* At 00101, alternating the four turn hats works whenever the single
  tied hat is marked.

Only rows with every tie unmarked remain. Prescribe the turn hats
so the alternating corner-hat string is A, B or C in the following
table. Rows D and E are intermediate. For a request (a,i), take the
pairs of colours differing by bitwise XOR a. At boundary edge i
the pair changes. Planarity supplies a second such edge j bounding
a switchable interval. Check each possible j by switching one or
both pairs on the positions strictly after the lesser index through
the greater index. The grouped entries list one possible result
for each j. A suffix in parentheses gives petals, a named row continues,
and a dash returns to an excluded pattern at the original turn count.

```text
      row       a i    j          result
A 0101010212    3 0    1,2        0201010212 -
                       3,4        0202010212 -
                       5          0202020212 -
                       6,9        0131313212 (20203)
B 0101021013    2 0    1,2        0301021013 -
                       3,5        0303021013 -
                       6          D
                       7,9        0121201213 (30302)
C 0102120212    2 4    0          0302320212 -
                       1,3        0102320212 -
                       7,8        0102102012 -
D 0121201013    1 4    1          E
                       2,3        0121301013 (30232)
                       8,9        0121210103 (30321)
E 0131301013    3 0    1,2        0231301013 (10232)
                       3,5        0232301013 (10232)
                       6          0232302013 (10132)
                       7,8        0101031313 -
```

[Lean checks the five cut requests](../MettapediaFourColor/LocalPortSeamFinish.lean),
including the two higher-turn intermediate rows. Its finite checks
also include 64 corner assignments after fixing the first change,
short palette identities and the tied-site choices above. The proof
uses the planar separation law and the earlier constant-corner
lemma. No general colouring theorem or catalogue certificate enters.
The complete classical proof retains 633 coverage entries, 473
original certificates and 32 discharging rules.

### Keeping one colour through a sequence of insertions

Start with a pentagon using all four colours. Choose one position whose
colour occurs only there. Make a new vertex between two sites, keeping
their original edge, or copy a site and put a new vertex between its
two copies. In either construction **avoid the two inputs and the
chosen colour**. Three forbidden values leave at least one choice. The
next insertion may use the answer to any previous insertion. Arbitrary
nesting is allowed.

[The expression law](../MettapediaFourColor/LocalPortPackInsert.lean)
says exactly where the chosen colour ends up. It occurs at the copies
of the original site, nowhere else. Thus a fold preserves every exit
except the one it duplicates. The same expression always has the same
value. All edges justified by these expressions are proper, including
the intermediate diagonals. The [Micromath replay](../../../tools/fourcolor/micromath/embedded#one-insertion-law-for-two-rim-sizes)
uses this same vertex operation.

The geometric issue is why a single exterior colouring class should
offer any such pentagon to work with. Here is a result for a six and
a seven. The pentagon is a description of a set of boundary words.
Its diagonals need not be edges of the given graph.

#### Which words can an exterior supply?

Consider a finite graph with a cyclic rim and the disk separation
property `Divides`. Two disjoint connected sets cannot link alternating
sites of the rim. Take a nonempty class of proper fields closed under
switching whole two-colour components. Suppose the rim always uses all
four colours. For seven positions assume also that the colour at
position zero is never unique on the rim.

Count fields by **the complete pattern of equalities** of their rim
colours. A template contributes one to every proper equality pattern
that gives its pentagon four colours and respects its extra edge or
fold. The vector of actual counts is a sum of these vectors with
nonnegative **integer** multiplicities.

* [Six sites](../MettapediaFourColor/LocalPortPackHexagonLaw.lean)
  use one ear. There are six possible placements.
* [Seven sites](../MettapediaFourColor/LocalPortPackHeptagonLaw.lean)
  use either two ears or one fold. In the following list each five-digit
  word gives the original sites in cyclic order. The extra comparison
  specifies the intermediate edge or copied colour.

```text
A 23456 0=2    B 23456 1=6    C 23456 1≠6    D 23456 0≠2
E 12345 0=5    F 12345 0≠5    G 12346        H 12356
I 12456        J 13456        K 12345 1≠6
```

Here is the arithmetic behind both decompositions. Write `[AC]` for
a measured count whose word fits exactly A and C, so it must become
the sum of those two unknown weights. In each size the last problem
is to divide three piles U,V,W into two rows of totals P,Q. Their
totals agree. Fill the first row in order, then give the rest to the
second row. This works over the integers and needs no search.

* At six, U,V,W are `[AC],[BE],[DF]` and P,Q are `[ABD],[CEF]`.
  See the [placement order](../MettapediaFourColor/LocalPortPackHexagon.lean).
* At seven, take A,D to be the positive and negative parts of
  `[ABE]−[BDE]`. Take E,F likewise from `[ABE]−[ABF]`. Put
  `B = [ABE]−A−E`. The measured count
  `[BDF] = [BDE]+[ABF]−[ABE]` deals with the case where both
  subtractions are positive. Now fill the three columns below.

```text
           [GJ]   [ACH]−A   [EIK]−E
[ACGI]−A     G       C         I
[EHJK]−E     J       H         K
```

For example the words for these three column counts before
subtraction are `0102023`, `0101023`, `0120303`. The row counts use
`0101203` and `0102303`. The counts for A,D,E,F,B above use
`0102301`, `0120301`, `0101231` and `0120131`. The
[signed identities](../MettapediaFourColor/LocalPortPackHeptagonCut.lean)
supply the equal totals and the remaining nonnegativity tests.
[Elimination](../MettapediaFourColor/LocalPortPackHeptagonRead.lean)
checks that these choices reproduce every measured count.

**Finite checks.** The proof uses 16 signed identities on 20 equality
patterns and 48 on 55 respectively. Each identity cancels by a
sign-reversing whole-component switch. The tag comparisons, cut signs,
linear substitutions, placements and eligibility tests use finite
kernel calculations. An elementary derivation of the general
decomposition for larger rims is open.

**From counts to choices.** In a single orbit some template has
positive weight. Fix it *before* asking for a word. Every word it
permits has a witness in the original orbit, first up to equality
pattern and then [with the requested colour names](../MettapediaFourColor/LocalPortPackOffers.lean).
Different requests can take different routes. This argument never
combines independently chosen coordinates of two colourings.

#### Crossing a seven

Request three distinct neighbours of a vacant seven. Suppose they do
not form a single interval of three in its rotation. Either the centre
can be filled or at least one requested neighbour can take the vacancy.
Indeed, try the first request. If no filling or transfer is possible
there, use that position as zero. In an ear template only two sites
are added. In a fold the two added sites and the copied site are
consecutive. Thus some requested site is an unduplicated core site.
Make its colour unique using the insertion law. Give the centre that
colour and leave the site vacant.

[The argument](../MettapediaFourColor/LocalPortPackTrace.lean)
also works with other vacancies in arbitrary positions. Temporarily
complete the rim, then forget the extra edges. Each component switch
splits into whole switches in the graph with fewer edges.
[Joint delivery](../MettapediaFourColor/LocalPortPackDirect.lean)
uses the actual field after every move. At minimum vacancy count a
collision would give a smaller count. Distinct starting vacancies can
therefore be delivered simultaneously to distinct sites, even when
their permitted regions overlap.

### Growing an opening from one vertex

Take the simple spherical dual in the internally six-connected
setting. Start a region at **one prescribed vertex**. Use these
[geometric rules](../MettapediaFourColor/LocalPortTurnBasin.lean)
until none applies.

* Add a five with a neighbour inside.
* Add a six with two neighbours inside.
* Add a seven with three neighbours inside that do not form a
  consecutive triple. Any four neighbours suffice.
* At a five already inside with all neighbours of degree five or six,
  add its whole star.

Each addition gives a way to send a vacancy back into the previous
region. If the outside already has a proper colouring, minimize
vacancies in its exterior class and direct all of them to the initial
vertex. At most one remains. This works in **every** starting class.

#### Why the outside has a colouring

Call a five remote if it is outside and has no neighbour inside.
With at most five remote fives, the complement of any nonempty
connected region can be [peeled](../MettapediaFourColor/LocalPortTurnPeel.lean)
down to the empty graph. Each deleted vertex touches the region
and has at most three remaining neighbours. In reverse it can be
coloured even from arbitrary lists of size at least four.

Here is a hand argument. In a set S give each vertex of S weight
`6 − d − 2r`, with d its number of neighbours in S and r the number
of runs of such neighbours around its link. A completely full or
empty link has zero runs. The sum is six times the number of vertices
minus six times the number of edges plus six times the number of
triangles, all counted inside S. This uses the facial triangle
hypothesis. Adding a vertex changes the sum by `6(1−r)`. The numbers
of runs of the two colours of a cyclic word agree, so moving a vertex
between complementary sets leaves their combined sum unchanged.
[Euler gives twelve](../MettapediaFourColor/LocalPortTurnEuler.lean).

A proper connected region has weight at most six. Mark a boundary
vertex. More generally keep boundary marks reaching every vertex by
paths in the region. Deleting a mark leaves at most r new marks to
make, one per run. Each new mark now touches the outside. Induction
and the increment formula give an upper bound of
[six per mark](../MettapediaFourColor/LocalPortTurnRoots.lean).

So a nonempty outside has weight at least six. A remote five contributes
one. Other interior sites contribute at most zero. With fewer than six
remote fives, some boundary site has positive weight. A nonempty proper
link has at least one run, so that site has at most three neighbours
outside. Absorb it. Connectedness is preserved and the number of remote
fives cannot grow. Repeat.

#### A complete colouring from a connected cluster

[On the actual sphere](../MettapediaFourColor/StraightBasinGain.lean)
assume all fives induce a connected graph. From any one five the
region contains them all. Thus each five can be left out individually.
If **some connected set of at least five fives** has no neighbour of
degree eight or higher, a complete colouring follows. Other fives may
touch vertices of arbitrary degree. In particular this works if all
fives are connected and avoid such neighbours, since Euler gives at
least twelve fives.

The last step uses the existing bound of four on such clusters in
the absence of a repair. We weakened its starting assumption.
[Opening an edge at a five](../MettapediaFourColor/StraightPoleOpenFive.lean)
suffices for each window, branch and double exchange it uses.
These final local repairs retain finite kernel calculations.
The result requires neither minimality nor a prior supply of
one-defect fields. It gives a strict improvement for a narrow signed
state. It leaves open the case of separated regions or clusters
whose branches encounter large neighbours.

#### Many high vertices with a single main component of fives

There is a second way to finish. In the same simple, internally
six-connected spherical dual, let S be **one connected component of
the fives**. At most five fives may lie outside S. Suppose each
neighbour of S outside S has degree at most eleven. There is no
bound on how many high vertices there are, or on degrees farther
away. The [colouring and strict gain](../MettapediaFourColor/StraightRunGain.lean)
use no minimality hypothesis. A special case has all fives
connected and every neighbour of a five of degree at most eleven.

Here is why a long row occurs. If S is the whole sphere the earlier
all-five result applies. Otherwise the outside has weight at least
six. At most five units can come from interior vertices. At a
positive boundary point x, let u count its neighbours outside S and
r their runs, counted cyclically. The inequality is

```
6 − u − 2r > 0.
```

Two runs would use at least two neighbours and give weight at most
zero. Thus the neighbours in S form one interval or the whole rim.
In the interval case at most three positions lie outside it.
[Reading round x](../MettapediaFourColor/LocalPortTurnRow.lean)
gives at least d − 3 consecutive fives at this vertex of degree d.

The opening argument above starts at x. It takes in all of S along
edges of fives, leaving at most five remote fives, so it constructs a
proper colouring away from x. The [row repairs](../MettapediaFourColor/StraightRunField.lean)
consume this very exterior. For d from six to eleven they reuse finite
calculations for three to eight consecutive fives. These repairs are
the computer-assisted part. With the degree restriction removed,
`run_or_tall` either finishes or supplies a hub of degree at least
twelve, the same d − 3 consecutive positions, and an actual colouring
away from the hub. Repair of all such rows and supply for widely
separated components remain open.

#### No degree ceiling for a triangle-free component

In the same native spherical dual let S be one component of the
degree-five vertices. Assume at most five fives lie outside S and
**no triangle has all three corners in S**. The dual can have
arbitrarily many vertices of arbitrarily high degree, even just
outside S. Triangles of fives elsewhere are allowed.

[Geometric supply](../MettapediaFourColor/LocalPortSeamSupply.lean)
and [complete reconstruction](../MettapediaFourColor/StraightSeamCharge.lean)
give a colouring, hence also strict gain for a narrow state. No
colouring or minimal-counterexample assumption enters the hypotheses.
The argument can choose a second site instead of repairing the first
long row it encounters.

**Count the two sides together.** Work in half units, doubling the
outside weight above. An outside vertex z with two consecutive S
neighbours bracketed by gaps can pay the vertex on the other side of
their common edge. Use each such maximal pair once. Write d for the
degree of z, u for its outside degree and r for the number of runs.
The [payment](../MettapediaFourColor/LocalPortSeamLedger.lean)
is given in the table, using the first applicable line.

| Condition | Half units |
| --- | ---: |
| d = 6 | 0 |
| d ≤ 8 and u = r = 2 | 0 |
| d = 7, u = 3 and r = 2 | 1 |
| d = 9 and u = r = 2 | 1 |
| Otherwise | 2 |

Look at four consecutive fives on a rim. Across their middle edge
the opposite vertex sees a maximal pair. To check this, at each end
write down the five neighbours in order. The two vertices bracketing
the pair are outside S by triangle-freeness. Each shares another five
with its end of the pair. This is the [second row](../MettapediaFourColor/LocalPortSeamRows.lean)
that controls adjacent payments.

* Two successive zeros are impossible. If both senders have degree
  six, the five between them has only one high neighbour, with a five
  on either side of that neighbour. The short arc repair works.
  Otherwise a sender of degree seven or eight sees just two gaps.
  Beside its pair the finite gap repairs exclude a neighbour of
  degree six or seven. Two adjacent zero-paying eights each supply
  the two extra turns needed for the repair between eights.
* Within a run, zero followed by one forces a two next if there is
  a next payment. A one-paying nine cannot face the zero, by the
  same gap tests. A one-paying seven has two pairs and three gaps
  counted by vertex. There is a one-vertex gap on one side. It must
  be on the side away from the zero and have degree at least eight.
  A one-paying nine there would face a seven, again impossible.

Here is a [one-bit count](../MettapediaFourColor/LocalPortSeamPayment.lean).
Set a bit at every two and at every one without an immediately
preceding zero in the run. Elsewhere set it to zero. At each position
the indicator of two consecutive active positions, plus the new bit,
is at most the payment plus the previous bit. Sum cyclically. Thus
n positions pay at least n − 1 along a run and n around a full cycle.

**Balance the accounts.** At a touched vertex the amount to cover is
twice its outside weight plus its outgoing payments. If positive, the
[only possibilities](../MettapediaFourColor/LocalPortSeamBill.lean)
are as follows.

* Positive weight with no payment due. Degrees through eleven have
  the earlier row repairs. At degree d ≥ 12 with u from one to three,
  the run has length d − u. Its internal edges receive at least
  d − u − 4 half units, enough to cover 2(4 − u). A full circle
  receives at least d, enough for twelve.
* Two gaps, a maximal pair and d ≥ 9. The other run has length d − 4,
  so it brings in at least d − 8 half units. The bill is at most one
  at nine and at most two above nine.

Payments cancel or leave a surplus with their senders. Thus only
untouched fives could contribute the [six required units](../MettapediaFourColor/LocalPortSeamComp.lean).
There are at most five. One of the geometric repairs must apply.

The row, arc and gap repairs still use finite computer checks.
The five additional disks have boundary lengths ten through thirteen.
Each is read in its actual rotation, and a reflected disk reuses the
same proof. The opening comes from the connected component, then
the repair operates on that same exterior colouring. A triangle
within S can put a marked vertex across the middle edge and interrupt
the count. The theorem leaves that situation and the general problem
of separated components open.

### Three exchanges on a mixed fan

Let a hub have neighbours L, n pairs of consecutive degree-five
vertices, R and M, in this cyclic order. Here n can be any positive
integer. Erase the hub and the pairs. The exterior has these contacts.

```text
             A₀ -- X₁ -- A₁ -- X₂ -- A₂        ...        Aₙ
            /   \  / \   /  \   /  \  /                     \
           L --- u₁ - v₁ --- u₂ -- v₂          ...     vₙ -- R
            \                                                /
             --------------------- M -----------------------
```

The hub sees the lower row and M. Each pair sees its own side Xᵢ,
with uᵢ also seeing the preceding post Aᵢ₋₁ and vᵢ the following post Aᵢ.

**Law.** Start with any proper exterior colouring. Suppose all the posts
have the same colour, available at the hub against L, R and M. If X₁
differs from M, at most **three individual exchanges** suffice, followed
by a direct filling. Each exchange swaps two colours on one connected
component of the current exterior. The same vertex can appear at several
contacts. Each exchange and the final reconstruction use a single colour
there.

[The proof for all lengths](../MettapediaFourColor/LocalPortMixedFanChoose.lean)
starts with the [pair transfer](../MettapediaFourColor/LocalPortPairedLaw.lean).
It already fills the row if L and R differ or some side matches their
common colour. Otherwise name L and R 0, the posts 1, X₁ 2 and M 3.
All sides are now 2 or 3. If all are 2, the earlier one-exchange
[constant case](../MettapediaFourColor/LocalPortStrideEscape.lean)
applies. Let j be the first index with Xⱼ = 3.

1. If the 0–2 component of L misses X₁, switch it. Either the ends
   differ or both are 2 and X₁ matches them. Otherwise a 0–2 path
   from L to X₁ separates A₀ from the remaining 1–3 contacts.
   [Switch A₀](../MettapediaFourColor/LocalPortMixedFanCorner.lean)
   to 3, keeping every other contact fixed.
2. In the **new** field inspect the 0–3 component of Xⱼ. If it misses
   both ends, it also misses A₀ and M. [Switch it](../MettapediaFourColor/LocalPortMixedFanOpen.lean)
   to put 0 at Xⱼ. Repeat the first 0–2 connectivity test. A path
   permits returning A₀ to 1, leaving the match at Xⱼ. Without a path,
   switch X₁ to 0. Put 1 at the hub and 2,3 on the first pair.
   The remaining row starts with pin 3 and ends against 0 or 2.
3. Otherwise a 0–3 path joins Xⱼ to an end. The 1–2 component at
   X₁ contains every side and post from X₁ through Aⱼ₋₁. It cannot
   reach any later post. Switch it. The beginning of the exterior
   word is now `0 3 (1 2)^{j−1} 3 1`. The hub can use 1. Put 2,3
   on the first pair, then 0,3 before j and 0,2 at j. The rest starts
   with pin 2 against terminal 0. Equivalently, every u after the first
   can be 0 and every v can take whichever of 2 and 3 was absent at
   its original side.

**Why the switch stops.** Look at the disk of the single vacant
vertex uⱼ. Four positions in order are Aⱼ₋₁, Xⱼ, vⱼ, hub.
The path from Xⱼ can be continued to the hub through the terminal.
A path from Aⱼ₋₁ to a later post could be continued back along vacant
petals to vⱼ. These connections would cross. The [disk proof](../MettapediaFourColor/LocalPortMixedFanLater.lean)
uses auxiliary bits on vacant vertices solely to detect the crossing.
No exchange uses a vacant vertex. M has colour 3, so this 1–2 switch
also leaves M fixed. Without the hypothesis on M, a path to M on the
other side of the disk could interfere with the hub colour.

[Recognition](../MettapediaFourColor/LocalPortMixedFanGeometry.lean)
uses the actual rotation and the five-neighbour disks. The
[spherical consumer](../MettapediaFourColor/StraightMixedFan.lean)
produces a strict gain from the resulting full colouring. Supply of the
starting exterior with the stated post and side conditions is still
needed. The [Micromath comparison](../../../tools/fourcolor/micromath/embedded#the-first-different-side)
covers the explicit construction in step 3.

### The exact conflict on a wheel

Fix a proper exterior colouring and an ordered closed walk in it.
Join each site of a new inner ring to the endpoints of its corresponding
outer edge and to the new hub. For any proposed hub colour h, list at
each inner site the colours missing from h and its two outside neighbours.

Start anywhere the list has only one entry. Carry the forced colour
forward, deleting it from the next list. Stop a run when two choices
remain. The precise obstruction is a run that arrives at a singleton
asking for the colour forced immediately before it. It suffices to
inspect runs of at most one circuit, including the closing edge.

To see sufficiency, start at a singleton and keep all possible last
colours. Two possible predecessors allow the entire next list. Whenever
only one colour survives, it is either forced by the list alone or by
the preceding forced colour. Any failure, including failure to close,
therefore gives the indicated run. If no singleton exists, the presence
of h alternates on the outer walk. Unequal lists allow a start with a
colour absent at the preceding site and a greedy traversal. Equal lists
allow alternation.

[Forced runs](../MettapediaFourColor/LocalPortTrackPin.lean) ·
[Closing the ring](../MettapediaFourColor/LocalPortTrackCircle.lean) ·
[Two choices](../MettapediaFourColor/LocalPortTrackFree.lean) ·
[Equivalence for the attached graph](../MettapediaFourColor/LocalPortTrackWheel.lean)

This is exact for an unchanged exterior and a specified hub colour.
A conflict alone says nothing about reachability after exchanges.

### Splitting a widened cut

A line of patches can let the two sides choose their colours independently
even when an exchange sees **all** the old connections across the line.
The distinction comes from asking which complete colourings extend, and
which exchanges start at a *particular* extension.

#### Reconstructing the colours

Start with any simple graph, partition its vertices into two sets and
replace each edge crossing the cut by a path of three edges. Leave
all other edges in place. Select any family of triangles touched by the
cut. Each is now a heptagon. Inside each, add a seven-cycle with a hub.
Each new cycle vertex touches both ends of one outer edge in cyclic
order. Adjacent heptagons use **the same path** along their common edge.
See the [sites](../MettapediaFourColor/LocalPortWidenSites.lean) and
[edges](../MettapediaFourColor/LocalPortWidenCut.lean).

Delete the crossing edges of the original graph and properly four-colour
the two sides independently. Every such pair of assignments extends over
the widened cut, with every old colour unchanged. Conversely, restricting
any complete colouring gives just such a pair.

1. For different ends x,y, colour the path x,y,x,y. For equal ends x,x,
   use x,u,v,x for **any** two different colours u,v off x, once for
   this edge. At most one of the two paths around a heptagon has equal
   ends, since the base edge of the triangle still joins different
   colours.
2. In cyclic order the boundary with no conflict is A B C B C A C.
   With one conflict the repeated colour still occurs at three alternate
   positions. For example, if A=C, the word is C B C B C u v. Rotating
   or reversing gives the same condition for B=C. Thus for some h the
   boundary is of the form
   `h x₁ h x₂ h d e` with h,d,e distinct.
3. This works with any number of pairs. For the word
   `h x₁ h ... xₙ h d e` put h at the hub. Put e, the fourth colour,
   d in the last three inner positions along h,d,e,h. Start with left
   pin d. Each h,x,h needs a pair of different colours avoiding h,x.
   Pick two such colours. Order them so the first differs from the
   left pin and the second from e. If the first order fails, the
   reverse works because the two pins differ. The second colour becomes
   the next left pin. It differs from e all the way to the end.

Lean proves the [pair rule](../MettapediaFourColor/LocalPortWidenThread.lean),
[odd ring](../MettapediaFourColor/LocalPortWidenCap.lean) and
[attachment to an arbitrary exterior](../MettapediaFourColor/LocalPortWidenRotate.lean).
The [seam](../MettapediaFourColor/LocalPortWidenSeam.lean) allows both
sides of a path to use its colours, and
[the exact restriction theorem](../MettapediaFourColor/LocalPortWidenSplit.lean)
keeps the complete witnesses. For a finite graph and a finite family,
a nonempty cut gives [strict descent](../MettapediaFourColor/LocalPortWidenDrawing.lean)
in actual darts. A plane drawing of the widened graph restricts to
a drawing of the original graph minus the crossing edges. No
colouring theorem is needed. This is a reduction for graphs of the
specified form. Its occurrence in a general sphere is a separate question.

#### Which exchanges survive

Start instead from a proper colouring of the original graph, including
the crossing edges. Read the colours as pairs of bits and write + for XOR.
On the outer word A B C B C A C, take D=A+B+C and use
`D A D A B D B` on the inner row, starting between A and B, with C at
the hub. Every new edge reads an old edge difference. Moreover each old
edge has an odd path reading that same difference at every step.
These properties [compose](../MettapediaFourColor/LocalPortWidenPaths.lean)
and the [triangle formula](../MettapediaFourColor/LocalPortWidenPanel.lean)
works on both bits at once.

Fix one binary projection. Components along edges keeping that bit
correspond exactly on the old sites. Every old path lifts.
For the converse, mark one old component by 1 and everything else by 0.
Lift that indicator by the same linear formula. It is constant along any
new edge keeping the fixed bit, since that edge reads both differences
from a single old edge. Two different old components therefore stay
separate. A second bit that changes on each edge keeping the first
bit is called a mate. Every new mate restricts to an old one since
an odd number of changes gives different values at the two ends.
See [connectivity](../MettapediaFourColor/LocalPortWidenComponents.lean)
and [complete mate recovery](../MettapediaFourColor/LocalPortWidenFreedom.lean).

Every old sequence lifts with the same number of phases. From this
particular lift **all one-phase outcomes on old sites** are exactly the
old ones, with their original colour names and joint constraints.
See [phase transport](../MettapediaFourColor/LocalPortWidenColour.lean).
For a projection admitting a mate, all new mates are determined by
their old values exactly when each component meets an old site.

Already at the second phase, a hidden choice matters. For a triangle
with old colours 0,1,2 isolate corner 2 by the cut. In the following
[Lean example](../MettapediaFourColor/LocalPortWidenEscape.lean)
the original corners are outer positions 0,1,4, counted from zero.

```text
                  outer     inner     hub
lift              0121202   3030131    2
add 1             0120212   3031031    2
then add 2        2120210   3031031    2
```

The first exchange is invisible at all old sites. The second makes
the two ends of an original edge agree. All three rows are proper
on the widened graph. Thus iterating the one-phase observation while
forgetting the intermediate field would lose legal choices.

#### A return around two erased pentagons

The [six-label rule](#the-six-label-rule) below rules out returning
to the original internal edge differences on one particular six-step
tour. Could repeating that tour always force further progress?
[Two explicit spheres](../../../tools/fourcolor/micromath/embedded/double_return.py)
show the limit of such an argument. Six steps change the interior.
Twelve steps return exactly to the start, using all the indicated path
pairings twice. A different first component fills the two vacancies.

The geometric examples and the two finite
[Micromath ring proofs](../../../tools/fourcolor/micromath/embedded#two-pins-on-an-odd-ring)
can be replayed separately. Returning along one schedule does not
establish that a whole class is trapped.

### Why a trapped rim must have different interiors

Erase two adjacent degree-five vertices in the spherical domain below.
Number the boundary sites from 0 to 5. The first centre needs a colour
missing on 0123, the second one a **different** colour missing on 3450.
Allow exchanges on whole connected two-colour components of the exterior.
Call a reachable class trapped if no member admits this joint choice.

**A trapped class induces at least 216 distinct exterior edge labellings.**
An edge label is the XOR of its two endpoint colours. In particular,
changing colours at the two erased vertices contributes nothing to the
count. The [native result](../MettapediaFourColor/StraightBinaryGain.lean)
applies at every adjacent pair of fives. From any proper exterior it gives
a route to a restored colouring or the lower bound together with two
different edge labellings on the same named rim. A smaller class gives
strict improvement of the signed matching. There is no upper bound of
215 in the argument.

#### Walking between binary labels

Write a colour as two bits. The two bits and their XOR are the three
projections. Call two binary vertex labels compatible if, between them,
they distinguish the ends of every edge. Two such labels give **one
proper colouring on the whole exterior**. Any two projections of a
proper colouring are compatible.

A round chooses a nonzero colour difference a and adds a to any union
of components of the edges with difference a. This preserves the bit
with kernel {0,a}. Conversely two proper colourings with this same bit
can be joined in one round. The change is either zero or a at each
vertex, and must agree at the ends of every a-edge. On finite graphs
each round is a sequence of individual exchanges.

This gives an [exact distance rule](../MettapediaFourColor/LocalPortBinaryLift.lean).
For k at least three, reaching a prescribed colouring in at most k rounds
is equivalent to a list of k binary labels, neighbours compatible,
beginning with a projection of the start and ending with a projection
of the target. For necessity, read off the preserved projections.
Consecutive equal projections can be collapsed, and between compatible
X and Y we can always insert X+Y. Conversely assign distinct directions
to consecutive positions, respecting the prescribed endpoint directions.
Three available directions suffice. Each consecutive pair then specifies
the entire intermediate colouring.

For [three rounds](../MettapediaFourColor/LocalPortBinaryOverlap.lean)
choose one old and one new edge label. The middle bit has to separate
every edge with the chosen old label and every edge with the chosen
new label. Thus one of nine unions of edge sets must be bipartite.
An odd closed walk in each union rules out all three-round routes to
that target. With no limit on rounds, [connectivity of the binary
labels](../MettapediaFourColor/LocalPortBinaryDistance.lean) is exactly
Kempe reachability.

#### A forced return

Use the following seven binary rim words. Each letter in the argument
stands for a label on **all vertices** with that restriction.

~~~text
W  010001     V  011011     U  001010    (W + V)
A  010101     B  010010     C  000101     D  010011
~~~

Suppose a class is trapped. It contains a field with rim ABCABC by
the [frequency argument](../MettapediaFourColor/LocalPortExchangeStagger.lean).
Here A,B,C in ABCABC are names of three distinct colours. Two projections
of this field have words V,B. We can now use the following small
[transition table](../MettapediaFourColor/LocalPortBinaryRows.lean).
A row starts with compatible labels P,X, keeps X, and produces Y
compatible with X in the same class. The last column gives the new
word for each possible partner of the indicated gap.

| P | X | Gap after | Partner gap and new word |
|---|---|---:|---|
| W | V | 0 | 2 gives B, 5 gives A |
| V | A | 0 | 5 gives W, 1 requires the next row |
| V | A | 2 | 3 gives U, 1 is already used in the preceding case |
| A | W | 0 | 5 gives V |
| A | U | 1 | 4 gives V |
| V | B | 0 | 4 gives C |
| B | C | 2 | 3 gives D |
| C | D | 0 | 1 gives A |
| D | A | 4 | 3 gives W |

To check a row, mark a gap where X changes. Its partner has the
opposite transition. The two constant sides of the interface give
paths, so [the cut between them](../MettapediaFourColor/LocalPortTrailPaths.lean)
allows us to toggle P strictly after the smaller gap through the larger
one while keeping X. Call the result T. Reject a partner if X,T fill
the centres. Read the indicated word from T or X+T. For example, on
the first row the possible partners are 2 and 5. Toggling W at 1,2
gives 001001, which added to V gives B. Toggling at 1 through 5
gives 001110, which added to V gives A. The same gap cannot have two
partners, by [uniqueness](../MettapediaFourColor/LocalPortTrailPair.lean).

The last four rows take V,B to W, then the fourth gives V again.
Thus some W,V occur together, with rim ABCACB. Starting there, the
table forces one of three walks.

~~~text
W V A W'
W V A U'
W V B C D A W'
~~~

In each case add a last V' by the fourth or fifth row. In the U'
case put W' = U'+V'. We have returned to the exact named rim.
Why must an exterior edge have changed?

* On any triangle a binary label from a compatible pair leaves
  precisely one side uncut. Consecutive labels leave different sides
  uncut. If three labels are pairwise compatible, every side must be
  uncut once. But W,V,A all change across gap 0, and U,V,A all
  change across gap 3. Each gap lies on a triangle. Thus A cannot fit
  the original W in the first case or the original U in the second.
* For the last walk, suppose A could fit the original W. We would
  have a circuit of six compatible consecutive labels. The following
  parity rule forbids it.

#### The six-label rule

On one triangle, represent each of the six labels by the two differences
along its first two sides. This gives a cyclic sequence of six nonzero
two-bit values, adjacent values distinct. Form three sums by pairing
opposite positions. **Two of the sums agree.** If an opposite pair
agrees, the other four positions avoid that value. All sums are then
zero or that value. Otherwise every even position differs from every
odd position. One parity is monochromatic and the other uses at most
two values.

On vertices, form the three opposite sums L,M,N and label each vertex
by (L+M,M+N). The preceding observation says that the first coordinate,
the second, or their sum is constant on each triangle. So at most two
labels occur there. Mark an edge when its first bit changes and the
endpoint with first bit zero has second bit one. Each triangle has
zero or two marks. Interior edges occur twice, hence the rim has
even parity. Yet W,V,B,C,D,A give

~~~text
00  10  11  11  01  01
~~~

with just one mark, between sites 3 and 4. This proves the
[parity obstruction](../MettapediaFourColor/LocalPortBinaryOpposite.lean).
If the original and returning edge labellings were identical then
compatibility with the returning W' or U' would imply compatibility
with the original. Each walk contradicts that conclusion.
[The return theorem](../MettapediaFourColor/LocalPortBinaryReturn.lean)
retains the two actual witnesses.

#### Counting and scope

The frequency equations give the ABCACB equality pattern one eighteenth
of the class. The two assignments just obtained each have six distinct
permutations of the three edge labels. They remain disjoint because
the named rim already fixes two different edge labels. Every edge
assignment has exactly the same number of lifts, one shift per connected
component, since all componentwise translations are reachable.
[Cancel that factor](../MettapediaFourColor/LocalPortBinaryEdge.lean)
and the [lower bound](../MettapediaFourColor/LocalPortBinaryCopies.lean)
is 2 times 6 times 18.

This excludes the [108-state boundary model](../../../tools/fourcolor/classical/check_p2_joint_cube.py)
as a full list of the edge assignments of a trapped exterior. Its
abstract switches can still describe a quotient that identifies
different interiors. A forced change alone supplies no decreasing
measure. The [28-vertex disk](../../../tools/fourcolor/micromath/embedded#six-labels-around-a-disk)
admits the short circuit W,V,A twice in succession, returning to the
original labels. That example has successful repairs. The general
question of escape remains open.

The local parity proof and the small transition table can be checked
by hand. The inherited frequency and geometric supply arguments still
include finite machine checks. The new results leave the classical
catalogue and its independent certificate count unchanged.

### Reading the whole exterior at once

The [six-step obstruction](#why-a-trapped-rim-must-have-different-interiors)
needs at least two different interiors for a certain rim. Can there
be exactly two? An additional finite check below rules this out for a
triangulated disk. The useful general fact behind the check is that
the different colourings have to describe **the same triangle** by
each rim edge.

#### Sectors and hidden switches

Keep one binary coordinate X. Call the connected components of the
edges on which X is constant its sectors. A second coordinate Y is
allowed when it separates both ends of every edge within a sector.
It therefore gives a proper four-colouring together with X.
Any other allowed coordinate Z differs from Y by a constant bit on
each sector. Every choice of those bits works. In particular

```text
u and v are in the same sector
    iff   Y(u) + Z(u) = Y(v) + Z(v) for every allowed Z.
```

All additions are modulo two. For the reverse implication, change Y
on just the sector of u. This [equivalence](../MettapediaFourColor/LocalPortBinarySector.lean)
holds on arbitrary graphs. At a vertex t connected to the rim in the
full exterior there are two possibilities.

* Its sector meets the rim. **One** rim site gives the right value of
  X and of every difference Y + Z at t.
* Its sector misses the rim. Flip Y on it. This preserves the rim yet
  changes an actual edge difference along a path from t to the rim.
  This is a [reachable second interior](../MettapediaFourColor/LocalPortBinaryCorner.lean).

Choosing k separate hidden sectors in the rim component gives
[2ᵏ distinct edge assignments](../MettapediaFourColor/LocalPortBinaryHidden.lean)
on the very same rim. In particular, if X,Y give the named west,
hinge rim ABCACB, a trapped class has at least **108 times 2ᵏ** edge
assignments. The [spherical consumer](../MettapediaFourColor/StraightSectorGain.lean)
produces a strict gain below that threshold. Isolated erased sites
cannot be used to increase k.

There is an alternative description of the same choices on a disk.
An edge across which X changes joins two different sectors. Group all
edges joining the same **unordered** pair of sectors. Call each group
a track. We can toggle the difference of Y on an arbitrary set of
tracks, all at once. Indeed each triangle meets a given track on zero
or two edges, so the bit marking the selected edges integrates to a
vertex bit. Add this bit to Y. Conversely any change from Y to Z
must act uniformly on each track by the preceding constant-difference
argument. [Triangle consistency](../MettapediaFourColor/LocalPortBinaryRail.lean)
and [the track law](../MettapediaFourColor/LocalPortBinaryChannels.lean)
give both directions and reconstruct the actual component exchanges.

Every track meets the rim in [zero or two edges](../MettapediaFourColor/LocalPortBinaryGaps.lean).
The partner of a crossed rim edge has paths back to it through both
sectors in reverse order. A third edge between the same sectors would
violate uniqueness of the partner. These partners are noncrossing.
A track missing the rim gives an invisible change. If every track
meets the rim, all the edge differences of Y are determined by its
rim and X.

#### How the two-copy test works

We consider a finite triangulated disk with its six sites in perimeter
order and a nonempty Kempe class of proper four-colourings, none of
which fills the two adjacent centres. Erased isolated vertices have
no edge coordinates. A field in this test is an edge assignment up
to a common permutation of the three nonzero differences. All such
permutations are available by exchanges. At least two distinct edge
names occur on the rim, since an alternating two-colour rim fills.
Hence each field contributes exactly six edge assignments.

The [frequency theorem](../MettapediaFourColor/LocalPortChamberCross.lean)
and equal translation multiplicities give 18m fields for a positive
integer m. Name each rim difference in order of first appearance,
starting with 0. Here the edge ending at site 0 comes first. The list
of words is

```text
 0  000101      4  001111      8  010122      12  012102
 1  000110      5  001221      9  011022      13  012120
 2  001001      6  010001     10  011202      14  012201
 3  001010      7  010111     11  012012      15  012210
```

Each word has m fields except 2 and 12, which have 2m. Equivalently,
take the sixteen allowed corner patterns in the frequency theorem,
difference them and rename. The ABCACB pattern is one of the ordinary
words. Lean proves m is at least two.

For the next test assume m = 2. A field gives an unordered triple of
binary coordinates X,Y,X+Y, normalized to be zero at site 0. When a
coordinate X occurs in several fields, collect them together. If X has
r tracks meeting the rim, choose one of those tracks as a reference.
Choose which of the other two coordinates to call Y by fixing its
difference on the reference track. This orients the two possibilities
consistently. Split the collection further by the differences of Y on
all the hidden tracks. We call each resulting group a **slot**. A slot
contains exactly 2^(r−1) fields, one per choice on the remaining rim
tracks. The list of rim words in a slot is determined by the noncrossing
pairing and by whether the two differences on each pair are equal.
Changing one pair exchanges the two names complementary to X at both
ends. All choices stay in the class.

The [replay](../../../tools/fourcolor/classical/check_p2_two_sheets.py)
generates the possible slots by this rule. A row is one field, with
its three slots. For clarity, here is the indexing argument allowing
the rows to be named without trying all permutations.

* The four-row slots touch words 0,1,2,3 or 2,4,6,7. Start by numbering
  the two occurrences of 0. Use its four-row slots to number 1,3 and
  the first two copies of 2. Follow the two-row slots from 1 to 5 to 4.
  The four-row slots of 4 now number 6,7 and the other copies of 2.
* Continue along 7–8–9–10, 9–11, 3–13–15 and 6–14. The slots at 14 and
  10 number disjoint pairs of copies of 12. This just chooses names
  on a tree. The links 0–10, 11–15 and 14–15 still have both possible
  permutations. Try every bijection from the four copies of 12 to the
  two copies each of 8 and 13 on the remaining shared coordinate.
* Try every partial pairing between 5 and 11. Pair the unused copies
  of 5 with 2 and of 11 with 12, then pair the unused copies of 2
  and 12. The one-row slots have no further choices. This gives
  8 × 24 × (288 + 384 + 48) = 138,240 diagrams. Distinct slots may
  still denote the same actual coordinate.

#### Two tests for a disk

The type of a physical edge is the set of slots unchanged across it.
By [the triangle law](../MettapediaFourColor/LocalPortBinaryDeck.lean),
each triangle partitions the slots into three sets by their unchanged
side, with every row meeting all three. At a rim edge the other two
sides must therefore split the remaining pairs of that row consistently.
We also apply the six-step parity test to simple cycles of slots sharing
successive rows.

For a three-track slot there is one more restriction on the side
partitions. At an edge crossed by X, read the difference of one chosen
companion in each row through X. The resulting bits, up to simultaneous
complement, must be the reading at a crossed rim edge. On an open track
this follows by following that track. On a hidden track, use the reference
rim edge since the hidden differences are fixed in the slot. Changing the
choice of companion in a row complements the same entry in both readings.
The [triangle generator](../../../tools/fourcolor/classical/make_p2_faces.cpp)
uses exactly these restrictions.

1. Give each side type a formal binary vector. Impose that the three
   vectors around any allowed triangle sum to zero. Then the rim vectors
   must sum to zero in this quotient. This is [integration coordinate by
   coordinate](../MettapediaFourColor/LocalPortBinaryLinear.lean).
2. Keep the **order** as well. If the rim vectors are d₀,…,d₅, form
   the sum of dᵢ ⊗ dⱼ over i < j. Append the six side incidences
   modulo two. This combined vector must lie in the span of
   * each allowed triangle's first two side vectors tensored in
     order, with the three side incidences appended, and
   * each side vector tensored with itself, with no incidences.

To check the second claim, take any linear functional vanishing on
these generators. It gives a bilinear form B with B(d,d) = 0 on each
side type and a fee for every type. For two successive triangle
vectors a,b, the value B(a,b) is the sum of the three fees. This
is independent of order because a+b is also a side vector. Integrate
the edge vectors to vertex potentials. On an edge of increment d with
starting potential u, charge B(u,d) plus its fee. Reversing the edge
preserves the charge and each triangle sums to zero, so the rim
charge is zero. Start at potential zero to recover the stated tensor
test. [Lean proves this charge identity](../MettapediaFourColor/LocalPortBinaryArea.lean).
Finite binary elimination tests span membership.

#### Outcome and scope

| Necessary condition | Diagrams remaining |
|---|---:|
| All incidence identifications up to the tree naming | 138,240 |
| Both other sides can be split at every port | 15,064 |
| Six-step parity | 7,152 |
| Vector sum | 630 |
| Ordered area and side counts | 8 |
| One possible triangle at each port, including the hidden case | 0 |

For each of the eight diagrams try identifying any two slots of the same
signed pairing. Keep only the triangles whose three sides respect this
identification. Every such attempt already fails the vector sum. Thus
no hidden track can occur. Every sector in the disk meets the rim,
since otherwise it gives a second interior at fixed X.

Now take the third vertex of the triangle on a given port. Its entire
vector of bits follows from the port endpoint and a proposed incident
side type. For each X, some **one** rim site must reproduce X and all
its companions up to a common bit, by the sector law. At least two
ports have no such triangle in every diagram. The missing port sets are
{0,1}, {3,4}, {0,1,2,5} and {2,3,4,5}, each twice. The replay compares
two triangle generators on these eight diagrams. A six-triangle wheel
passes both vector tests. Dropping a triangle breaks the sum and
interchanging two consecutive rim edges preserves the sum but breaks
the area test.

Run from the repository root with Python 3.10 or later and a C++17
compiler.

```sh
python3 tools/fourcolor/classical/check_p2_two_sheets.py
```

**Status.** The program excludes m = 2 for the disk model above.
For the spherical application the [rectangle proof](#four-fields-force-a-contradiction)
now gives a stronger bound in Lean, independently of this program.
A small support for the rim words can coexist with many interiors.

### Counting the ways a vacancy can stay locked

Delete the five edges at a vertex x of degree five. Call a field
*locked* if no sequence of whole two-colour component exchanges
on this graph can produce a colouring of the original sphere.
Include the isolated vertex x in the exchanges. Let S be any set
of locked fields closed under the exchanges. The argument works
with the spherical triangulation hypotheses in
[the counting law](../MettapediaFourColor/LocalPortTallyBudget.lean).

Here is a test that uses **all possible lengths** of a sequence.
Fix a colour at x and a named cyclic word A B A C D at its five
neighbours. The number of fields in S with these data is a multiple
of four, the same for every such word and starting position.
There are five positions, 24 ways to name A,B,C,D and four choices
at x. Consequently 1,920 divides the size of S.

**Why should a factor of four appear?** Count what the boundary
cannot see. For each unordered pair AB of colours take the graph
on just those colours, omitting x. Write v, e for its vertex and
edge counts, m for its components meeting the rim and h for the
remaining, hidden components. A useful inequality is

    h(CD) ≤ e(AB) − v(AB) + m(AB) + h(AB).

On the right is the dimension of the binary cycle space of AB.
Give each hidden CD component an independent bit. Give zero to
x and to the CD components meeting the rim. Mark an AB edge if
the opposite tips of its two triangles have different bits.
The marks have even degree at every vertex. Walking around its
link, the changes are exactly the marks, because consecutive
CD neighbours have the same bit. Neighbours next to x on the
link carry zero whenever they belong to CD.

This [linear map is injective](../MettapediaFourColor/LocalPortTallyCycle.lean).
With no marks the bits around each AB vertex all agree where
defined. Extend that bit to the vertex. Adjacent AB vertices
agree through a common triangle tip. The bits then agree throughout
the sphere, and x has bit zero.

Sum the inequality over all six pairs. The hidden counts cancel.
For n vertices besides x there are 3n vertex appearances and
3n − 8 edges. Thus the six exposed counts m sum to at least eight.
Every locked rim uses all four colours, hence reads A B A C D
after naming and rotating. Any two singleton colours must be
connected in their two-colour graph, since otherwise switching
one away frees the missing colour. Adjacency now gives the bounds

    pair    AB  AC  AD  BC  BD  CD
    m ≤      1   2   2   1   1   1.

The sum is eight. [All bounds are equalities](../MettapediaFourColor/LocalPortTallyBudget.lean).

**A sign that rotates.** For each colour sum its vertex degrees
in the punctured graph, add n+1 and take parity. Let H be the
total number of hidden components over all pairs. The sign of
A and B is H modulo two, and C and D have the opposite sign.
For example, summing the three equalities involving A gives
its degree sum as n + 2|A| − 5 + H − 2(h(AB)+h(AC)+h(AD)).
The corresponding constants for B,C,D are −3,−4,−4.

The two A sites lie in different AC components. Switching the
one through the first A changes A B A C D to C B A C D.
Read the latter as C D C B A from its fourth site. B keeps
its degree sum but moves from the middle to the side. The sign
of the repeated colour therefore flips. [Five such turns](../MettapediaFourColor/LocalPortTallyEqual.lean)
return to the original starting position with opposite sign.
The switches are reversible. Relabelling the colours and resetting
the isolated site let us compare any two names for the same row.
There are equally many fields of each sign.

For odd H the number of fields in a fixed row is even. To see it,
count pairs of a field and one of its hidden components. Switching
on that component gives a fixed-point-free involution on the pairs.
It preserves the component, rim and sign, since the two untouched
colours keep their degree sums. Each odd field contributes an odd
number of pairs. This gives the second factor of two and proves
[the divisibility statement](../MettapediaFourColor/LocalPortTallyMultiple.lean).

**Two neighbouring vacancies.** The contact count below now has
scale k divisible by 96, since 20k must be divisible by 1,920.
For a fixed two-hole exterior, 144k counts all named assignments.
Each edge record has exactly 64 of these, from four translations
of the connected exterior and two independent unused labels.
So 216 must divide the number of edge records in a trapped class.
[The spherical consumer](../MettapediaFourColor/StraightTallyGain.lean)
applies this test at five disjoint contacts or gives strict gain.
The one-hole argument uses no enumeration of possible connections.
The two-hole scale still uses the six-site frequency calculation.
Divisibility alone leaves open a class satisfying all the tests.

### Four fields force a contradiction

For two adjacent degree-five vertices x,y in a sphere with the
geometry of [the contact theorem](../MettapediaFourColor/LocalPortDuplexBound.lean),
**every trapped class has at least 432 edge assignments**, and its
size in edge assignments is divisible by 216. Here is why the
first possible multiple, 216, cannot occur. This part replaces
the search over 138,240 diagrams. The input frequencies still
use the earlier finite six-site calculation.

Label the exterior in order 0,1,2,3,4,5. The neighbours of x are
0,1,2,3,y. Those of y are 3,4,5,0,x. A field names all vertices,
including x and y even while isolated. Write the four colours as
A,B,C,D. Two fields are on the same AB **line** if at each vertex
they agree or exchange A with B or C with D. Equivalently they
agree on the bit separating AB from CD. The other two directions
are AC and AD. Sharing any two bits determines the entire field.

Assume 216. This gives 13,824 fields. Restoring either centre gives
1,920 fields, by the two-hole count. Each five-site word, with the
isolated label fixed, therefore has four completions, **two of each
sign**. With both centres isolated but their labels fixed, we need
only these consequences of the six-site frequencies.

| Six-site word, in order | Number of completions used |
|---|---:|
| A B A C B C | at least 2 |
| A B C D B C | at most 4 |
| A B C D A D | 0 |

All names may be permuted. The [conversion](../MettapediaFourColor/LocalPortDuplexSupply.lean)
counts the 24 permutations and 16 choices at the two isolated sites.

**1. Read the sign.** A hidden component can be switched, preserving
its rim and sign. There is only one possible companion of the same
sign. Two distinct components would give different companions, since
a changed vertex and its two colours identify the component.
Thus an even field has no hidden components and an odd field has one.
For an odd row A B A C D this component has to be AB or CD.
Indeed turning on AC gives an even field and leaves both the AC and
BD graphs unchanged as vertex sets with their induced edges. Turning
the other way handles AD and BC. Call AB the gap direction.

**2. Compare the holes.** Set x = y = D. The word A B A C B C
allows either centre to be restored. With only x vacant the row
is A B A C D. If odd, the hidden switch must be in direction AB.
It fixes positions 0 through 3 and y. It also fixes 5, since C
cannot become the adjacent D. At 4 the change B to A would allow
a full colouring with x = D and y = B. So the switch fixes the
entire six-site word. Now read it with only y vacant. The row
C B C A D has gap CB. A nontrivial AB change fixing this row
requires a hidden AB or CD component, which step 1 prohibits.
Hence [the seed is even](../MettapediaFourColor/LocalPortDuplexEven.lean).

**3. Keep the two fields together.** Turning A with D at site 2
gives A B D C B C. Turning C with A at site 0, starting with
C B C A B A, gives A B C A B C, since site 5 goes with site 0.
Each move is reversible. Each pair of outputs exhausts its odd
slice. The partners differ in the gap direction, respectively
AB and AD.

Use planar separation at the turn between sites 3 and 4.
One may switch the indicated block at 3 or the indicated block
at 4, while preserving all other rim labels. To see the choices,
trace a separator from that turn to another change of bit.
On one side of it switch only the components with the bit at
the chosen block. The bit sequences, up to complement, are
001101 and 011011. In the first row the other turn is at 1,4 or 5,
in the second at 0,2 or 5. This gives the following short check.

| Source | Direction | Block ending at 3 | Block starting at 4 |
|---|---|---|---|
| A B D C B C | AB | 2,3 | 4 |
| A B C A B C | AD | 3 | 4,5 |

The first alternative in each row gives A B C D B C.
The other alternative in the first row gives the forbidden word
after renaming. In the second row it gives A B C A C B. This
retains the first four sites, y = D and the gap bit. Thus it
preserves the two gap component graphs and the sign. It would
give a third odd completion, which is impossible.

Each successful switch carries **both** fields to the target.
It uses one common selection of actual components, because both
fields have the same bit on the entire exterior. The two outputs
are still distinct. See [the transport](../MettapediaFourColor/LocalPortDuplexTranslate.lean)
and [its two applications](../MettapediaFourColor/LocalPortDuplexArrive.lean).

**4. Force a rectangle.** The first row supplies an AB pair at
A B C D B C. Reflect the disk by sending i to 3−i modulo six and
rename the colours. This supplies another AB pair, now coming
from B A C D B C. Reset the isolated names to D. These pairs
occupy different lines. Otherwise their source fields share the
AB bit. Taking the AB sites from the reflected field and the CD
sites from the original one gives B A D C B C, again forbidden.
This mixing is legal because it interchanges whole components
with just one value of the shared bit.

The target has room for only four fields. Every field therefore
has a distinct AB partner. Reading from the other end by adding
three to the indices gives an AC partner to every field too.
The second row of the table supplies an AD pair p,q. Its other
two companions r,s must complete the rectangle, since distinct
fields cannot share two directions.

    p ─── AB ─── r
    │ ╲          │
    AC  AD       AC
    │     ╲      │
    s ─── AB ─── q

At each vertex either p and q agree, forcing all four to agree,
or they differ, forcing four distinct colours. No edge can join
the two kinds of vertices. The common colour at one end would
match one of the four colours at the other. The rim agrees.
Connectedness forces agreement everywhere, contradicting p ≠ q.
[This last argument](../MettapediaFourColor/LocalPortDuplexRectangle.lean)
does not need planarity.

[The spherical theorem](../MettapediaFourColor/StraightDuplexGain.lean)
turns any smaller class into strict gain. In the absence of gain
it gives the 432 bound for every start at each of five disjoint
contacts under the stated hypotheses. It also raises the minimum
moving-vacancy scale k to 192. The proof leaves the larger classes
open. With more fields per sign, an additional interior change can
be compatible with the same boundary.

### Alternating five turns at two pentagons

Here is an escape that does not require guessing how a colouring
will change far from the opening.

In a simple spherical triangulation with facial triangles, suppose
x and y are adjacent vertices of degree five. Start with a colouring
proper except at xy. Write K for their common colour. Suppose some
vertex h has the following **cyclic** neighbourhood.

```
                   x --- y
                  / \   / \
                 m--- h ---j
                  \ /   \ /
                   l --- k
```

**If neither k nor l has colour K, we can finish.** There is a
sequence of ordinary two-colour component switches with x and y
isolated, followed by a proper colouring of the whole graph. The
[Lean proof](../MettapediaFourColor/LocalPortBlinkOuter.lean)
also works if the six neighbours are given directly in a rotation
with the stated disk separation property. The starting field is
essential. A drawing of this neighbourhood supplies the geometry
alone.

#### What five turns do

Isolate x. If all four colours occur around it, read the rim
as A B A C D, with the repeated colour at positions zero and two.
If the two A sites belong to one AC component, a BD path between
B and D would cross it. Switch the BD component at B and put B
at x. Otherwise switch the AC component at the first A. It misses
the second A and therefore also C, its neighbour. Read the new
rim starting three places later. It is C D C B A. This is
[one actual component move](../MettapediaFourColor/LocalPortBlinkSwitch.lean).

A tip is a third vertex of a triangle on a rim edge, other than
x. Name its two possible colours in order.

```
rim edge       AB    BA    AC    CD    DA
first choice    C     D     B     A     B
second choice   D     C     D     B     C
```

Each turn **reverses the choice at every tip**. Here is the full
check. In the new names (C,D,B,A), the old edge i is now at i+2,
modulo five. The two rows, read back at the old positions, are

```
first choice    D     C     D     B     A
second choice   A     D     B     A     B
```

The membership of a site in colour B and in colour D is unchanged.
In each column one of these two colours has moved to the other
row. That forces the row of either choice to reverse, including
at the edges whose tips change colour.

After five turns the starting position has returned. Restore
the four names and reset the isolated centre. The whole rim
agrees with its input and every tip has [the opposite available
colour](../MettapediaFourColor/LocalPortBlinkBeats.lean).
The five turns are counted separately from the relabelling and
the isolated reset. Both of these also decompose into ordinary
switches. The output determines the input. Its rim gives the
starting position, the four names and hence the renaming to undo.
Every component switch is reversible because the component is
unchanged as a set. This proves [injectivity on complete
fields](../MettapediaFourColor/LocalPortBlinkLap.lean).

#### Why changing ends must finish

At x the site l is a tip on hm. At y the site k is a tip on hj.
The two ends of either rim edge avoid K. Thus five turns at x
restore the faulty edge and toggle whether l has colour K. The
same holds at y for k.

1. Begin with neither marked. Complete five turns at x or finish
   there. The completed circuit puts K at l, so k cannot have it.
2. Complete five turns at y or finish there. Now k has K and l
   does not. Repeat from x.

Every complete double circuit ends with k marked. The initial
field has no predecessor, and no field has two predecessors.
A repeated field would force a repetition all the way back to
the initial field. There are finitely many fields, hence a finish.
This argument gives no size-independent bound on their number.

The [schedule theorem](../MettapediaFourColor/LocalPortBlinkEscape.lean)
allows any finish with at most five switches at the active end
before completing another circuit. The number of double circuits
is strictly less than the number of fields in the same exterior
class with just the fault xy and l unmarked. Removing the edges
at the other centre can split a component. Switching all its
parts realizes exactly the same change on the common exterior.

#### What a lock would force

More generally use all tips at x on rim edges avoiding y, and
all tips at y on rim edges avoiding x. In any closed class that
cannot finish, each tip has colour K on exactly half of the
fields faulty only at xy. The five-turn map at its own centre
pairs the two counts. Adjacent tips cannot both have K. Therefore
[exactly one has K](../MettapediaFourColor/LocalPortBlinkFair.lean)
in **every** such field.

Suppose two adjacent tips have colours K and L. For each of the
two remaining colours C, the KC component through the first tip
must contain **both x and y**. If it contains only one, switching
it repairs the fault. If it contains neither, switching it leaves
two unmarked adjacent tips. This proves the
[path test](../MettapediaFourColor/LocalPortBlinkOuter.lean)
using actual components, with all demands on the same field.
The zero-difference edge xy cannot be traversed by these paths.

The [spherical application](../MettapediaFourColor/StraightBlinkGain.lean)
transports the repair to strict gain. Absent gain, the path test
must pass on every defective colouring at each of the five
disjoint supplied contacts. The contacts need not have common
hexagonal neighbours. Even when they do, one still needs to
produce a field violating the test, or a further escape law.

[The executable example](../../../tools/fourcolor/micromath/embedded/blink.py)
uses the 92-vertex sphere below with a different starting field.
It takes five turns at 0, restores the names, takes two turns at
1 and makes a final switch. These are counts at the active end.
The program also verifies how each of these switches splits with
both centres isolated. This illustrates the local moves without
testing for a shorter finish. On the original rotating fields at
lengths 0, 1 and 4, twelve phases can put the sole fault on 0–1 by
choosing the name at 0. Six pass the path test and six fail it.
In phase 2 the component missed at site 9 is a singleton. These
are program checks. Run `python3 -B tools/fourcolor/micromath/embedded/blink.py`
from the repository root.

### Twenty turns around one vacancy

A switch changes both colours on **one whole connected component**
of the graph they induce. Call a turn a switch that changes exactly
one of the five neighbours of a vacancy. It may change arbitrarily
many sites farther away.

For every n ≥ 0 there is a triangulation on 92 + 30n vertices and a
proper colouring away from vertex 0 with these properties.

* After any number of turns in either direction, all four colours
  still occur on the rim. Even one further switch, now without any
  restriction, leaves all four colours there.
* From the same start, two singleton switches suffice. Change site
  9 from 1 to 3, then site 2 from 2 to 1. Put 2 at vertex 0.

The first useful move can be invisible from the hole. In this example
the two-move route is shortest. The statement concerns one initial
colouring in each graph. It gives no permanently locked class.

```text
        0 2 0 1 3    start
        0 2 0 1 3    after changing site 9 outside the rim
        0 1 0 1 3    after changing site 2 on the rim
            2        available at the centre
```

**Draw the graphs.** Surround 0 with the 5-cycle on 1 through 5.
Draw a 10-cycle next and then 5 + 2n cycles of length 15. Number
each ring consecutively in the same orientation. Join a final pole
to every vertex of the last ring. The following instructions connect
successive rings, one line per annulus. Repeat each line around all
five sectors before moving to the next annulus.

```text
  2
  2 1
  2 0 1
  1 1 1
  2 1 0   ┐
  1 1 1   ┘ use this pair n + 1 times
```

Start the outer pointer at the last site of the new ring. At each
inner site join it to the current outer site and advance the indicated
number of places, joining it to each new site in turn. Consecutive
inner sites share the intervening outer site. Each advance gives one
triangle and each inner edge gives another. The pointer makes exactly
one circuit. Finally replace diagonal 1–6 by 7–15 in the quadrilateral
with those diagonals. In particular 0 and 1 are adjacent fives.

The numbers of vertices of degrees 5, 6, 7 and 15 are respectively
38 + 10n, 36 + 10n, 17 + 10n and 1. Every triangle bounds a face, every
4-cycle has a chord, and every induced 5-cycle surrounds a degree-five
site on one side. No two adjacent sixes have two degree-five tips.
These are short checks on the construction. A cycle of length at most
five spans at most two layer steps, since it must return to its
starting layer. The two triangles about an edge also fit in three
consecutive layers. Include one more layer on each side to read all
their degrees, including that of any centre inside the span. For a
pentagon whose centre is in the next layer, all its vertices would
have to lie on one ring. Only the initial 5-cycle can do this and
it has centre 0. Every such window of at most five layers occurs
already for n from 0 to 4. A window away from the two ends of the
repeated part only depends on the parity of its first layer.
[The replay](../../../tools/fourcolor/micromath/embedded/spin.py)
performs those checks and compares the annuli with the edge lists
in Lean. This geometric argument is separate from the Lean proof
on the explicit graphs.

**Why four pictures suffice.** Take the four
[colour rows](../MettapediaFourColor/LocalPortSpinPaint.lean).
Read one digit per site, append n copies of the corresponding band
and put colour 1 at the pole. Ignore the stored colour at 0.
The next picture after the fourth reads the first three sectors
ahead. Repeating this rule gives twenty pictures before returning
to the start. In forward order the changed rim site at step j is
1 + (3j modulo 5), counting from step zero. The four component sizes
are 11, 11, 25 + 10n and 25 + 10n.

There is a subtlety here. Turning the picture would move the exceptional
diagonal. The proof uses a lower graph omitting the five optional
diagonals and an upper graph allowing both choices at each quadrilateral.
Both bounds are rotation invariant. Properness holds on the upper
graph. Paths are exhibited in the lower graph. No embedding is
required for the upper graph, which contains crossing diagonals.

To check a forward switch, compare two consecutive pictures.
The changed sites swap one colour pair. They are connected by the
[parent paths](../MettapediaFourColor/LocalPortSpinTravel.lean) in the
core and in one repeated band. Each new part joins an older one
at its seam. Properness after the swap forces every edge to an
unchanged site to leave that colour pair. Thus this is a whole
component. In the other direction the same switch undoes it.
The other needed two-colour paths can use the far pole. At every
third position of a 15-cycle the inserted pair of rings extends
the path by two edges, preserving the colour at its end. This is
[the induction through the bands](../MettapediaFourColor/LocalPortSpinLift.lean).

Read a rim as A B A C D. The three singleton colours B, C and D
are pairwise connected by paths in their respective colour pairs.
An exchange between two of them would therefore change at least
two rim sites. Any exchange between a singleton and A that hits
the singleton also hits an adjacent A. If exactly one A moves,
its only possible new colour is the one absent from its two
neighbours and different from A. The component containing that
site is unique. The two exhibited turns exhaust the possibilities.
Nor can a single arbitrary switch eliminate A. It would have to
change both copies while missing the singleton of the other colour,
which is adjacent to at least one of them.

Lean proves [closure under every sequence of turns](../MettapediaFourColor/LocalPortSpinClosed.lean),
[the final unrestricted step](../MettapediaFourColor/LocalPortSpinLast.lean)
and [the two-site repair](../MettapediaFourColor/LocalPortSpinTwo.lean)
for all n. The finite colour, edge and path checks are computer-assisted.
[Micromath](../../../tools/fourcolor/micromath/embedded#twenty-turns-and-a-hidden-switch)
checks the component decision laws at two lengths.

### Changing the opening in a locked Kempe class

Take the edge joining vertices 4 and 12 in the
[21-vertex example](../MettapediaFourColor/LocalPortLoomHexagon.lean).
Both ends have degree five. Remove that edge and start with the row

```text
vertex    012345678901234567890
colour    012131303032321202130
```

A switch interchanges two colours throughout one connected component
of the graph on those two colours. Any number of switches still leaves
4 and 12 equal. Yet if we temporarily free all five edges incident
with 4, two switches suffice to obtain a proper colouring of the whole
graph. We can even keep the old colour at 4.

This [separation](../MettapediaFourColor/LocalPortLoomChoice.lean)
holds for two independent strip lengths, giving 21 + 6m + 6n vertices.
There are two parts to the proof.

#### Why the lengths disappear

Start with two consecutive pairs of sites X and Y. Join sites one or
two places apart in the list. Attach even positions to one pole and
odd positions to the other, starting at position zero. Insert six
sites between X and Y as often as desired, using the same edge rule.
The old short diagonals across the gap are removed. The two instances
use the following data.

| X | Y | Even pole | Odd pole |
|---|---|---:|---:|
| 0,2 | 1,9 | 6 | 10 |
| 13,14 | 7,15 | 6 | 19 |

Suppose the poles have colour D. Every triple of consecutive sites
uses all three remaining colours. The pattern therefore repeats every
three places. A shift in a fixed nonzero binary direction pairs D
with one colour A and pairs B with C. It can switch any collection
of components from these two pairs. All B and C sites are linked
along the strip by steps of length one or two. Any two A sites six
places apart have the same pole as a neighbour. Consequently, even
if the shift changes a pole, **sites six places apart still agree**.
We can read off a valid shift on the short graph. Whenever the short
class keeps the poles equal, the long colouring is then forced again.

This works for any number of strips with shared old sites. The
[projection and unique lift](../MettapediaFourColor/LocalPortLoomDynamics.lean)
work in both directions. The [component theorem](../MettapediaFourColor/LocalPortLoomChains.lean)
also preserves one individual switch exactly. Two sites in the
enlarged graph belong to the same component of a direction precisely
when their images do in the short graph. To see the reverse implication,
try switching only the component of one site. Every shift treats
the images alike, so it must also have switched the second site.

#### How to choose the end

Name the colours at vertices 0, 1, 2, 4 in that order. On removing
the disputed edge there are exactly six patterns reachable from
the start, up to renaming. Here is the full transition diagram,
omitting stays.

```text
0 -------- 1 -------- 2
|                     |
5 -------- 4 -------- 3
```

A short check explains the diagram. For each of the six rows and
each pairing of the colours, the pair containing 3 has one component.
The other pair has one or two components. If both pairs are connected,
all choices amount to renaming colours. If the second pair splits,
switching either of its two parts gives the same next row up to
renaming. [Spanning forests](../MettapediaFourColor/LocalPortLoomTree.lean)
certify the upper bound. [Actual switches](../MettapediaFourColor/LocalPortLoomOrbit.lean)
give the reverse inclusion. All six rows have equal colours at 4 and
12 and equal colours on the poles of each strip.

From 1 or 5 take one step to 0. From 2 or 4 take one step to 3.
From 0 free the edges at 4 and do the following.

1. Switch 1 with 3 in the component of 6. This includes 1, 5, 6, 8
   and 12 and one site in every inserted block on both strips.
2. Switch 2 with 3 on the edge joining 5 and 13.

[Every changed site](../MettapediaFourColor/LocalPortLoomTwo.lean)
in the first switch connects to 6. The change is unbounded in
size. The second switch finishes the colouring. From 3 use the
[reflection](../MettapediaFourColor/LocalPortLoomMirror.lean)
exchanging the two strips and freeing 12. Thus any member of
the original class can finish with at most one preparatory switch
and two switches after opening.

**Why two are necessary after opening.** A stronger
[one-round test](../MettapediaFourColor/LocalPortLoomAperture.lean)
allows any number of components in a single direction and any new
colour at the freed end x. Suppose this sufficed. If the new and old
colours at x lie in the same pair, the whole change is a proper shift
on the edge exterior itself. Otherwise apply just the changes in the
pair of the new colour. No neighbour of x now has the new colour.
Recolour x alone. Both rounds are legal on the edge exterior, violating
the lock. This argument works on arbitrary graphs.

#### Geometry and scope

The exchange and colouring statements are Lean theorems about the
specified graphs. Here is a separate way to check their surface
geometry. Between consecutive pairs the six boundary sites, including
the poles, enclose four triangles. Subdivision replaces this disk
by a sequence of disks of the same kind, glued along the two spokes
and the intermediate pair edge. Each inserted vertex has degree five.
The degrees of the old nonpoles are unchanged.

The [replay](../../../../tools/fourcolor/micromath/embedded#one-bit-per-connected-part)
checks the spherical triangulation and short cycles for lengths 0
through 3 in each strip, using reflection. These suffice. In either
strip the poles have distance at least three, so a cycle of length
at most five contains at most one of them. Any two of its fresh
sites are joined on the cycle by at most three steps avoiding those
poles. Their positions differ by at most six. Indeed each internal
step changes the index by at most two. A short excursion out of the
strip must return at the same end, since there is no edge joining
the two end pairs when fresh sites are present.

With at least 20 fresh sites, at least six consecutive fresh sites
miss this cycle. Delete the middle two and restore the short diagonals.
This preserves the cycle, its chords, and every edge incident to
its vertices except for the loss of two possible spokes at the poles.
The deleted sites had no nonpole neighbour on the cycle. All the
restored diagonals miss the cycle. Any degree-five centre for a
shortened pentagonal cut is still a centre before shortening, since
the two poles still have degree above five and other degrees are
unchanged. Three such deletions reduce a strip of at least four
blocks by one block. The same argument applies independently on
either side. This short-cycle argument uses finite program checks
for its base and has not been formalized in Lean.

Only four sites can exceed degree six. This family is already inside
the independent bound on high degrees. Its contribution is a precise
obstruction to keeping the edge fixed, a repair with a sharp cost
after opening, and a reusable composition law for any qualifying
strips. The argument does not force the six patterns or their exits
at an arbitrary contact.

### Transporting every vacancy in both directions

Take a triangle of degree-five vertices x, y, t in a simple spherical
triangulation with the separation assumptions of
[the sphere theorem](../MettapediaFourColor/StraightRestoreGain.lean).
An opening erases the edges incident with either two adjacent fives
or three mutually adjacent fives. Keep all the vertices. Even at an
isolated vertex the field carries one of four colour names.

Start with a field proper outside x,y. At each move choose any such
opening on which the current field is proper. Interchange two colours
on **one whole component** there. The next move can use a different
opening, provided the same field works on it. Let S be all the named
fields reachable this way. Suppose none is a complete colouring.

Then an integer k > 0 works throughout the connected component
of x in the graph of fives. For a contact uv in this component
count the following subsets of S.

| Requirement | Fields |
|---|---:|
| Proper off u | 20k |
| Proper off v | 20k |
| Proper off u and v together | 144k |
| Proper off the edge uv alone | 3k |
| Proper off u, v and a common five | 464k |

The 3k fields are exactly the overlap of the two sets of size 20k.
They have one bad edge, uv. The other 17k at u can be paired
bijectively with the other 17k at v. **Each matched pair is joined
by a route using just the opening u,v.** The 3k shared assignments
stay fixed. This is stronger than the equality of two totals. It
keeps the complete exterior and a legal path between both ends of
each match. The [maps compose](../MettapediaFourColor/LocalPortBinaryItinerary.lean)
along paths of any length. Different paths can induce different
permutations.

#### The count by hand

A family closed under switches stays closed when edges are put back
and one keeps all members proper on the new graph. A component can
split when the edges are erased again. Switch all its parts to obtain
the same result. This [restriction law](../MettapediaFourColor/LocalPortBinaryRestore.lean)
lets us work in a *single* class of the two-hole graph.

Use the six sites 0 through 5 in order. Vertex u sees 0123 and v sees
3450. The earlier [frequency theorem](../MettapediaFourColor/LocalPortChamberCross.lean)
counts 18d fields. To restore u, the number of spare colours is

```text
L = [0 = 2] + [0 = 3] + [1 = 3].
```

Brackets compare colours. Every repeat on a properly coloured path
with four sites frees a colour. Similarly R counts spare colours on
3450. The [six-site distribution](../MettapediaFourColor/LocalPortBinaryMeasure.lean)
gives the following totals in units of d.

| Test | Total |
|---|---:|
| L | 10 |
| R | 10 |
| L times R on the same field | 6 |
| Equal colours at 1 and 5 | 7 |
| Equal colours at 2 and 4 | 7 |

An isolated site has four freely interchangeable names. Hence there
are 10d/4 choices in either single vacancy and 6d/16 in their overlap.
The latter counts all ways to put back both stars except uv. If the
two names differ, we have a complete colouring. Thus they agree in
every case. Integrality forces 8 to divide d, giving k = d/8.

For the third vacancy, take a common five at site 0. Its surviving
neighbours have the order 1, w, 5 along a path. There is one spare
colour if the two ends differ, two if they agree. Undo the
restoration by multiplying each field by four in the first case
and two in the second. This counts every original field exactly
once, including its isolated names. The result is

```text
4 × 18d − 2 × 7d = 58d = 464k.
```

The [same calculation](../MettapediaFourColor/LocalPortBinaryDoubleTip.lean)
uses sites 2 and 4 at the other common corner. It applies to all three
orders of restoring one of the triangle's vertices. Along a chain of
contacts the common single vacancy identifies the scale k. This
explains why unused labels matter when comparing different openings.

Finally, split each of the two sets of size 20k by its actual class
on the two-hole graph. The count works inside every part, so one
can [fix the overlap and match the rest](../MettapediaFourColor/LocalPortBinaryReversible.lean)
without crossing between classes. The finite bijection is an
existence proof. It gives no efficient algorithm to find the paths.

**Scope and remaining work.** [The native application](../MettapediaFourColor/StraightRestoreGain.lean)
gives strict gain or supplies five disjoint contacts, starting fields
and the transport law for every start at each contact. Different
starts can have different sets S. The argument does not assume
that the five repairs can run independently. The six-site frequency
calculation and the finite geometric chart checks remain
computer-assisted. Reversibility does not force a complete colouring.
A vacancy could keep moving without disappearing.

### Choosing the paths for a repair

Fix an exterior colouring p of a triangulated disk and a desired word
w on its cyclic rim z. A round exchanges two colours on any collection
of current two-colour components with the same colour difference.
**Which words can we reach in two rounds?** The following test asks
for paths in the original graph. It works for every rim length.
The paths need to agree on the choices they make, even if they never
meet at a vertex.

Use two-bit colours and XOR for addition. For each nonzero direction
a, let A be the bit with kernel {0,a}. For example if a changes the
low bit, A reads the high bit. Choose two distinct nonzero directions
a and b in order, and write B for the bit with kernel {0,b}. These
two bits determine a colour. Two rounds in the same direction reduce
to one, so one can always use an idle second round in that case.

The first round keeps A fixed. The second keeps B fixed. On the rim
the intermediate B values c and the switches m for the second round
are therefore known in advance.

```text
c[i] = B(w[i])
m[i] = A(p(z[i])) + A(w[i])
```

Call the gap after i marked when m changes there. Indices wrap around.

1. Pair the marked gaps. At each one c must change too.
2. For each pair i,j take a simple path from z[i] to z[j+1] and
   another from z[j] to z[i+1]. They request the constant values
   c[i] and c[j], respectively, at **every** vertex on the paths.
   Single-vertex paths are allowed. Each rim vertex also requests
   its value of c.
3. At a vertex x a request for value v asks for the first switch bit
   B(p(x)) + v. All requests in any one old a-component must ask
   for the same switch bit.

The [path theorem](../MettapediaFourColor/LocalPortTrailRepair.lean)
says that such a choice exists **if and only if** the two rounds can
reach w. This is an existence criterion. Finding the paths may still
require a search. There is one path per marked gap, whose length has
no a priori bound. It suffices to try noncrossing pairings of gaps.

#### Why the test works

Switch exactly the old components that request a change. This gives
a proper intermediate colouring q. Every compatible solution using
those paths must switch at least these components, by
[constancy of each decision](../MettapediaFourColor/LocalPortTrailRequest.lean).
An edge now has name b exactly when its endpoints have equal B bits.
To choose a second switch we must therefore extend m from the rim to
a constant on each connected region of equal B.

For any binary colouring of a triangulated disk, draw a small line
in each mixed triangle joining its two edges where the bit changes.
The lines continue in pairs across interior edges. Each line starting
at the rim ends at a different rim gap. Its two sides give paths of
constant opposite bits. This is the pairing the test exploits.

Here is why *any* successful choice of the paths gives that pairing.
At a change after i there is a cut marking the rim interval from
i+1 to a return j, constant on each region. Conversely, paths on
both sides of a proposed pair force every region marker to take
the two values at i and i+1 in reverse order at the return. Apply
this to the cut just constructed. Its only changes are at i and j,
so the proposed return must be j. Applying the same marker to another
pair also proves that the pairs cannot interlace.

Thus any valid second switch has jumps in whole pairs. Conversely
for each chosen pair add its interval marker to m. This erases
exactly its two jumps, without affecting any others. After all pairs
are removed the remaining bit is constant. Add back the same markers
on the entire disk. This constructs a legal second switch, and both
bits on the rim now agree with w. For necessity, read the region
markers of the real second switch, follow the two sides of each
selected interval and take simple paths there. The real first switch
meets every request.

The Lean argument uses [triangle parity](../MettapediaFourColor/LocalPortTrailReflection.lean)
and the actual disk separation theorem for the two sides, then
[uniqueness](../MettapediaFourColor/LocalPortTrailPair.lean) and
[induction on the jumps](../MettapediaFourColor/LocalPortTrailMask.lean).
In [spherical geometry](../MettapediaFourColor/StraightTrailGain.lean)
the rim belongs to a connected patch with the stated chart and
boundary hypotheses. A single jointly fillable word passing this
test yields a sequence of actual component exchanges, a complete
colouring, and strict gain for the deficient state.

#### What a blocked crossing must contain

For two adjacent degree-five vertices take the exterior word ABCABC
and write D for the unused colour. If the opposite B vertices are
disconnected in BD, or the opposite C vertices are disconnected in CD,
one exchange suffices. Now exchange A and D on **all** AD components
that miss both A terminals. This leaves B and C in place and preserves
the rim. If either link disappears, we have a two-round repair.

Suppose that fails too. Take any old BD path and any new CD path.
Their endpoints alternate, so the paths meet. At a meeting the
colour is D in both views. Such a vertex must belong to an AD
component reaching an A terminal, since every other D moved. It
has two different B neighbours, two different C neighbours, and
at least one A neighbour along its connection to the rim. Call
such a vertex a guard. Interchanging the roles of the paths proves
that every old path of either kind encounters a guard. If there is
only one guard then **all** those paths use it.

Pick both paths in both views. Either a pair in the same view
meets at a guard or there are at least four distinct vertices
with two B and two C neighbours. Indeed the two crossed meetings
give different guards, the old meeting gives a D that moved and
the new meeting gives an A that moved. All four neighbour tests
refer to the same original colouring.

The [four-path argument](../MettapediaFourColor/LocalPortPinnedSquare.lean)
and [geometric supply theorem](../MettapediaFourColor/StraightGuardSupply.lean)
apply at every adjacent pair of fives in the specified spherical
domain. From any proper exterior we get a repair or a reachable
staggered field with these guards, all the edge restrictions below,
and no compatible path plan for any fillable word. The latter is a
restriction on failed starts. Excluding permanent failure at every
available contact remains open.

[An explicit 28-vertex example](../../../tools/fourcolor/micromath/embedded#when-every-old-component-is-a-tree)
needs three rounds even though every old two-colour component is a
tree reaching the rim. The obstruction can be read from six odd
cycles after checking the triangles incident to the two holes.

### When a repair must change direction

Erase two adjacent vertices of degree five. Their six neighbours
in order are numbered 0 through 5. The first erased vertex sees
0123 and the second sees 3450. They need **distinct** missing
colours. In the difficult case one can reach a colouring of the
exterior whose six colours are ABCABC. The
[selection proof](../MettapediaFourColor/StraightCubeGain.lean)
starts from any proper colouring of that exterior. It returns a
successful history or such a staggered colouring with the restrictions
below. No assertion here requires a class containing a failure to
exist.

The colours are the two-bit numbers 0, 1, 2, 3. Addition means XOR.
The **name** of an edge is the sum of its endpoint colours. Every
proper triangle carries each nonzero name once. A phase adds one
nonzero value a to a set of vertices while keeping the colouring
proper. The set must consist of whole components of the current
edges named a. On a finite graph the components can be switched
[one at a time](../MettapediaFourColor/LocalPortCubePhase.lean).

#### A test on one triangle

Compare two proper colourings p and q. Write the discrepancy
d = p + q on the vertices. At a triangle the following conditions
are equivalent.

* All three edge names change, so their permutation is a three-cycle.
* All three discrepancies are different.
* For **each** nonzero a, exactly one edge changes its name by a.

In every other case the third count is even. This gives
[an exact criterion](../MettapediaFourColor/LocalPortCubeLift.lean)
on a triangulated disk. The three directions can be switched
independently, with all eight combinations proper and the last
combination equal to q, exactly when there is no such three-cycle.

To see the construction, mark the edges changing by 3. If there is
no three-cycle, every triangle has even parity, hence the marks
are differences of a vertex bit b. Integrate along paths from one
root in each component. The
[geometric argument](../MettapediaFourColor/LocalPortCubeDisk.lean)
establishes this integration property on the actual exterior.
Use the following three switch bits at a vertex.

| Direction | Switch bit |
| --- | --- |
| 1 | low bit of d + b |
| 2 | high bit of d + b |
| 3 | b |

Across an edge exactly the bit of the prescribed change differs,
or none if the name stays fixed. Any intermediate combination
therefore gives that edge either its old or its final name. Conversely,
if two bits differ on one edge, some subset of the switches makes
its name zero. The same construction works on arbitrary graphs
whenever the single marking has a vertex potential.

#### A test on a whole history

Call a change a **return** at an edge if a phase changes its name
using that edge's original direction. Its name must have changed
earlier. At one edge the three possible names form a triangle.
Traversing the side opposite the original name counts as a return.
Fix direction 3. Its traversal bit, plus the return bit, is exactly
the change of the indicator that the current name differs from the
original by 3. This follows by inspecting the three sides. The
traversal bit is the difference of the two vertex switch bits in
a phase of direction 3 and zero in other phases.

Summing over a history and round any cycle cancels the vertex bits.
The [return parity](../MettapediaFourColor/LocalPortCubeBalance.lean)
therefore depends only on the two endpoint colourings, even on a
graph with holes. For a triangle it is odd exactly at a three-cycle.
Any number of phases avoiding returns can be
[replaced by three](../MettapediaFourColor/LocalPortCubeSchedule.lean)
with the same final colouring. A phase can switch several components
at once. The proof makes no claim that splitting a phase preserves
the return count at every intermediate step.

#### Six positions by hand

Use the rim 012012. Look for an actual 2–3 path from position 2 to 5
and an actual 1–3 path from position 1 to 4. If one is absent, switch
the component at position 2 or 1 respectively. This changes just
that position on the rim and gives distinct colours for the two holes.

Suppose both links exist and a successful destination has no
three-cycle. The independent switches then exist. Mark each rim
edge by the unique switch bit which differs across it, if any.
Number edges by their starting position. A bit is constant along
edges of its own original name. In particular the two links
force equal bits at their respective endpoints. The only possible
pairs of marks are as follows. In each row either pair or both or
neither can be present.

| Bit | Paired edge positions |
| --- | --- |
| 1 | (5,1) and (2,4) |
| 2 | (4,0) and (1,3) |
| 3 | (0,2) and (3,5) **or** (5,0) and (2,3) |

For the last row split the initial palette into {0,3} and {1,2}.
There are four runs around the rim. The bit for 3 is constant along
each connected run of either side. If the opposite runs on both
sides differed in that bit, the pair of bits would traverse four
distinct values once round the boundary. This is impossible. On
every triangle the pair takes at most two values, so every unordered
transition occurs evenly on the rim. This is the
[four-run lemma](../MettapediaFourColor/LocalPortCubeBoundary.lean).

Join the two marks of each pair. A pair can cross at most one other
pair, since its shorter interval has at most one edge position in
its interior. There are at most three pairs, hence at most one
crossing. Two different directions cross evenly. Indeed, sum the
first bit at the places where the second changes. This counts
crossings modulo two. It vanishes on each triangle because at most
one bit changes across each edge, and the sum cancels on interior
edges. Pairs of the same direction in the table do not cross.

Up to translating all colours, each remaining short interval swaps
two neighbouring entries or changes a singleton 0 to 3. Intervals
are disjoint and separated by a gap. Two swaps, if present, must
be opposite. With swaps alone both arcs still contain 0, 1, 2.
Changing both singletons leaves both arcs with 3, 1, 2. Changing
one singleton, even with an allowed swap at the opposite end,
puts all four colours on at least one arc. No choice fills both holes.

Lean uses a [finite six-position implication](../MettapediaFourColor/LocalPortCubeCheck.lean)
with one colour fixed, at most 4⁵ words. The pairing argument above
explains this finite step independently. Thus when both links exist
**every** proper destination filling the two holes has a turned
triangle. [Every history](../MettapediaFourColor/LocalPortCubeReturn.lean)
to that same destination must make an odd number of returns there.

#### Four frames or five

A relative frame is the permutation taking the three new names back
to the old ones on a triangle. Relabel the destination by any
permutation of the three names, fixing colour zero. It still fills
the holes, so some triangle still turns. Its frame differs from
that relabelling by a three-cycle. Applying this to each relabelling
proves that [at least two frames of each parity](../MettapediaFourColor/LocalPortCubeFour.lean)
occur.

A [two-phase repair](../MettapediaFourColor/LocalPortCubeTwo.lean)
is possible precisely when **some** complete destination omits
one ordered pair (old name, new name) on the exterior edges. Rename
the destination so the missing pair is (a,b) with a different from b.
Write the colours in the basis a,b. Take the new a coordinate and
the old b coordinate as an intermediate colouring. Its only possible
conflict would be the missing pair. Conversely a phase in a preserves
the edges named a, and the next phase in b preserves the edges
named b. No original a edge can finish named b. Two phases in the
same direction preserve their common edge class.

If all nine pairs occur, [one parity has all three frames](../MettapediaFourColor/LocalPortCubeFive.lean).
Otherwise choose an absent permutation of each parity. They agree
on one name, so the associated edge comparison is absent. Each
exterior edge belongs to an actual triangle. With the two links,
at least five frames are then necessary.

[Two starts on one spherical graph](../../../tools/fourcolor/micromath/embedded#two-rounds-or-three)
show both bounds are sharp. The starts agree on the entire rim
and all three opposite links. The proof of the five-frame minimum
uses a computer check on that graph. The general theorems do not
depend on the example. They constrain repairs from a given start.
The missing universal step is to supply a successful repair at
some contact, allowing dependent exchanges and changes of start.

### How far a repair has to reach

Start from a proper colouring of a triangulation with one edge
xy deleted. The endpoints have the same colour. A move can change
any set of vertices at once, provided the new colouring is proper
on that same opened graph. There is no bound on the number of moves.
The last colouring has to work with xy back in place.

For each positive h the [eight-column example](../MettapediaFourColor/LocalPortFreezeReach.lean)
has 16(h+1)+4 vertices, degrees between five and nine, and x and y
both of degree five. From the specified start the costs are exact.

| Quantity minimized | Minimum | How to attain it |
| --- | ---: | --- |
| Vertices changed from start to finish | h+2 | One Kempe exchange |
| Most vertices changed in one move | h+1 | A column, then one vertex |
| Largest diameter of a move | h | Same two exchanges |
| Largest enclosing radius of a move | ⌈h/2⌉ | Same two exchanges |

Distances are in the closed graph. Even arbitrary simultaneous
changes at disconnected sites obey the lower bounds. Each upper
bound uses whole connected two-colour components.

**The construction.** Take two stacks of h+1 rings of length 2w,
where w is at least three. In each stack join every vertex to
its counterpart and the next vertex one level farther from the
seam. Close the last ring with a pole. The first rings run in
opposite directions. Write H and V for alternating sites.
In sector i, the hexagon round the seam reads

```text
             r       u       v         upper H_i, V_i, H_{i+1}
              \             /
               t     w'    s           lower H_{i-1}, V_i, H_i
```

The sloping edges are shared by neighbouring sectors. Leave a
sector ordinary by inserting the diagonals u–t, v–t and v–w'.
Alternatively mark it and insert two adjacent vertices x and y.
Join x to r,u,v,s and y to s,w',t,r. Open each marked edge xy.
The [rotation](../MettapediaFourColor/LocalPortFreezeSites.lean)
and [sphere proof](../MettapediaFourColor/LocalPortFreezeSphere.lean)
give an embedded triangulation before opening. The example in
the table takes w = 4 and marks exactly one sector.

Read the following pairs in H,V order, beginning at the seam.
The pole takes the H entry of the next row. Both new centres start
with colour 3.

| Level | Upper | Lower |
| --- | --- | --- |
| Even | 1,0 | 2,0 |
| Odd | 2,3 | 3,1 |

**Why short moves cannot accumulate.** If one row still uses its
designated pair of colours, the rows next to it must use the
opposite pair. Every site sees two consecutive vertices in the
given row, hence both its colours. This argument runs in either
direction. A move missing a row of each stack preserves every pair
in both stacks. The untouched rows can be different at each step.

One ordinary sector now suffices. The triangle r,u,t forces t to be
2 and the triangle v,s,w' forces v to be 1. Each first ring must
alternate, so both first rings have their original order. At every
marked sector both centres see 0,1,2. Neither can leave 3. Thus
some move must touch every level of one stack. Levels change by
at most one per edge, giving the distance bounds. Comparing the
destination directly with the start costs at least one vertex per
level and a centre as well.

**Why a long move is easy to describe.** At a marked sector exchange
0 and 3 along its upper V column together with x. Alternatively
exchange 0 and 1 along its lower V column, then give y colour 0
by a singleton exchange. Each rule works in the presence of the
others. The [schedule theorem](../MettapediaFourColor/LocalPortFreezeOrder.lean)
allows either choice independently at each mark in any order. It
keeps one complete colouring throughout.

**The last mark changes the answer.** For any nonempty marking,
the [optimal peak move size](../MettapediaFourColor/LocalPortFreezeOptimum.lean)
for unrestricted moves and for Kempe exchanges is

* h+1 if an ordinary sector remains,
* min(h+1, 2w) if every sector is marked.

In the second case the whole first upper ring can exchange 0 and 1.
Each y can then take 1. Conversely a move missing a row of each
stack preserves the pairs, and reversing an alternating row with
its pair fixed changes the whole row. Below both costs no order
can change. This explains why adding a fourth marked pair to three
on an eight-column seam can lower the cost by an arbitrarily large
amount.

The [Micromath calculation](../../../tools/fourcolor/micromath/embedded#one-triangle-test-in-both-directions)
checks the local palette rule on an entire strip of faces. Lean
handles all heights, histories and markings. The obstruction is
specific to the initial colouring and the fixed opened graph. A
method free to choose a different start or opening is outside this
lower bound. It gives no obstruction to a short proof.

### Four detours around two pentagons

In a dual triangulation write the two adjacent degree-five vertices
as x and y. In order round the opening the six sites are r,u,v,s,w,t.
The neighbours of x outside the pair are r,u,v,s. Those of y are
s,w,t,r. Suppose the only bad edge is xy, of colour 3 at both ends.

**A rule for sharing requests.** Every vertex of colour 3 requests
a different colour from its old one. Give it that colour and move
every neighbour carrying the requested colour to 3. Two neighbours
can receive the same request without any ambiguity. There are exactly
two things to check.

* Adjacent requesters must ask for distinct colours.
* A walk from one requester to another through two intermediate
  vertices must never have the two requested colours, in order, at
  those intermediate vertices. Otherwise both become 3 on one edge.

The [rule and its converse](../MettapediaFourColor/LocalPortExchangeOffer.lean)
apply to arbitrary graphs and arbitrarily many bad edges in one colour.
The second test concerns walks, including returns. It checks choices
together even when far apart on the six-site rim.

Prescribe a set K of 3-sites including x and excluding y. Let K ask
for a. The others have options b and c, with y required to ask for b.
A walk with colours 3,a,b,3 from K to a site outside K forces its end
to ask for c. Propagate c along all 3,c,b,3 walks between 3-sites
outside K. Failure occurs exactly if this reaches y or a site also
reached from K via 3,a,c,3. In the absence of either conflict, ask
for b at all unforced sites outside K. No further constraint remains.
This is the [exact propagation test](../MettapediaFourColor/LocalPortExchangeBarrier.lean).

To keep the change small, leave default requests in place. Change the
other requesters, their targets, and the original b-neighbours of
those targets. The latter two layers get b and 3 respectively.
[Least support](../MettapediaFourColor/LocalPortExchangeMinimum.lean)
proves that every such change is necessary among the local realizations
for this K and this choice of colours. It allows comparison with every
other feasible assignment in that class. It makes no claim of global
optimality over all colourings.

**What geometry forces.** In a nonempty Kempe class of the punctured
graph with no fill, the previously proved frequency law forces
[a representative](../MettapediaFourColor/LocalPortExchangeStagger.lean)
with rim 0,1,2,0,1,2, up to renaming. Give x and y colour 3.
Choose either centre first and take K to be that singleton. Ask
for a at this centre and b at the other, in either order of 1 and 2.
Use c = 0. The a-neighbour P of the first centre and b-neighbour Q
of the other are unique. They cannot be adjacent, by the chord
condition on four-cycles and the actual vertex stars.

A failed test now has a very specific shape. Start at P, follow
b,3, repeat 0,b,3 any number of times, then pass through 0 to P
or Q. The intermediate 3-sites all lie outside the two centres.
The [detour equivalence](../MettapediaFourColor/LocalPortExchangeDetour.lean)
proves both directions. A missing detour gives a complete proper
colouring and [strict gain](../MettapediaFourColor/StraightStarSupply.lean)
in the native signed matching problem.

In the absence of gain, **all four detours must occur in the same
field**. Even the tests for every larger K with the specified ends
must fail there. The native theorem supplies an opening and a
representative in each exterior class at each of the five disjoint
pairs given by the contact theorem. The five exteriors can overlap
and their representatives may differ. No contradiction from these
simultaneous restrictions is assumed. The finite signature
classification and its frequency law still involve machine checks.

A [28-vertex example](../../../tools/fourcolor/micromath/embedded#the-five-site-repair)
separates this construction from applying one colour map on an
arbitrary region. The repair changes two vertices of old colour 0
to **different** colours, and it is globally shortest for that input.

### When a repair must revisit a vertex

Two different questions arise when filling a hole by exchanges of
two colours.

* With a specified proper target field, can each vertex change at most
  once?
* If the target is free and either end of a defective edge can be
  opened, can we always arrange this?

There is an exact test for the first question. The second has a
negative answer, even for an internally six-connected triangulation
with two adjacent vertices of degree five. There is also a way to
use the required revisit to prepare both openings together.

#### Who is waiting for whom?

Let p be the initial field on a finite graph and q a proper target.
Draw an arrow from i to a neighbour j if q(i) = p(j). The interpretation
is that j currently holds the colour wanted by i.

**Exchange criterion.** A sequence of whole two-colour component
switches taking p to q with at most one change at each vertex exists
exactly when every arrow on a directed cycle has a reverse arrow.

Necessity follows by looking at the first change on a cycle. The
next vertex must move at the same time, since otherwise the edge
becomes monochromatic. The whole cycle therefore moves at once,
and a single switch exchanges just two colours. This argument only
needs the vertices on the cycle to obey the limit. Other vertices
may move as often as needed.

For sufficiency, take an unsettled vertex i with the fewest vertices
reachable along the arrows. Every vertex it asks to move is itself
unsettled, and can reach i by minimality. Thus all these requests
are reciprocal. Following neighbours of the affected two colours
now gives a whole component whose switch puts every member in its
final colour. No new request points into that component, since q is
proper. Repeat on the strictly smaller unsettled set.

Equivalently assign an integer to every vertex. Along each arrow the
integer may only decrease, with ties allowed on reciprocal arrows.
The sizes of the reachable sets supply such integers when the test
passes. This makes it possible to propose a target and check the
order locally. [Proof of the criterion](../MettapediaFourColor/LocalPortExchangeOrder.lean)
and [integer version](../MettapediaFourColor/LocalPortExchangeRank.lean).

#### A sharp example with a free destination

In [the 29-vertex graph](../MettapediaFourColor/LocalPortExchangeHinge.lean),
the initial colours in vertex order 0 through 28 are
`01202303231020133023001121321`. The unique equal edge is 0–3.
Remove either endpoint and leave its colour free on reinsertion.

| Open vertex | Closed set of intermediate fields | Minimum number of distinct vertices that must change more than once |
|---|---:|---:|
| 0 | 34 | 1 |
| 3 | 42 | 1 |

For the lower bound, a vertex already changed on a single-visit
route differs from its initial colour. Check all three partitions
into two-colour components on each field. Every component avoiding
the previously changed vertices leads to a field still on the list.
Every listed field shows all four colours on the rim.
[Lean checks these inductions](../MettapediaFourColor/LocalPortExchangeObstruction.lean)
with the removed vertex ignored. In particular every proper destination
has an asymmetric cycle of requests. The
[Micromath calculation](../../../tools/fourcolor/micromath/embedded#two-openings-and-one-necessary-revisit)
proves this last assertion directly by covering possible targets with
137 cycles. These finite checks are computer-assisted.

For the upper bound use colours 0,1,2,3 with bitwise XOR as addition.
A move (i,a) adds a to the entire component through i of edges with
difference a. The following two lines finish with **the same colouring**.

```text
open 0     (4,1)   (5,3)   (5,1)   (2,2)   restore 0 in colour 2
open 3     (4,1)   (5,3)   (2,2)   (5,1)   restore 3 in colour 1
```

The first two moves retain the unique defect. Vertex 5 participates
in three moves, every other surviving vertex in at most one. The
[sharp bound](../MettapediaFourColor/LocalPortExchangeRendezvous.lean)
uses the three stages of the construction and protects every vertex
except 5. The graph contains four fives in two triangles sharing an
edge. It tests a proposed restriction on exchanges even on a map that
can be coloured by other means.

#### Why the last two moves fit together

Suppose x and y have equal colours, with every other edge proper. Pick
distinct nonzero differences a and b. Grow X from x along edges of
difference a with y removed. Grow Y from y along edges of difference b
with x removed. If the regions are disjoint, add a on X and b on Y.

Only an edge **from X to Y with old difference a + b** can now be bad,
and every such edge is bad. Indeed, a conflict with an untouched vertex
would have pulled that vertex into the corresponding region. On a
crossing edge the two changes cancel exactly the difference a + b.
With one bad edge the defect moves to that edge. With none we have a
complete proper colouring. Either opening admits a sequence with each
vertex changed at most once to this common destination. Start with
the region grown away from the missing vertex. The second region can
then be switched in whole components since the final field is proper.

The same test works for supersets closed under their respective
exchanges. Such a pair succeeds if and only if the two smallest
components succeed. Both a shared vertex and a forbidden crossing
would persist under enlargement. See [conflicts](../MettapediaFourColor/LocalPortExchangeTwin.lean),
[reconstruction](../MettapediaFourColor/LocalPortExchangeJoined.lean)
and [the two smallest components](../MettapediaFourColor/LocalPortExchangeNearest.lean).

On the example the preparations leave X = {0,2,6} and
Y = {3,5,11,14,20,21,22,23} with a = 2 and b = 1. This accounts for
the reversal in the last two moves. The general
[preparation law](../MettapediaFourColor/LocalPortExchangePrepare.lean)
allows any number of preparatory switches preserving the defect.

#### A second test using three shifts

One might seek a proper field q with q(i) different from p(i) at
**every** vertex. This asks for more than colourability.
Prescribe shifts a and b at x and y. Choose the vertices S using a.
Off S only b and a + b remain. On every connected component of edges
of old difference a outside S the choice must be constant. An edge
from S with difference b forces b, and one with difference a + b
forces a + b. The vertex y requires b as well.

This is an exact test. An incompatible component gives a path joining
opposite requirements. Every successful enlargement of S must take at
least one vertex of that path. Branch on its vertices, always excluding
y. Each child has fewer undecided vertices. The
[branching theorem](../MettapediaFourColor/LocalPortShiftBranch.lean)
proves both soundness and completeness of the resulting refutations.

A [46-vertex disk](../MettapediaFourColor/LocalPortShiftPoints.lean)
forces at least one agreement, even in a larger graph. The kernel
checks a finite branching calculation. On its
[54-vertex closure](../MettapediaFourColor/LocalPortShiftSleeve.lean),
one agreement suffices. Exchanging the whole component {8,16} first
permits zero agreements with the new starting field. An
[explicit family of turns](../MettapediaFourColor/LocalPortExchangeContact.lean)
also illustrates why fixing a particular target can be misleading.
On the same graph [one target forces a return and another avoids it](../MettapediaFourColor/LocalPortShiftCourtyard.lean).

**Scope.** The exchange theorems use actual graphs and shared fields.
The two examples use explicit finite adjacency lists in Lean. The
sphere constructions and short-cycle checks are separate executable
checks. For a cubic sphere with the given single-defect inputs,
[the native implication](../MettapediaFourColor/LocalPortExchangeNative.lean)
takes a successful repair to strict gain. If there is no gain,
every such preparation must retain all three connections between the
endpoints, every pair of growths must collide and every choice of
the three shifts must admit a finite refutation. Whether these
conditions can be ruled out simultaneously somewhere in every
remaining map is open.

### Overlapping fans and the order of filling a forest

Consider the same internally six-connected duals of bridgeless cubic
spheres as in the [group theorem](#colouring-many-groups-of-pentagons-together).
A *five* is a vertex of degree five. Group fives by connectivity along
edges joining two fives. There are now two ways to mark a group.

1. It contains two triangles of fives sharing an edge.
2. One of its fives is adjacent to a hub of degree d, with 6 ≤ d ≤ 11,
   having at least d − 3 consecutive fives around it.

The five in the second test can even lie outside the chosen run. For
example, in the cyclic list `5 5 5 5 6 5 7` around a seven, the isolated
five in the sixth position qualifies too. This is a local illustration
of the test. The proof does not need that list to extend to a whole map.

**If at most eleven fives altogether are outside marked groups of
size at least two, the graph has a Tait colouring.** There is no bound
on the number of hubs, their overlap or the length of the groups.
[The sphere theorem](../MettapediaFourColor/StraightFanCover.lean)
gives both `fan_groups` and strict gain `fan_groups_gain`. It starts
without a smaller-map colouring, a minimal counterexample or a choice
of successful Kempe exchanges.

#### Why the order works

Call the fives directly qualifying in either local test *anchors*.
Grow a forest from them, attaching a new five to any reached neighbour
until no further attachment is possible. The forest covers the marked
groups. Each member of a nontrivial marked group has a neighbour in
the forest. Thus the number of fives with no neighbour in the forest
is at most eleven. The [hole bound](#why-eleven-suffice) colours the
complement of the forest.

Now undo the attachments in reverse order. A leaf x has one neighbour,
its parent, still vacant. Read the other four positions in cyclic order
as A, B, C, D. Ignore the stored colour at any further vacancy when
checking edges, but give each position an actual colour for the test.

* If a colour is missing, use it at x.
* If all four colours occur, try exchanging A and C on the two-colour
  component of A. If that component misses C, this frees A's old colour.
* Otherwise the A–C path separates B from D. Exchange B and D on the
  component of B, freeing B's old colour.

Two paths in the last case cannot cross, since the four colours are
distinct and the graph is embedded. The [turn](../MettapediaFourColor/LocalPortVacancyTurn.lean)
uses the least free colour in a fixed order after this choice.
The [forest induction](../MettapediaFourColor/LocalPortVacancySweep.lean)
proves it works for **every** proper exterior of the chosen forest.
There is one insertion and at most one exterior switch per non-root
vertex. Each switch uses the current graph. One component can still
be large. The bound concerns only the forest sweep, excluding the
initial exterior construction and the final disk repairs.

#### Why overlapping disks can finish

Pick any remaining anchor. Its [fan or diamond](../MettapediaFourColor/LocalPortPlateFanReach.lean)
has a disk repair starting from any proper rim, with Kempe exchanges
allowed. Other anchors might be on that rim. Every rim position
touches the interior, and each vacant rim position is a five. Move
the interfering vacancies into the interior, leaving unrelated
vacancies outside the disk. The [absorption lemma](../MettapediaFourColor/LocalPortPlateBlank.lean)
proves that this can be done in one common exterior field.

The disk repair can now be performed, with all other holes still open.
It fills every vacancy on the chosen disk, including the selected anchor.
The remaining vacancies form a strict subset of the previous set.
Repeat in any order. A later exchange may recolour a previously
repaired disk. The invariant is properness on the entire occupied
graph, with no promise to keep individual colours fixed.

The [general theorem](../MettapediaFourColor/LocalPortPlateCooperate.lean)
also admits disks which need some interior colours on entry. Its
hypothesis specifies the cells required on entry and where all
interfering vacancies can go. The alternative `fan_cover` test grows
a larger region from the same anchors using sixes, sevens and the
star rule. It only charges fives with no neighbour in that region.

#### What is checked by computer

The forest and the overlap induction are uniform. The six fan repairs
use bounded checks on rings of length seven through twelve, plus a
six-site diamond repair. The
[short fan checks](../MettapediaFourColor/LocalPortPlateShortFans.lean)
cover hub degrees six and seven. The other four reuse the existing
longer run proofs. The independent
[Micromath comparison](../../../tools/fourcolor/micromath/embedded#one-vacancy-five-possible-parents)
checks just the local switch and insertion logic. The embeddings,
the no-crossing argument, the forest induction and the complete
geometric consequence are proved in Lean.

The audit checks 56 roots over 27,937 declarations. It requires the
actual forest and component-switch proofs in `fan_groups` and its gain
consumer, and the geometric growth argument in `fan_cover` and its gain
consumer. None depends on the completed theorem or the classical stock
repair proofs. A graph may still have twelve or more unserved fives.
This gives a sufficient condition for reconstruction and leaves the
633 / 473 / 32 classical assembly unchanged.

### Colouring many groups of pentagons together

The [group theorem](../MettapediaFourColor/StraightGroupsGain.lean)
starts with a bridgeless cubic sphere with the geometry and internally
six-connected dual required by `groups_colour`. On the dual triangulation
a pentagon is a vertex of degree five. Call it a *five*. Group the fives
by connected components, joining fives that share an edge. Mark a group
when it contains two triangles of fives sharing an edge.

```text
            u
           / \
          x---y       all four vertices have degree five
           \ /
            v
```

The four-vertex disk is the classical **Birkhoff diamond**. See
[Figure 3(a) and the historical discussion](https://arxiv.org/pdf/2603.24880#page=6).
The argument below concerns propagation between groups, the selection
of several disks and the construction of their common exterior field.

**If at most eleven fives altogether are in unmarked groups, the map
has a Tait colouring.** There is no bound on the number, sizes or
separation of marked groups. The proof constructs a common colouring.
`groups_gain` turns it into strict improvement from any narrow signed
matching state. The proof needs neither a minimal counterexample nor
a supplied exterior colouring.

#### Why several groups can be used at once

Grow a set S of vertices we intend to erase. Initially S is empty.
Each step adds vertices. Read the steps backwards to colour.

* **Open a disk.** Around the four fives in the picture, their
  rotations determine all four rows and the six exterior positions.
  We can erase a cell of a fresh disk. To undo the step we may clear
  its whole interior, perform actual two-colour component exchanges
  on the exterior, and fill its interior with a colouring matching
  the resulting rim. Other holes stay open. The
  [disk law](../MettapediaFourColor/LocalPortPlatePending.lean)
  even permits overlaps if the rim and every cell the entrance reads
  are available. The [six-site check](../MettapediaFourColor/LocalPortPlateFour.lean)
  needs no interior colour on entry.
* **Grow toward the next group.** Add a five adjacent to S, a six
  with two distinct neighbours in S, or use one of the specified
  three-contact or star rules. The
  [joint transfer](../MettapediaFourColor/LocalPortFringeCoalition.lean)
  can use vertices reached from different roots in the same step.
  On reversal, take a field with the fewest vacancies available by
  exterior exchanges. A directed vacancy can move into S while the
  others remain vacant. Two vacancies meeting at one destination would give
  fewer vacancies, contradicting minimality. The destinations thus
  refer to a single compatible field.

Choose a [maximal construction](../MettapediaFourColor/LocalPortPlateFrontier.lean)
by the number of erased vertices. Every disk in the picture must
meet S, or we could open it. A hit on the rim touches a five inside.
A hit inside propagates by adjacency. Thus the
[whole marked group](../MettapediaFourColor/LocalPortPlateGroups.lean)
belongs to S and every vertex in it has a neighbour in S. The more
general `cooperative_colour` uses the full set of growth rules,
including propagation across sixes and sevens.

#### Why eleven suffice

Count every five with **no neighbour in S**, including an isolated
erased five. This count can only fall as S grows. We can colour the
exterior of any S where the count is below twelve.

For a set A, define its curvature by summing
`6 - m - 2r` over vertices of A. Here m counts neighbours in A,
and r counts starts of runs of such neighbours around the vertex.
A full circle has zero starts. The curvatures of S and its complement
add to twelve by the triangle identities and Euler's formula.

Try to enlarge S one vertex at a time until nothing remains. On the way
back a vertex with at most three surviving neighbours has a free colour.
A boundary vertex with nonnegative curvature and at least four surviving
neighbours has exactly four in a row. Opposite pairs cannot both be
joined by disjoint two-colour chains across the same disk. One exchange
therefore frees a colour.

Suppose this procedure stalls on a nonempty exterior. Each boundary
vertex has negative curvature and at least four surviving neighbours.
Its contribution is at most minus the number of runs, even if several
different holes meet it. Interior vertices have positive contribution
only at fives with no erased neighbour, one unit apiece.

Each connected hole contributes at most six. A nonsingleton hole has
at least six boundary vertices. Indeed, the stalled exterior has at
least seven vertices. Across a boundary edge in that exterior at most
one common neighbour survives, so two sets of four neighbours cover
at least seven vertices. Five or fewer boundary vertices would leave
at least two beyond them. The
[short-separator lemma](../MettapediaFourColor/LocalPortFringeSeparator.lean)
excludes this using the facial triangle, four-cycle chord and
five-cycle filling properties. A singleton hole contributes six and
has at least six neighbours unless it is an isolated erased five.

At each boundary vertex, two different holes must occupy different
runs, since consecutive neighbours are adjacent. Thus the negative
contributions cover all the holes together, except for one unit per
isolated erased five. In total,

```text
12 = curvature of S + curvature of its exterior
   <= isolated erased fives + interior surviving fives
   <= 11.
```

This contradiction supplies the
[restoration sequence](../MettapediaFourColor/LocalPortFringeHoles.lean).
The last step is to reverse the disk and growth operations.

#### Scope of the calculation

The six-site repair uses a finite kernel computation. Its row order,
boundary incidences and choices are given in the source. The growth,
boundary accounting, termination and reconstruction are uniform in
the size of the graph. The [dependency audit](PlanarRepair.lean)
requires the disk repair, vacancy direction, joint turn count and
spherical geometry in all four endpoints. The complete proof ledger
remains 633 / 473 / 32. A triangulation can have many fives and no
pair of triangles of fives. Existence of a sufficient sequence on
every such remaining map is open.

### Five disjoint pairs of touching pentagons

The [contact theorem](../MettapediaFourColor/StraightIsolatedReference.lean)
puts a quantitative constraint on a hypothetical minimal counterexample.
There must be **at least twelve edges** with a pentagon on each side,
involving **at least fifteen pentagons**. We can select five such edges
with ten different incident pentagons. Each selected pair offers a
different place to try an exchange. Even disjoint pairs may depend on
one common exterior colour component.

We use reference minimality of a hypermap under strict dart descent.
Put a vertex in each face and join two vertices across a shared edge.
A pentagon becomes a vertex of degree five, or a *five*. We count both
orientations of every contact and transport the count back to actual
darts of the original map.

This gives another conditional proof of Four Colour. The earlier
[P2 implication](../MettapediaFourColor/P2Replay62Complete.lean) used 62
of the original configuration certificates. The new implication uses
none of those certificates and no presentation scripts. It still needs
the **unproved** exclusion of adjacent fives. Its own geometric and
finite repair work is described below. The complete classical assembly
still has 633 coverage entries, 473 original certificates and 32 rules.

#### Counting through the same edge from both ends

Give each vertex of degree d an account of 84(6 − d). By Euler the sum
is 1,008. A five with one neighbouring five gets three points. A five
with two or more gets five points. All other vertices get zero.
For each directed edge xy, write down a signed payment p(x,y).
The [two inequalities](../MettapediaFourColor/LocalPortTollEuler.lean)
are

```
84(6 - degree(x))  <=  sum over the neighbours y of x of p(x,y) + 14 points(x)
  p(x,y) + p(y,x)  <=  0.
```

Sum over the sphere. The payments contribute at most zero, so we need
at least 1,008 / 14 = 72 points. Each participating five gives at most
five points, so we need at least fifteen. Each directed edge between
fives accounts for at most three points at its source, so we need at
least 24 directed edges.

A vertex of degree d at least eight can pay −21 on every edge, since
−21d is at least 84(6 − d). At degrees five through seven, look around
the rim starting from y. Record neighbour degrees as 5, 6 or at least
7. There is one extra bit at each corner. Across the edge from y to
the next neighbour z, is the third vertex of the other triangle a five?

```
              x
             / \
            y---z
             \ /
              t      use the one test degree(t) = 5
```

The bit lets us shift payment from xy to xz without changing the total
at x. The [rotation proof](../MettapediaFourColor/LocalPortTollCorner.lean)
identifies the same t in both readings, so the two adjustments cancel.
This is why the total can be checked on a single rim even though the
payment across an edge depends on its surroundings.

The [integer payments](../MettapediaFourColor/LocalPortToll.lean) were
found by linear optimization. Lean checks the resulting inequalities
directly. The [one-rim checks](../MettapediaFourColor/LocalPortTollRims.lean)
use words of lengths 5, 6 and 7 over the three degree tags. The two
[overlap checks](../MettapediaFourColor/LocalPortTollPairs.lean) at
degrees 6–6 and 7–6 align the two triangles incident to the common
edge. These are finite computer checks. A failed local inequality
requires a run of low neighbours or an overlap that supplies a repair.

#### Why the exceptions can be repaired

Use the earlier matched wheels, isolated sevens, and capped strips,
together with seven disks around a seven. Here are the new disks.
Write the seven's rim as r, with indices starting at zero. In the last
three rows s is the rim of r₀, a six, starting at the seven in the same
orientation. A dot leaves the degree unspecified. Reversal reads the
whole disk in the opposite orientation.

| Disk | r | s | Boundary length | Starting constraint |
|---|---|---|---:|---|
| InnerFive | 56565.. | | 10 | omit r₂ |
| InnerSix | 56665.. | | 11 | omit r₂ |
| FarFive | 565665. | | 11 | unrestricted |
| FarSix | 566665. | | 12 | unrestricted |
| Fork | 665...5 | 75..56 | 10 | unrestricted |
| Bent | 66..565 | 75..56 | 11 | omit r₆ |
| Wrap | 665...5 | 756666 | 12 | unrestricted |

The [same reconstruction](../MettapediaFourColor/LocalPortTollGrow.lean)
grows each chart from one or two observed stars. A known triangle fixes
the start of the next row. Rotation fills out that row, with agreement
at every previously recorded vertex. The resulting chart also has to
pass the boundary and separation checks.

For four disks the exchange argument can start from every proper boundary
word. For the other three, start with a single actual colouring away from
the specified neighbour. Its restriction must fill the rest of the disk.
The [common disk law](../MettapediaFourColor/LocalPortTollDisk.lean) checks
this entrance and the full exit using the same rows. Each of the seven
disks still has a separate finite exchange check. The conclusion permits
recolouring actual exterior components. It need not extend the initial
boundary word unchanged.

There is one different obligation. When a six sees 5,6,5 consecutively,
the two end fives flank an edge joining two sixes. The [diamond
repair](../MettapediaFourColor/LocalPortBridgeNative.lean) takes a
colouring of a strictly smaller planar contraction. We use full planar
minimality here. In the [sphere result](../MettapediaFourColor/StraightIsolatedGain.lean)
based only on erased-neighbour colourings we explicitly exclude this
diamond.

#### Selecting the five pairs by hand

Use the graph of touching fives. Discard its isolated vertices.
Choose a vertex x with fewest remaining neighbours, and any neighbour
y. Keep their edge. [Delete x and y](../MettapediaFourColor/LocalPortTollPrune.lean)
and discard any newly isolated vertices. There is at most one such
vertex.

* If x has just one neighbour, two newly isolated vertices would,
  together with x, be three pairwise nonadjacent neighbours of y.
  Among any three places on a five-cycle two are consecutive.
* If x has at least two neighbours, both newly isolated vertices
  would previously have had exactly two, x and y. But then x had
  at least three, contradicting its choice.

Each selection costs at most three vertices. Thus fifteen participants
[supply five pairs](../MettapediaFourColor/LocalPortTollSelect.lean).
The argument works for every number of participants.

#### The remaining exchange

[TouchingRemaining](../MettapediaFourColor/StraightIsolatedResidual.lean)
restricts the persistent exchange question to maps with this whole
network and without the diamond above. It asks for strict gain **somewhere**
on the map. The witness may change arbitrarily many components. A local
repair of an arbitrary chosen pair would be a stronger demand.

The equivalence with `ResidualGain` goes through minimality. At a
hypothetical reference minimum we supply the five pairs, the contraction
exclusion, the signed state, the compatible openings and persistence.
An improvement there contradicts leastness. Gonthier and Werner's
combinatorial induction in Chris Emery's Lean port then returns to all
spherical maps. This does not claim that every spherical map without
a gain is itself minimal.

The [dependency audit](PlanarRepair.lean) checks the finite laws, their
geometric consumers and the conditional endpoints, including the
plane-drawing result. It requires the seven repairs and their recognition
proofs, the Euler bound and the actual diamond contraction on
the reference paths. It excludes the completed theorem and catalogue
checks. The outstanding problem is to rule out joint trapping in the
remaining geometry.

### Opening the exterior with nine remote pentagons

The [stronger theorem](../MettapediaFourColor/StraightFringeGain.lean)
allows **nine** fives outside a connected component of fives. The
setting is a bridgeless cubic sphere with simple internally
six-connected dual triangulation. The result gives a complete Tait
colouring and hence strict gain from any of the two-defect states.
Here is the extra geometry that supplies a starting colouring.

Delete a nonempty connected set T in the triangulation. Count only
fives outside T that have no neighbour in T. If there are at most
nine, the [exterior is four-colourable](../MettapediaFourColor/LocalPortFringeField.lean).
The exterior statement also applies when T contains vertices of
other degrees. It uses four common colours. The earlier threshold
of five remote vertices gave the stronger option of arbitrary lists
of size four.

Grow the deleted set by one boundary vertex at a time. At each step
the sum of turns on the remaining side is at least six. A remaining
vertex away from the boundary contributes at most zero, except for
a five which contributes one. The remote set can only shrink. On the
boundary write m for the number of remaining neighbours and r for
their number of runs. The contribution is 6 − m − 2r.

If every boundary turn were negative, there would be at most three
boundary vertices. Also each of them would have at least three
remaining neighbours, since r ≤ m. Look around one of them, x, from
a deleted neighbour.

```
               deleted
          b               a
             \         /
                  x
              . . . . .
```

The first and last remaining neighbours a and b each touch the
deleted set. They cannot be adjacent. There is a gap on one side
and at least one other remaining neighbour on the other side,
and every triangle is facial. Repeat at a. Its two distinct
boundary neighbours exclude b and at least one differs from x.
This [forces a fourth boundary vertex](../MettapediaFourColor/LocalPortFringeEnds.lean).

Thus some boundary vertex has nonnegative turn. It has at most
three remaining neighbours or exactly four in a single run.
Delete it and continue. On returning, the first case has a spare
colour. In the second, if all four colours appear in order A,B,C,D,
the A–C and B–D components cannot both connect the opposite positions
in the exterior. Switch one disconnected pair at one end. The
[restoration](../MettapediaFourColor/LocalPortFringeFour.lean)
is a route on the current graph with **all** earlier deletions. It
preserves the already constructed colouring on every surviving edge.

For the application take T to be the region reachable by moving a
vacancy towards the chosen opening. It contains the connected group
of fives. Use the actual field just constructed and move vacancies
to that opening. The turn and payment argument below supplies a
repair. If the group contains at most three vertices, Euler forces
exactly twelve fives and no vertex above six, so the existing
large-vertex theorem applies with a vacuous erasure condition.

The boundary argument is a short counting and separation proof.
The final colouring still uses the computer-checked disk repairs
described below. The general case with many remote fives is open.

### Bends in a connected group of pentagons

In the simple internally six-connected dual triangulation of a
bridgeless cubic sphere, mark a connected component S of the graph
of degree-five vertices. Write f for the number of fives outside S.
[The colouring and gain theorems](../MettapediaFourColor/StraightLevyGain.lean)
work for **f ≤ 5**, with arbitrary triangles, bends and branches.
There is no bound on size or on the other degrees. The field missing
one chosen vertex comes from peeling and moving the vacancy. In the
general obstruction we already have fields opening every edge.
[There](../MettapediaFourColor/StraightLevyResidual.lean), every
component with at least four members must leave **at least ten**
fives elsewhere.

Here is why a long chain of bends no longer costs one exception per
bend. At a vertex let m count marked neighbours and r count their
runs in cyclic order, with r zero for a full or empty circle. Let
T sum the turn 6 − m − 2r over marked vertices. Let F count outside
vertices completely surrounded by marks. Each such vertex adds six
to T when filled in. Write a for the number of marked vertices in
components consisting of just a triangle. Even for a union of
components, if the adjacent openings exist and no repair succeeds,
[the necessary inequality](../MettapediaFourColor/LocalPortLevyTest.lean)
is

```
T + 6F + a + 3f ≥ 36.
```

A connected group stays connected after filling. Its total turn is
at most twelve, or at most six when it is a proper part of the sphere.
An outside five cannot be completely surrounded by marks. Thus for
a connected group of four or more, f = 0 gives at most twelve on the
left and 1 ≤ f ≤ 9 gives at most 33. When f ≤ 5 there are at least
seven marks since Euler requires at least twelve fives overall.

#### Paying for a bend

Use half-units. A marked vertex with three consecutive marked
neighbours gives a repair. In the remaining cyclic patterns, charge
each mark six minus twice its turn.

| Marked neighbours | Turn | Required payment |
| --- | ---: | ---: |
| None | 6 | −6 |
| One | 3 | 0 |
| Two separated, a bend | 0 | 6 |
| Two adjacent, a tip | 2 | 2 |
| Three, a junction | −1 | 8 |

Waive the two for each tip of a detached triangle. On the link of
an unmarked hub h each consecutive pair of marks p,q has up to four
half-units to share. A mark with both flanks marked is internal.
The [payment rule](../MettapediaFourColor/LocalPortLevyEdge.lean)
can be read from either end of the edge.

* An internal p receives two. If p is a bend beside an end q, it
  takes four instead, or three at a seven.
* An end p beside an internal q receives two if q is a junction,
  with the extra requirement at a seven that pq belongs to a
  marked triangle. Otherwise it receives zero.
* In a run of two, each end normally gets two. A six pays zero.
  On sevens, eights and nines a discount reduces the payment
  to zero, zero and one respectively.

For the discount look at the gap y next to p. A missing common five
of p and y suffices. Otherwise y must have degree at least eight.
For h of degree eight or nine, also require that each common neighbour
of h and y shares a five with h. If y has degree eight require that
the reverse test fails. This last asymmetry prevents both sides from
claiming the same saving.

A junction is internal at both its unmarked neighbours. A tip outside
a detached triangle shares an edge with a junction and receives two
on its exterior side. For the [bend](../MettapediaFourColor/LocalPortLevyBend.lean)
write the link as h,q,Y,Z,r where only q and r are marked.
At h the bend receives four, and gets six if either flank is an end
(on a seven both would be ends). In the remaining case q and r are
both internal there. Seek the last two on the links of Y and Z.

An underpayment at Y means either a six or a seven with internal q,
or a deferral to Z of degree at least eight. The symmetric statement
holds at Z. A deferral rules out a short payment of the first kind
opposite it. Two deferrals force two nines by the asymmetric test,
so each gives one. Two short payments give a small
[repair](../MettapediaFourColor/LocalPortLevyRepair.lean).
The flanking fives and the extra marked neighbours at sevens matter.
Both sides use the same exterior colouring.

#### Why the hubs can afford it

A hub of degree d pays at most 6(d − 6), plus twelve for a full
circle. Every marked edge costs at most four, giving the rough
bound 4(m − r). The small degrees are where the geometry matters.

* A six cannot have three consecutive marks. A seven cannot have
  four. On a seven a triple costs at most six. For a central
  junction only one of its two edges in the triple can be in a
  marked triangle. For a central bend the split is three and
  three. A further pair gets both discounts. Two pairs separated
  by one gap get discounts on the facing ends.
* For degrees eight through eleven, a run of d − 3 already
  gives a repair. With g gaps we therefore have g + 2r ≥ 6.
  Since r ≤ g, the rough bound can exceed the budget only for
  degrees eight and nine with two gaps and two runs. Runs of
  lengths 3 and 3, or 3 and 4, give repairs. A pair beside the
  long run gets both discounts.
* Twelve and thirteen need the single-gap repair. Above thirteen
  even one gap suffices for the estimate. A full circle needs the
  extra twelve only as allowed by the same bound.

Summing gives at most 6P − 72 + 12F for P fives, by Euler.
Demand is at least 6(P − f) − 2T − 2a. Comparing gives the claimed
inequality. This counting argument is separate from the
computer-assisted checks of small disk exchanges, including the
broken runs, the two notched circles and the short bend. The
classical configuration certificates are absent from this proof.

### One connectivity test or two fixed moves

A decision about one component can depend on the far end of an arbitrarily
long tube. There is a second way to repair the same examples. Two fixed
instructions work for both inputs at every depth, without that decision.

**The fan.** Take a hub H with neighbours L, 2n consecutive petals of
degree five, R and M, in this order, with n positive. Remove H and the petals.
Each pair of petals sees a common side X and two posts A and B.

```text
outer      A --- X --- B
            \   / \   /
petals   c -- u --- v -- ...
              \   /
                H
```

Here c is the preceding petal or L. H sees the entire petal path as well
as L, R and M. The last petal is adjacent to R. Read the exterior in order
as L, A₀, X₁, A₁, …, Xₙ, Aₙ, R, M. We use a proper exterior with word
`01(31)ⁿ02`, up to renaming the four colours. Positions that name the same
vertex always receive the same colour.

**The exact test.** A move interchanges two colours throughout one
connected component of their induced graph in the remaining exterior.
[One move succeeds](../MettapediaFourColor/LocalPortStrideAxes.lean)
exactly when the component satisfies either of the following tests.

* A 0–3 component contains some but not all of L, R and the sides.
* A 1–2 component contains some but not all of the posts.

M is deliberately absent from the tests. To see the obstruction, put
0 and 1 in the lower pair and 2 and 3 in the upper. L and A₀ exhaust
the lower pair. This forces u into the upper pair. Together with X it
exhausts that pair, forcing v into the lower pair. Repeat. At the end
the last v, its post and R would form a triangle with just two colours.
This rules out even a long sequence of exchanges within those two pairs.
For the pairing 0–2 and 1–3, the path L–M–R and the path through the
posts and sides each stay connected. One switch just renames the relevant
colours. The same objection applies to an unsplit class in the last
pairing. The argument already works with H omitted.

Conversely, if a 0–3 component splits the indicated set, give H colour 1.
Either the two ends now differ, or some side now matches the common end
colour. The [pair transfer](../MettapediaFourColor/LocalPortPairedLaw.lean)
fills the row in either case. If a 1–2 component separates the posts, give
H colour 3. At the first change of post colour use the two post colours
in reverse order on the pair. Before that change put 0 on each second
petal, after it put 0 on each first petal. In both stretches give the
other petal the colour outside 0, 3 and its own post. This gives
[a single compatible filling](../MettapediaFourColor/LocalPortStrideExact.lean)
that leaves the entire exchanged exterior intact.

**Where to switch.** Test whether L reaches X₁ using 0 and 3. If it
does not, switch that component at L. If it does, the connecting path
shields A₀ from the remaining posts and M in the complementary pair.
Switch 1 and 2 at A₀. A [disk at the first petal](../MettapediaFourColor/LocalPortStrideRead.lean)
suffices for the separation. The [spherical theorem](../MettapediaFourColor/StraightStrideGain.lean)
reads the fan from the rotation and derives a strict gain from either
answer. It assumes the indicated exterior word. It leaves open how to
supply such a word or cover the other words in every residual map.

**Why the test can see arbitrarily far.** Fix four petals. Use octagons
W and Y with colours `01313102` and `20202313`. Repeat W,Y a total of
k+1 times, starting with the rim W of the hole. In each annulus connect
Yⱼ to Wⱼ and Wⱼ₊₁, with indices modulo eight. Two adjacent poles P and Q
cap the last Y. P sees the arc from 0 through 4, Q the arc from 4 through
7 back to 0. Put colour 0 on Q. Give P either 1 or 3. These two exteriors
of the very same graph differ only at P.

The 0–3 and 1–2 tracks run from Wᵢ to Yᵢ₋₁ and back to the next Wᵢ.
With P coloured 1 the posts join through P. With P coloured 3 both
ends and the two sides join through P and Q. In the first case L is
separate from X₁. In the second A₀ stays separate from the other posts.
Consequently no single choice of a root and a pairing works on both,
even allowing a root anywhere. Every edge increases layer number by
at most one. For any radius below 2k+2 the two fields agree throughout
that radius of the entire hole and rim. Thus a selector seeing only
this neighbourhood must fail on at least one of the two inputs.

**Two moves with no test.** At L use 0–1 or 2–3, whichever contains
the current colour. Then at R use 0–2 or 1–3, again in the current field.
The second component is computed after the first move.

| P | Start | After L | After R | H | Petal pairs |
|---|---|---|---|---|---|
| 1 | 01313102 | 10303012 | 30303032 | 0 | 12, 12 |
| 3 | 01313102 | 10313102 | 10313120 | 3 | 20, 20 |

The instructions are fixed. Carrying out a component exchange can
still take a long path. Lean checks the [finite simple graphs](../MettapediaFourColor/LocalPortStrideTower.lean),
[observation bound](../MettapediaFourColor/LocalPortStrideHorizon.lean) and
[two exchanges](../MettapediaFourColor/LocalPortStrideTwo.lean) at every depth.
Drawing the octagons as successive triangulated annuli explains the spherical
embedding by hand. The family theorem does not certify a rotation system or
internal six-connectivity for these examples. The finite colour and edge
checks on 23 vertex types use kernel evaluation. The [Micromath comparison](../../../tools/fourcolor/micromath/embedded#turning-at-the-first-change-of-post)
covers the local transfer with the same petal shared by adjacent pairs.

### Branches among the fives

Take the simple internally six-connected dual triangulation of a
bridgeless cubic sphere. Form the graph on its vertices of degree
five with all edges between them. Choose one connected component S.
Count f fives outside S and t vertices of degree two **in S**.
[The colouring theorem](../MettapediaFourColor/StraightRayGain.lean)
gives an actual Tait colouring under the two inequalities

```
f ≤ 5                 f + t ≤ 11.
```

There is no bound on large degrees, the number of large faces,
or the number of junctions in S. Triangles in S are allowed.
For example, if the graph of fives is connected and every member
has one or three neighbours in it, both counts vanish.

#### Counting endpoints

Mark S. At a hub of degree d at least six, a marked position on
the link scores one if it starts three consecutive marks in **either**
direction. Starting in both directions still scores one.
A score above 2(d − 6) gives a row of d − 3 consecutive marks.
Indeed, each site pays at most once, so an overloaded hub has d ≤ 11.
Begin the reading with a scoring triple. If the first and last gaps
are at distance at most two along the rest of the reading, the arc
after the last gap suffices. Otherwise the gaps cut the circle into
two intervals of lengths a and b at least three. Count the left gap
in each interval and exclude the right gap. An interval of length a
scores at most 2(a − 3).

* For three, the two inner sites cannot start a triple.
* For four, the middle site cannot start one.
* From five on, even a − 1 is small enough.

The [interval bound](../MettapediaFourColor/LocalPortRaySpan.lean)
then gives a total at most 2(d − 6). No search is needed.

Write P for the number of fives. Euler gives total capacity 2P − 24.
For each five p, let N(p) count the **distinct** hubs at which p
scores. It suffices that the sum of the shortages below two is less
than 24 plus the sum of the surpluses above two. This
[more general criterion](../MettapediaFourColor/LocalPortRaySupply.lean)
also works for other marked sets if we can open the selected hub.

#### Why the branches pay

A marked vertex with three consecutive marked neighbours already
gives a small repair. Otherwise every branch q, meaning a vertex
with at least three marked neighbours, has no two consecutive
unmarked neighbours. An unmarked h next to q therefore sees a
marked triple through q. In particular every marked p joined to q
scores at each unmarked third vertex of the two faces on pq.

For each p in S choose a neighbour q with at least two neighbours
in S. Such a q exists since S has at least seven members. If every
neighbour in S were a leaf, p and its neighbours would exhaust S.

* If q is a branch, at least one of the two faces on pq has an
  unmarked third vertex. When the other has a marked corner r,
  the opposite face on pr supplies a **different** place if r is
  a branch. Otherwise r has degree two in S and can pay for the
  missing place.
* If q has just two neighbours p and r in S and these are
  nonadjacent, the short arc between them on q's link has one
  unmarked middle vertex. The triple through q scores there.
  Charge the other place to q. If p and r are adjacent, either
  r is a branch and gives a place, or both q and r have degree
  two and each can be charged once.

Thus p's shortage is bounded by the number of its neighbours of
degree two in S. [Summing](../MettapediaFourColor/LocalPortRayTwos.lean)
counts each such vertex twice. The f outside vertices cost at most
two each. The total is at most 2(f + t), strictly below 24.

The connected group with at most five fives elsewhere supplies
a colouring missing the selected hub by the earlier peeling and
vacancy transport argument. The proof uses that single exterior
for the crown or row repair. The finite repair checks remain
computer-assisted. The [Micromath selector](../../../tools/fourcolor/micromath/embedded/ray_selector.py)
checks actual start positions separately.

In the general residual, an opening is already available on every
edge. Mark **all** fives, without a connectivity assumption. Count
a vertex as stalled if every marked neighbour has fewer than two
marked neighbours. [A surviving obstruction](../MettapediaFourColor/StraightRayResidual.lean)
needs at least twelve stalled vertices and vertices of induced
degree two combined, counting both roles if they coincide. It
also satisfies the full shortage inequality in the opposite direction
and the bounds for transfers through sixes below. This leaves cases
with many separated fives or long chains of degree-two vertices.

### Passing charge through a six

Take the simple internally six-connected dual of a bridgeless cubic
sphere in the residual problem. Call degrees five and six *fives*
and *sixes*, and degrees at least seven *large*. Count two things.

* E counts edges joining two fives, once each.
* S counts vertices of degree seven, eight or nine that touch both
  a five and another large vertex.

[The colouring theorem](../MettapediaFourColor/StraightRelayGain.lean)
gives a Tait colouring whenever

```
4E + 7S < 60.
```

It needs either `EraseLow` (a proper exterior after deleting any
low neighbour of a large vertex) or the geometric condition
`¬ CrowdedHigh`. The residual's single-zero flows already give
`EraseLow`. The proof permits arbitrarily many large vertices and
arbitrary degrees. For instance, with no adjacent fives, eight
vertices of the stated kind are allowed. With no such vertices,
fourteen edges between fives are allowed. The strict inequality
does not settle the equality case.

#### Why the two counts suffice

Work in tenths of a unit of curvature. Euler gives the fives 120
more than the total capacity 10(d − 6) of the large vertices.
If the existing small repairs all fail, the following transfers
assign at least ten units per five.

1. A five touching one large vertex pays it ten. Call this five
   private. A five touching more pays five to each.
2. A five touching none uses its five neighbouring sixes. At
   each of them it pays two to the sole large neighbour, or one
   to each if there are several. The [bare-five rules](../MettapediaFourColor/StraightBareCount.lean)
   ensure the routes exist.
3. At a large vertex a, a position on its rim normally costs at
   most two in indirect payments. Beside a private five p it
   costs zero. Read the five neighbours of p in order as
   a, x, u, v, y. Take a discount of two on the x side when
   neither x nor u is a five, and likewise on the y side when
   neither y nor v is a five. Each missing discount has its
   [own five neighbour](../MettapediaFourColor/StraightRelaySides.lean).
4. What if a six z gets **both** discounts? Its net cost has
   to be at most −2. The [opposite vertex](../MettapediaFourColor/StraightRelayGap.lean)
   b on the link of z is large. Indeed z needs a second large
   neighbour and the other positions are all accounted for.

```
link of z       a   p   u   b   v   q   (a)
degree         7+   5   6  7+   6   5
transfer        +----------->
```

Move two from a to b via z. The [uniqueness and clearance proof](../MettapediaFourColor/StraightRelayAccount.lean)
identifies a single sender and receiver at z and shows that both u
and v have zero indirect load at b. In particular these transfers
can be made all at once. For a rim with no fives, let L be the
indirect load at a position and let s be two when L is zero and
zero otherwise. A full load has an empty neighbour. Thus
3L + 2s ≤ 4 + s(left) + s(right). Summing cancels the s terms,
so even a seven has room.

For a rim with fives begin with 2d. Each private five adds eight
and can claim two discounts of two. Each shared five adds three.
Each large neighbour saves two. For a first bound charge four for
each run of fives, counting a run by its last position. Restore
four for each edge within a run, including the closing edge on
an all-five rim. Count losses from unavailable discounts separately.

* There are at most ⌊d/2⌋ run ends. At a nine touching no other
  large vertex, four ends would force four alternating fives in
  seven places and allow the nine-rim repair. An isolated seven
  has no rim fives and an isolated eight has at most one.
* After putting aside the edge costs, only the S vertices can
  exceed their capacities. The respective maxima are 14, 10 and
  2 for degrees seven, eight and nine.
* Each edge between fives costs at most eight in total. Charge
  two at either endpoint for each large vertex on a triangle
  containing that edge. A private endpoint pays this at most
  once and can also lose one discount. A shared endpoint can
  pay on two triangles and loses no discount.

[Counting both endpoints](../MettapediaFourColor/StraightRelayPairs.lean)
and [summing the budgets](../MettapediaFourColor/StraightRelayEuler.lean)
gives 120 ≤ 8E + 14S. The sharper version retains the actual
excess at each small rim and the spare capacity above degree
nine. Lean's `partners` is 2E. [The residual implication](../MettapediaFourColor/StraightRelayResidual.lean)
keeps the sharper bound and all the original opening and
persistence hypotheses. The transfers only redistribute charge.
The underlying small disk repairs still use computer-checked
finite arguments. A universal improvement in the remaining
geometry is open.

### A path of pairs as a single constraint on its exterior

Suppose a path from a to b passes through successive pairs of
vertices. Within each pair, the two vertices see the same hub and
the same side vertex. Any additional neighbours off the path have
the hub colour. For a fixed exterior, each pair therefore has the
same two forbidden colours at its two vertices. These colours may
change from pair to pair.

```
      h           h'
     / \         / \
a---u---v-------u'--v'--- ... ---b
     \ /         \ /
      x           x'
```

[The rule](../MettapediaFourColor/LocalPortPairedLaw.lean)
is exact when the two forbidden colours of each pair differ.
Write A and B for the end colours. Extension is possible precisely when

* A differs from B, or
* some pair forbids A.

If the incoming colour is allowed, the first vertex must take the
other allowed colour. The second must reproduce the input. If the
input is forbidden, give the second vertex an allowed colour different
from B and give the first vertex the other allowed colour. Once the
output differs from B, the same recipe keeps it different all the way
to the end. With no change possible, the last edge decides. The recipe
still suffices if some forbidden colours coincide, with the extra
freedom left unused.

[Reconstruction](../MettapediaFourColor/LocalPortPairedGraph.lean)
writes both vertices of every pair into the original graph and checks
each edge. An [arbitrary network](../MettapediaFourColor/LocalPortPairedNetwork.lean)
can share hubs, side vertices and terminals. The internal sites are
disjoint. Each test must pass on **one and the same exterior colouring**.
This also applies after an exterior sequence of whole component
exchanges, with the wiring conditions checked in the resulting field.

There is a [restriction on a failed repair](../MettapediaFourColor/LocalPortPairedLink.lean).
Suppose the given colouring fails, as does every single component
switch on the exterior. Both ends have colour A. Choose any colour C
different from A and absent from the hubs. Switch A and C on the
component of the first end. It misses every vertex with a hub colour.
Since the path still fails, the other end also changed to C and no
side vertex retained C. Both ends and **all** the original C side
vertices therefore lie in that one component.

An even row of fives around a hub has this wiring if the alternating
outer posts, including both extreme posts, have the hub colour.
The rule does not supply that colouring or prove escape from every
component obstruction. [Micromath](../../../tools/fourcolor/micromath/embedded#transmitting-a-colour-through-five-successive-pairs)
checks the step with arbitrary inputs and composes it across five pairs.

### Selecting one opening before seeing any colours

Fix which vertices are isolated for exterior switches. In a class
that cannot finish, X(e) counts complete labelled assignments that
are proper except at e. Endpoints of e have the same colour. Keep
the **same class** when comparing two edges.

Read the neighbours of a six h as y,x,v,c,d,w, with y and x fives
and v a six. Use the four centres y,x,h,v among the isolated vertices.
Write T = X(hx) and Z = X(hd). At v let A and B be the counts on
the two spokes opposite h and x. The [two sixes](../MettapediaFourColor/LocalPortTwoSixes.lean)
give an exact equation.

```
2 X(hv) = 2T + Z                 at h, using the adjacent fives
  A + B = X(hv) + T              at v, using X(xv) = T
2(A + B) = 4T + Z
```

The same inequality 2(A + B) ≥ 4T + Z survives if we approach h
and leave v by paths on which counts cannot decrease. The fork at
a seven also gives this inequality with Z = T. Call the edge counted
by Z the source. It may lie outside the set of inputs.

Take a finite nonempty set of inputs, each with a rule whose two
exits stay in the set. Choose a [minimal such subset](../MettapediaFourColor/LocalPortCirculation.lean)
using geometry alone. Choose any rule internal to it. In a class
that fails, the inputs having maximum count still form a closed set.
Indeed both exits at a maximum must be maxima, and Z must vanish.
By minimality every input is a maximum. So even the rule we chose
**before** knowing the class has Z = 0. An actual opening at its
source contributes at least one, a contradiction. This proves
[repair from every start there](../MettapediaFourColor/LocalPortCirculationGain.lean).

To test this on fives, allow travel along adjacent fives and across
a six between opposite pairs of fives. Delete a candidate if it
cannot reach a rule with both exits still among the candidates.
Deletion removes destinations only. The paths used for travel remain
available. A closed subset survives every such deletion. Its absence
is [equivalent to a complete deletion order](../MettapediaFourColor/LocalPortDeletionOrder.lean).
In a reference minimum the [at least fifteen entrances](../MettapediaFourColor/LocalPortEntryOrder.lean)
must admit this order. The order alone gives no repair.

### An alternating rim of arbitrary length

Follow one rotation around o. Require the neighbours to alternate
between degree five and degree six. Across each rim edge the vertex
of the other triangle must have the degree of the **second** rim
vertex in this orientation. Isolate the rim and those outer tips
for the switches.

```
           h(6)       b(5)
           /  \       /  \
        x(5) -- v(6) -- u(5)
           \     |     /
                 o
```

The preceding outer five and x form the adjacent pair at h. Around
v the order is h,x,o,u,b and one more neighbour. These orders
[follow from the triangles](../MettapediaFourColor/LocalPortBelt.lean).
Put T(x) = X(ox). Both exits at v have count T(u) because u and b
are adjacent fives. Thus **4T(x) + X(hd) ≤ 4T(u)**, with d opposite
x at h. Adding around the rim cancels every T, so each X(hd) is zero.
An opening at any one of these sources must therefore admit a
[complete repair](../MettapediaFourColor/LocalPortBeltColour.lean).
The proof uses no bound on the number of switches. It gives
[strict improvement](../MettapediaFourColor/LocalPortBeltGain.lean)
in the graph with the stated dual geometry and one-zero flows.
Universal supply of a successful opening remains open.

## What a disk tells its neighbour

Fix a proper four-colouring of a triangulated disk and a nonzero
difference `a` in the Klein group. The two pairs of colours differing
by `a` are the two layers. Mark the gaps on the rim at transitions
between layers. As in the noncrossing matching method of Robertson,
Sanders, Seymour and Thomas, the gaps are paired. Here the pairing is
read directly from the spherical map and the named colouring.

A pair cuts off a rim interval. Its indicator extends over the disk
with a constant value along every edge staying in one layer. To see
what returns at the other end, give each vertex one more bit, also
constant along those edges. Read the two extra bits on each crossing
edge in shore order. In each triangle the two readings cancel, since
vertices in the same layer have both bits in common. Thus the same
two readings return at the paired gap, in reverse rim order. Taking
the extra bit to mark a component proves that the very same two
components return. Taking it from another interval proves uniqueness
and noncrossing.

* A switch mask on the rim is legal exactly when its changes occur
  at paired gaps, at both ends or neither. Remove pairs of changes by
  adding their interval indicators modulo two. What remains is constant.
  This constructs an extension of every legal mask.
* Flip all components touched by ones in the mask. This preserves the
  layers, so repeating the construction undoes it. It even preserves
  the number of named exterior colourings in each class with the
  specified diagram before and after the change.
* Two disks can share a seam. A mask works on their union exactly
  when it works on both sides, provided the seam lists every vertex
  incident on both. The lifts agree on the seam and together select
  whole components, including those crossing it many times.

[Exactness](../MettapediaFourColor/LocalPortExact.lean),
[gluing](../MettapediaFourColor/LocalPortJoin.lean) and
[counting](../MettapediaFourColor/LocalPortBalance.lean) apply at a
fixed difference. Changing the difference requires reading the new
diagram on the current witness. The three partitions of the
colourings by diagram must give the same total at each word. These
equations are necessary conditions. An abstract solution need not
come from a map.

For [an actual open face](../MettapediaFourColor/LocalPortFaceClass.lean)
of arbitrary size, give a word weight equal to its number of witnesses
in the starting Kempe class. An opening is accessible exactly when
some positive word omits a colour away from that position. Omitting
a colour on the whole rim is equivalent to finishing at the original
mark by opening the face. Up to six sides this is also equivalent to
escape by a tour of single openings. The resulting colouring gives
strict progress in the original order. Finding such a word in some
supplied class on every residual map is open.

## When five sites act like a pentagon

Fix one colouring of a disk. Call an edge *forced* if its ends
differ throughout the reachable class. It can safely be drawn in
the abstract graph. Indeed, in each colouring the two ends lie on
the same two-colour component, since otherwise flipping one would
make them agree. Adding any collection of these edges leaves
every component and every flip at every reachable colouring
[unchanged](../MettapediaFourColor/LocalPortForced.lean).
The added edges need not be edges of the original drawing.

Suppose five sites in circular order see all four colours in
every reachable colouring. If the word were A A B C D, B and D
would have to be linked. The chain through C would also have to
reach an A. These two paths would cross. So all successive sites
differ, even across a gap in the original rim. This gives five
forced edges.

The resulting pentagon has no forced diagonals. In A B A C D the
chain B–D keeps the first A disconnected from C. Flip that A's
component to bring the two C's together in colour. This shifts
the repeated pair by three places modulo five. Within four flips
any specified diagonal can carry equal colours. In particular
the five sites are distinct, and the graph of forced edges on
them is [exactly the five-cycle](../MettapediaFourColor/LocalPortPentagonClose.lean).
A centre joined to all five cannot be coloured from this class.

Here a virtual pentagon means precisely five sites in circular
order using all four colours throughout one class. Label positions
from zero. Access allows exchanges on the disk with the central
vertex removed, then reinsertion at the indicated opening.

| Rim size | Restriction on access | Equivalent virtual pentagons |
| --- | --- | --- |
| [6](../MettapediaFourColor/LocalPortPentagonSites.lean) | 5 inaccessible | 01234 |
| [7](../MettapediaFourColor/LocalPortPentagonSites.lean) | 5 and 6 inaccessible | 01234 |
| [8](../MettapediaFourColor/LocalPortOctagon.lean) | confined to 0 and 4 | 01234 and 45670 |
| [9](../MettapediaFourColor/LocalPortNonagon.lean) | confined to 0 | 01234 and 56780 |

The first two rows follow since the omitted sites form a clique.
The last two use finite word checks in Lean's kernel. For eight
sites a colour absent from the first window must occur at 5 and 7
if no other opening is available. The [two-cut rule](../MettapediaFourColor/LocalPortEight.lean)
checks the remaining choices. For nine sites name the first two
colours 0 and A and name the omitted colour C. The first window
has eight possible walks on 0, A, B. The [three-gap test](../MettapediaFourColor/LocalPortNine.lean)
checks the proper continuations of those walks. Choose a difference
and a gap after 0, 4 or 8. Allow every return crossing the layers
in the opposite direction. At most three interval exchanges
suffice to free a colour away from site zero. Each exchange can
require several whole-component flips. These bounded word checks
are the computer-assisted part of the argument.

There is always an [alternative opening](../MettapediaFourColor/LocalPortAlternative.lean)
away from any one site on rims of size four through eight. First
free a colour on the first four sites by uncrossing opposite pairs.
Insert one site after the fourth, and the rest at the end, to make
nine sites without using that colour on the new ones. The longer
strategy [projects](../MettapediaFourColor/LocalPortProjectTurn.lean)
to the original disk. A pair within one inserted block changes
nothing on the original rim. Otherwise use the original disk's
return and find the corresponding turn in its expanded block.
No independent choices of exterior colourings are made.

These results describe where a defect can travel. To finish one
still needs a class that omits a colour on the entire rim, or a
different reduction. The virtual edges alone give no smaller map.

## Filling many pentagons in one exterior

Consider one virtual pentagon. Protect its two ends and all rim
positions on the arc from the last end back to the first, outside
the other three selected sites. Name the end colours 0 and 1. There
are [ten possible words](../MettapediaFourColor/LocalPortTen.lean).
The following five moves, then the same moves with 2 and 3
interchanged, visit all ten. The interval ends are zero-based.

    word      ends    exchange strictly between the ends
    01231     0,3     1 and 2
    02131     1,3     0 and 1
    02031     1,4     0 and 3
    02301     2,4     0 and 2
    02321     0,2     1 and 2
    01321

**Why one component suffices.** The two interval ends have singleton
colours on the pentagon. They must be linked by their two colours
or flipping one component would erase a colour. The inner site or
sites use the complementary pair. When there are two, their forced
edge puts them in one component. This component cannot meet any
protected site or selected site outside the interval by
[noncrossing](../MettapediaFourColor/LocalPortShield.lean).
Flip it. The selected readings advance by one step, even when
the five sites have gaps. Other interior colours can change.

**Why the counts multiply.** For a given step the root and colour
difference are prescribed. Applying that very operation twice is
the identity. The step therefore injects the set of whole reachable
colourings with one reading into the set with the next reading,
with the protected readings fixed. Ten injections around a cycle
give [equal counts](../MettapediaFourColor/LocalPortRefill.lean)
by finiteness. Only the readings need to return after ten steps.

Now take any finite collection of these windows, each protecting all
selected sites of the others. Shared ends are allowed. Prescribe
a legal word at each window, retaining the initial end colours.
[Fill one window at a time](../MettapediaFourColor/LocalPortWindows.lean).
Every prescription is realized in the same exterior class. With the
jointly protected readings fixed, the number of complete named
colourings is [a positive multiple](../MettapediaFourColor/LocalPortWindowCount.lean)
of `10^m` for `m` windows. Each vector of words has equal weight.
This is a statement about joint witnesses, independent of how many
sequences lead to a witness.

**Two applications.** In the confined eight- and nine-site cases
above the two windows cover the rim. A centre can be inserted at
opening 0 exactly when its colour occurs just once in each window.
Six of the ten words pass at a specified end. Thus 36 of every
100 colourings with the protected readings fixed
[admit that opening](../MettapediaFourColor/LocalPortSharedEnd.lean).
On the octagon two words per window pass at both ends, so four of
every 100 admit both choices, 0 and 4, using the very same exterior.
These give alternative four-port fields. The counts supply choices
inside the class, while an extension with no opening remains excluded
by the four colours on either pentagon.


### An eight-step loop with an extra entrance

Consider adjacent sixes `h,j` whose common neighbours `x,y` are fives.
This is the two-triangle capped strip R004 of Robertson, Sanders, Seymour
and Thomas. The [earlier strip audit](../../../tools/fourcolor/classical/capped-triangle-strip-audit.json)
checks the catalogue correspondence by program. Here is a different
way to repair this shape. It illustrates how a conflict between two
routes can force a successful colouring.

**Geometry.** Write positions 0 through 7 in order on the outside.
The four inner vertices see the following positions and each other.

    vertex    outside    inside
       h        012       x j y
       x        234       j h
       j        456       y h x
       y        670       h j

In particular x and y may share a colour. The
[rotation proof](../MettapediaFourColor/LocalPortBridgeRows.lean)
starts at any six with consecutive neighbours of degrees 5,6,5.
Facial triangles and the four-cycle chord condition give
[eight distinct positions](../MettapediaFourColor/LocalPortBridgeDistinct.lean).
Contract h to its alternate neighbours j,0,2. These neighbours
are independent. The [smaller map](../MettapediaFourColor/LocalPortBridgePin.lean)
is supplied by the disk contraction theorem. Its colouring gives a
colouring off h with all three neighbours tied. If the remaining three
neighbours have a repeated colour, give h a missing colour. Otherwise
name the common colour 0 and the colours at 1,x,y respectively 1,3,2.

**The counting argument.** Remove the four centres, preserving every
other edge. Stay in the Kempe class of this one exterior colouring.
Suppose no reachable word can be filled. Write m(w) for the number of
actual labelled colourings in this class reading w. At a fixed nonzero
XOR difference, subdivide m(w) by the matching of return gaps.
A mask which the matching permits can be exchanged reversibly within
that subdivision. If every matching present at w permits the mask
sending w to v, then m(w) ≤ m(v). Around a loop all inequalities
are equalities. Thus **each return matching occurring at the end of
a step already occurs at its beginning**, for that step's difference.
This is the [one-way entrance lemma](../MettapediaFourColor/LocalPortOneWay.lean).

Here are the first four steps. Apply XOR to the indicated positions.
The second half is the same rule with position i replaced by 2−i
modulo 8 and colours 0 and 2 interchanged. This interchanges
differences 1 and 3. It fixes difference 2. A gap i becomes gap 1−i
modulo 8.

    word      XOR    positions    result     extra checks
    01203121   1         35       01213021   36/1 41/2
    01213021   2          7       01213023   61/0 72/0
    01213023   1       4567       01212132   32/1 34/1
    01212132   2          4       01210132   46/0

The last step of the reflected half takes `01203101` to `01203121`
by XOR 2 at position 6. An extra entrance to the same word is

    01023101   2        236       01203121   10/3

If the entrance occurred, its return matching would also occur at
`01203101`. So that word could use the entrance mask 236 too. The
result `01023121` fills with `(h,j,x,y) = (2,0,1,3)`. This contradicts
the assumed failure. The [loop proof](../MettapediaFourColor/LocalPortBridgeLoop.lean)
checks both halves explicitly.

**How to check a row.** Gap i follows position i. Split the four
colours into the two pairs interchanged by the XOR. A turn is a gap
between pairs. The proposed mask changes only at turns. To forbid
the mask a return must pair a change i to a non-change j. Test
only opposite turn directions. Flip the interval between these gaps,
excluding its lower endpoint and including its upper endpoint.
It fills immediately except for the annotated cases `ij/l`.
For these, consider every possible partner of turn l, with the opposite
direction, disjoint from i,j and without crossing ij. Either the
second interval alone or both intervals together fill. To test a
filling, list colours absent on 012 and 456, choose distinct h and j
from those lists and check that 234 and 670 each miss a colour
outside that pair. The [two-return test](../MettapediaFourColor/LocalPortChallenge.lean)
allows all components away from the boundary to vary.

**Getting to the entrance.** The short lists forced by the tied
neighbours leave [five starting words](../MettapediaFourColor/LocalPortBridgeSeeds.lean).
Two lead to the extra entrance.

    01012313   1       4567       01013202
    01013202   3        357       01023101   30/1 50/1 61/0 70/1
    01021231   1          4       01020231
    01020231   3        456       01023101   30/1 61/0 67/5

For the remaining three, ask for a partner of just one turn i.
Use the same interval test, accepting the next word in the table
where one is shown, as well as an immediate filling.

    word      XOR    ask i    next word    extra checks
    01012131   1       3      01012031     36/4
    01012031   2       0      01032031     01/2 03/1 07/2
    01032031   1       2      01023031
    01023031   3       0      fill         01/2 03/1 07/1
    01021213   1       2      fill         25/3
    01021313   1       2      fill         25/3

The finite return and colour tests use Lean kernel computation.
The [escape theorem](../MettapediaFourColor/LocalPortBridgeEscape.lean)
lifts the positive count to a route from the same starting colouring.
The [refilling proof](../MettapediaFourColor/LocalPortBridgeRestore.lean)
leaves the resulting exterior untouched. The
[native exclusion](../MettapediaFourColor/LocalPortBridgeNative.lean)
uses full planar minimality for the smaller colouring. The eight
steps are a loop of boundary counts. They give no bound of eight
on the number of physical exchanges. The argument does not assume
that every one-edge opening supplies the three tied neighbours.
Classical coverage and certificate counts are unchanged.

### When an opening cannot move

Imagine walking the one uncoloured edge around a face. A slide
keeps the punctured disk colouring. A switch may change this whole
colouring, with the mark staying put. A disk colouring admits a
mark at i if a colour is absent from all positions other than i.
When the rim uses four colours, the marks are exactly the positions
whose colour occurs once.

The [disk description](../MettapediaFourColor/LocalPortTourProjection.lean)
is exact at **every** rim length. A stage is a pair of proper disk
colourings with three properties.

1. For some nonzero difference a the same disk edges have difference a.
2. On the rim only one of the pairs of colours differing by a changes.
3. At least one position can be used as the mark at both ends.

To see why these suffice, choose a shared mark. If a centre colour
from the untouched pair works at either end, use it at both ends.
Otherwise both required centre colours are in the changed pair.
In both cases the spokes of difference a stay the same. The
[fixed matching walk](../MettapediaFourColor/LocalPortCommonOpening.lean)
therefore realizes this stage. Slide between stages. In the other
direction integrate the edge field at a fixed mark and decompose
the walk into whole vertex switches. Each switch gives such a stage
on restriction. The statement includes the exact initial and final
fields and allows different numbers of steps in the two descriptions.

**Seven sides.** Starting at any legal opening, either that is the only
position a tour can visit, or it can visit at least four positions.
The alternate destinations can require different continuations.

Here is a short check. Suppose at most three positions are visited.
Every reachable rim then uses four colours. Seek the closest two
simultaneously available positions among all reachable words. Start
the numbering at the first one, so their distance is 1, 2 or 3.
Name the first three colours 0,1,2. They are distinct since 0
occurs once. The last four positions each have two choices.
[Keeping only words with the indicated singleton](../MettapediaFourColor/LocalPortSevenWords.lean)
leaves the five rows below.

A request `a/i` takes gap i (just after position i) for the split
{0,a} against the remaining two colours. Its partner is an oppositely
directed crossing of that split. In the interval between the two gaps
choose **one** of the pairs and swap its colours. The
[half-interval lemma](../MettapediaFourColor/LocalPortHalf.lean)
implements this on whole components if the old and new marks have a
common choice. The table gives the choice for each possible partner.
For example `3x` means that when the partner is gap 3, swap the pair
excluding 0. The suffix `o` swaps the pair containing 0.

    dist  word     request   response     new position
     1   0123232     2/0     1x 3x 5o       3 or 6
                     3/0     2x 4o 6o       2 or 5
     2   0121313     1/1     2x 4x 6o       4
         0123131     3/0     2x 4o 6o       5
     3   0123121     2/2     1o 4x 6o       4
         0123212     2/0     1x 3x 5o       6

Each response either gives the indicated option, omits a colour
altogether, or gives a closer pair. For instance, for 0123232 with
2/0, return 3 changes the word to 0321232, with positions 0 and 3
available. At distance two, request 2/2 with responses 1o 6x interchanges
the two rows or omits a colour. At distance three, use 3/3 with
2o 6x. So in each case there are four reachable positions, contradicting
the supposition. With no simultaneous pair a slide can never change
the mark. These [small tests](../MettapediaFourColor/LocalPortSevenMoves.lean)
are checked by kernel reduction and combined in
[one or four](../MettapediaFourColor/LocalPortSevenVisits.lean).

**What the exceptional case means.** Of the five possible words with
a lone singleton at 0, the two 0121323 and 0123123 admit 2/0 with
responses 1x 4x 6o, which give a pair or omit a colour. This leaves

    0123132  <-- 3/6 -->  0123231  <-- 2/6 -->  0123213

The left exchange uses 0o 3x 5x, the right uses 0o 2x 4x. Every
response which stays in the three words traverses the indicated
link. Thus all three words are realized in the same class. Each
of the triples 123 and 456 of *positions* uses all three remaining
colours. Equivalently, on the triangulation with just the marked
edge deleted, its ends stay equal and the two pairs 13 and 46
stay unequal under all Kempe changes. The converse follows because
each triple must then be rainbow, leaving no first slide off 0.
The [two-chord criterion](../MettapediaFourColor/LocalPortSevenChords.lean)
allows virtual chords as well as actual edges.

When this occurs at **both** incident heptagons, every trajectory
combining switches, slides and reversals stays at the same undirected
edge and retains exactly its fixed-mark class. A
[68-vertex example](../../../tools/fourcolor/micromath/embedded/port_heptagon.py)
demonstrates the distinction between such trajectories and moves
which open the entire disk. It has separating triangles.

**Choosing a start.** At a seven-sided face of a reference minimum,
pick any adjacent positions and number them 6 and 0.
[Contract the centre with neighbours 1,3,5](../MettapediaFourColor/LocalPortSevenNative.lean).
These are independent by faciality of triangles. Full minimality
colours the smaller planar map. On the resulting disk, either a colour
is missing or sites 0,2,4,6 use three colours, repeating one. Since
6 and 0 differ, at least one of them is a singleton. There is also
another singleton. Thus at least one of the prescribed
positions supplies a start with at least four destinations. The argument can be used
for every adjacent pair. The starting field may depend on the pair.
Reaching a destination does not guarantee completion there.

### Leaving a confined heptagon

Suppose ordinary tours cannot move the opening at 0. Choose either
neighbour in advance. The following extra operation suffices to
reach a field at that neighbour from which ordinary tours visit
at least four positions.

**Handoff.** Temporarily omit both edges. In the triangulation swap
the colours of the whole two-colour component through the centre,
then restore the old edge. Only the new edge stays open. The
[support test](../MettapediaFourColor/LocalPortMoveGap.lean) is simple.
Write a for the nonzero difference of the two colours. The edges of
difference a together with the gap are exactly the edges whose two
ends belong to the same half of the split. This entire set is
preserved. It can branch at the gap. The
[two-opening theorem](../MettapediaFourColor/LocalPortCarry.lean)
allows fixed-support exchanges at the new mark to obtain the
specified field. A handoff enlarges the moves available on a tour.

**Choose position 6.** Fixed-mark exchanges give 0123132 by the
three-word argument above. Use split 2 and gap 0. Return 1 would
permit 0323132, with both 0 and 4 open. Hence the return is 5.
The interval 1 through 5 contains just one member of the pair
{0,2}, at site 2. Its [whole component](../MettapediaFourColor/LocalPortSpot.lean)
in the disk therefore meets no other rim site. Change that 2 to
0 and the centre from 0 to 2. This gives 0103132 with mark 6
while preserving the whole support.

Now request split 3 at gap 6. Return 0 gives 0130102 with 2 and 6
open. Return 5 gives 0103131 with a missing colour. Return 3 is
especially useful. First swap the half containing 0 to get 0103102
with 3 and 6 open. Slide to 3. The [same separator](../MettapediaFourColor/LocalPortTwiceAt.lean)
still works, so swap the other half to get 0103201 with 3 and 4
open. Thus the new class hits {2,3} and {2,4}. It has at least
four positions by the earlier dichotomy. Reflection gives the
[other choice](../MettapediaFourColor/LocalPortSevenHandoff.lean).
Both conclusions use the original field, with different continuations.

**Supply.** Call a position mobile if some start there can tour at
least four positions. Tours are reversible, so every position visited
from such a start is mobile. Suppose each edge has an opening. A
nonmobile position then has two mobile neighbours. Three nonmobile
positions would have cyclic spacings 2,2,3. Start at the first of
the two successive spacings of size two. The handoff to position 6
reaches 2 or 4, a contradiction. Thus
[at least five positions are mobile](../MettapediaFourColor/LocalPortFiveEntries.lean).
The [native application](../MettapediaFourColor/LocalPortFiveMobile.lean)
uses just the one-defect supply from minimality. It needs no
contraction to choose the entries. The five starts can have different
fields. A general proof that some such route finishes is still missing.
