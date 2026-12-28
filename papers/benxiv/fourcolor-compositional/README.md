# Compositional Four Colour: proof plan and current results

Updated 28 December 2026.

## What is covered?

The [source theorem](../../../lean/fourcolor-classical/MettapediaFourColor/ShortBoundaryNineLarge.lean)
colours every finite connected simple spherical triangulation in which
at most nine vertices have degree above six. Their degrees are unrestricted.
The [assembly](../../../lean/fourcolor-classical/MettapediaFourColor/ShortBoundaryMixedPieces.lean)
allows this test or a weighted neighbourhood cover in each maximal piece
after splitting at clique separators of at most three vertices. Small
pieces, pieces with even degrees and recognized capped antiprisms can
be mixed into the assembly.

* [Pages 3–7](../goertzel_4cp.pdf#page=3) explain the degree budget,
  why the two sides of a pentagon agree, and why the embedding
  supplies a repair. With one high vertex of degree d, there are d+6
  pentagons but just d directions to assign them to. A direction used
  in two ways leads to a wheel we can restore. The [wheel
  responses](../../../lean/fourcolor-classical/compositional/README.md#one-large-face-of-arbitrary-size)
  still include computer-checked finite cases.
* [Pages 8–9](../goertzel_4cp.pdf#page=8) give the nine-vertex count
  and a weighted test that also covers a whole neighbourhood with
  five exceptions. The [price of a neighbourhood](../../../lean/fourcolor-classical/compositional/README.md#mixed-neighbourhood-covers)
  accounts for overlap and for what happens after a cut.
* [Pages 10–11](../goertzel_4cp.pdf#page=10) explain how to keep
  a single spoke open through two successive rounds. A diagram
  and six short routes show why pairwise compatibility of
  independent starts is insufficient even with unlimited moves.
* [Pages 12–14](../goertzel_4cp.pdf#page=12) show a permanent lock at
  a fixed opening, an escape by moving the opening, and a three-path
  test for exchanges using one partition of the palette. The
  [17-vertex sphere](../../../tools/fourcolor/constructive/three_paths.py)
  needs a change of partition. The [straight-row law](../../../lean/fourcolor-classical/compositional/README.md#a-straight-return-to-a-five)
  works at unbounded length under its two distance tests and end conditions.
* [The remaining theorem](../goertzel_4cp.pdf#page=89) asks for a
  strict improvement on a reduced cubic sphere where every pentagon
  lies within four steps of a large face having a second large face
  within five steps. The [formal statement](../../../lean/fourcolor-classical/MettapediaFourColor/LocalPortFloodClusterCover.lean)
  keeps the geometry, one-zero flows and residual matching data.

Lean carries the geometric proofs. [Micromath](../../../tools/fourcolor/micromath/embedded/README.md#three-paths-at-a-five-beside-a-six)
checks selected colour laws. The complete classical theorem is separate,
at **633 coverage entries / 473 original certificates / 32 rules**.
The earlier ear reductions below still have unresolved auxiliary cases.
[All original five/six spheres](../../../lean/fourcolor-classical/MettapediaFourColor/LocalPortFloodOriginalSource.lean)
are now covered independently, at every order.

## An independent small-order proof

[Pages 15–19](../goertzel_4cp.pdf#page=15) give the hand argument.
Draw just the edges between vertices of degree six. For a group of at
most four such vertices with no further six-neighbours, some vertex
has mutually adjacent contacts. This supplies a matched wheel or a
single-six fan. At five centres the only remaining contact graph is a
cycle. Together its centres reach at most eleven of the twelve fives.
When those are all the sixes, an untouched five supplies a shore or a
capped antiprism.

[Strict induction](../../../lean/fourcolor-classical/MettapediaFourColor/FiveSixSeventeen.lean)
makes this a complete colouring proof through **17 vertices**. An
unresolved auxiliary map with one, two or three ears needs at least
18, 19 or 21 vertices, respectively. In the one-ear case, a
[chordless seven-rim](../../../lean/fourcolor-classical/MettapediaFourColor/HeptagonalShell.lean)
forces a six at distance two. Otherwise each spoke would account for
two distinct fives, making fourteen where Euler allows only thirteen.
[The cut argument](../../../lean/fourcolor-classical/MettapediaFourColor/NativeRimCut.lean)
prevents double counting. Both induction domains close through 90 darts.

[The source theorem](../../../lean/fourcolor-classical/MettapediaFourColor/FiveSixEighteen.lean)
now covers **every such sphere through 18 vertices**. The first
18-vertex example led to a selection rule independent of its rotation
list. In the case left by cuts, matched wheels and single-six fans,
the six centres must form a single cycle. Two consecutive turns cannot
share a five. This forces the position of every vertex and edge.
Colour the ring 012012, shift the private neighbours by one modulo
three and assign 3 to the shared neighbours.

[The rigidity theorem](../../../lean/fourcolor-classical/MettapediaFourColor/SixContactRigidity.lean)
has no order bound. In the unmatched, filled case a group of six
split centres closed under six-to-six adjacency already exhausts the
sphere. The conditional reduction for a general six-centre group uses
the smaller-map premise for the earlier operations. The rigidity proof
itself is independent of that premise. Every remaining closed group
has five or at least seven centres.

[Micromath](../../../tools/fourcolor/micromath/selection/README.md)
checks the two-missing-contact argument and the colouring rule on
the derived positions. Grouping by six inequalities takes 4,867
exported instructions on the same input as a 123,537-instruction
direct proof. Both counts exclude the embedding and induction proofs.

A [separate Micromath proof](../../../tools/fourcolor/micromath/embedded/README.md)
checks every discovery-ordered input through eighteen vertices. Ten
deterministic ways of extending one complete prefix suffice. The Dedukti
consumer joins seven size proofs in one stream. On a nineteen-vertex
example the choice of initial spoke changes the outcome. See
[page 20](../goertzel_4cp.pdf#page=20).

### What can be checked by hand?

* The missing-edge argument, the five-cycle count, the curvature budget,
  the periodic rule and the six edge witnesses are short hand arguments.
* The complete dependency chain currently relies on Lean for the embedded
  reduction and reconstruction proofs, the native frontier and induction,
  and finite rotation checks. The [audit](../../../tools/fourcolor/classical/contact-selection-measurements.json)
  separates these dependencies from the completed classical proof.
* Micromath has checked finite Boolean laws and concrete applications.
  The Euler and discovery-numbering argument is external to the Boolean
  proof. The native two-domain induction is still Lean-only. The classical fallback
  retains its computational coverage and repair checks.

A long proof of *fixed-field compatibility* need not imply a long proof of
*existence*. [The cylinder theorem](../../../lean/fourcolor-classical/MettapediaFourColor/CylinderCut.lean)
forces exponentially many exact one-way summaries for a particular cut.
A single phase choice colours the entire family. This leaves the general
hand-proof question open. Thomassen discusses that aim in the
[Smithsonian interview](https://www.smithsonianmag.com/science-nature/the-four-color-theorem-has-haunted-mathematicians-for-decades-it-just-got-a-rare-new-proof-but-some-still-long-for-a-simpler-solution-180989799/).
Another useful precedent is [Lemma 12.1 of the near-linear paper](https://arxiv.org/html/2603.24880v4#S12):
the actual Kempe chain receives one swap decision shared by the affected
rings. Here a role receives one name shared by every incident edge.
The two constructions have different hypotheses and conclusions.

## Geometric reductions and reconstruction

The [native five-cut theorem](../../../lean/fourcolor-classical/MettapediaFourColor/NativeFivePortSourceColouring.lean)
is already a closed source-colouring result: an actual cyclic five-edge cut
with at least six dual vertices on both shores supplies a finite ten-cycle
peeling induction. Terminal caps support at least five of ten boundary word
types; nonterminal layers support at least eight. Whole shore fields agree
on the same five physical cut edges and reconstruct the original colouring.
No smaller-map colouring hypothesis or classical certificate is used.

The [native band reduction](../../../lean/fourcolor-classical/MettapediaFourColor/NativeBandSourceFold.lean)
starts from an actual injective facial chart. It derives both disk caps,
constructs a smaller sphere and reconstructs every smaller colouring while
fixing cap colours. Removing `p` row pairs of width `w` removes exactly
`12*p*w` original darts. Universal chart supply and recursive target-domain
closure remain separate obligations.

The [source entry](../../../lean/fourcolor-classical/MettapediaFourColor/OriginalWheelSimpleEntry.lean)
is supplied by actual geometry above 72 vertices. It gives a smaller native
sphere with one marked core, a low neighbour and a twelve-odd budget. Native
edge identities survive; parallel edges are not silently collapsed.

The [four-ear continuation](../../../lean/fourcolor-classical/MettapediaFourColor/NativeTightEightContinuation.lean)
now uses a proved local degree-eight cut/filling theorem. Joint counting
removes eight odd petals and adds at most four distinct free vertices.
[Spare-slot deletion](../../../lean/fourcolor-classical/MettapediaFourColor/NativeReserveEarContinuation.lean)
and a supplied marker change close further native branches.

The [parallel-cap law](../../../lean/fourcolor-classical/MettapediaFourColor/NativeParallelFiveSixContinuation.lean)
retains actual face sides, normalizes their digons and reconstructs through
one aligned pair of complete fields. Exact complementary triangle counts
supply the seam-degree and odd-budget bounds. The
[single-ear source return](../../../lean/fourcolor-classical/MettapediaFourColor/NativeSingleEarSourceReturn.lean)
therefore returns core-six/seven cases to a genuinely smaller simple source,
or closes through those actual caps, under strict native induction.

The [original-source consumer](../../../lean/fourcolor-classical/MettapediaFourColor/OriginalSourceReturnFrontier.lean)
proves an alternative: at most 72 source vertices, a complete colouring, or
an actual smaller map in the remaining saturated native frontier. The
[refined frontier](../../../lean/fourcolor-classical/MettapediaFourColor/NativeFewEarFrontier.lean)
leaves one to three ears, exactly twelve odd noncore vertices, and core degree
`2 * ear_count + 6`.

```text
original five/six spherical geometry
  -> actual smaller native entry                         proved
  -> cuts / folds / joint ears / supplied wheels         proved in stated cases
  -> every remaining saturated case reduces             open
  -> common strict induction                             proved given the two residual clauses
  -> independent original small bases                    proved through 18
  -> all residual sources at 19–72 vertices             covered independently
  -> complete colouring reconstructs                    proved for each operation
```

The [repeated-neighbour two-tip continuation](../../../lean/fourcolor-classical/MettapediaFourColor/TwoTipRepeatedExtraContinuation.lean)
now reconstructs the whole recognized source. Actual geometry supplies a
quadrilateral cut; both diagonal cap continuations and ordered disk Kempe
closure select compatible complete shore colourings. Its two parent
induction hypotheses remain explicit. The
[receipt](../../../tools/fourcolor/classical/repeated-extra-continuation-measurements.json)
separates independent geometry from conditional colouring continuation.
The [original-source frontier](../../../lean/fourcolor-classical/MettapediaFourColor/OriginalTwoTipRepeatedExtraFrontier.lean)
consumes this result and removes recognized separated-tip children with
shared extras from the unresolved alternative, reconstructing a complete
original colouring. Both induction hypotheses remain explicit.

For distinct extra neighbours, the [literal obstruction](../../../lean/fourcolor-classical/MettapediaFourColor/TwoTipDistinctRecognition.lean)
refutes independence-or-quadrilateral supply on the full recognized domain.
The [uniform replacement supplier](../../../lean/fourcolor-classical/MettapediaFourColor/TwoTipHatChordSupply.lean)
turns an actual closing attachment edge into an induced hub pentagon when
no hub quadrilateral is present. With separated tips, selected rigid hats
exclude a degree-five filling. Its [actual shores](../../../lean/fourcolor-classical/MettapediaFourColor/TwoTipHatChordShores.lean)
are connected and proper, with exact intersection and no cross edge.
The [actual pentagonal disks](../../../lean/fourcolor-classical/MettapediaFourColor/FiveCycleNativeDisk.lean)
retain the whole induced shore graphs. Their [spherical cones](../../../lean/fourcolor-classical/MettapediaFourColor/FiveCycleNativeCone.lean)
add one fresh apex and exactly ten darts; the unfilled pentagon supplies two
omitted vertices, so both cones have strictly fewer actual source darts.
Complete cone colourings pull back to their whole shores. The
[two-shore consumer](../../../lean/fourcolor-classical/MettapediaFourColor/TwoTipHatChordCones.lean)
supplies both cones from the actual closing edge. The
[ordered interface](../../../lean/fourcolor-classical/MettapediaFourColor/FiveCycleOrderedInterface.lean)
now proves that the actual facial boundary follows the source cycle up to
reversal and that the whole boundary relation is Kempe closed in the original
port order. Cone colouring readback preserves the colours of all five ports
and every retained shore vertex literally. The
[ordered two-shore consumer](../../../lean/fourcolor-classical/MettapediaFourColor/TwoTipHatChordOrderedCones.lean)
supplies both strict caps and both ordered closure laws from the same cut.
Its [exact cone degrees](../../../lean/fourcolor-classical/MettapediaFourColor/FiveCycleConeDegree.lean)
give minimum degree four and degree at most six away from the marked hub.
At every boundary vertex the two cone degrees sum to the original degree
plus four; each is at most its original degree. Restricted recursive cap
admission still needs the remote-degree, odd-resource and low-neighbour
conditions, possibly after normalization.

The [five fan fillings](../../../lean/fourcolor-classical/MettapediaFourColor/FiveCycleFanFillings.lean)
are now actual spherical maps, one for each named boundary root. Each keeps
every shore vertex and edge, has exactly four more darts than the open disk
and six fewer than the cone, and is strictly smaller than the original source.
Every complete fan colouring pulls back to the whole shore, with its chosen
root differing from every other port. A cone colouring makes all five ports
avoid its apex colour. The same actual cut supplies all six constructions
on both shores. These statements do not assume or prove their restricted
recursive admission or the existence of a colouring.

The fan-root condition does not imply the reference Birkhoff paired-port
condition: an [explicit checked word](../../../lean/fourcolor-classical/MettapediaFourColor/BirkhoffFiveBasis.lean)
refutes that direct bridge. The [paired-port construction](../../../lean/fourcolor-classical/MettapediaFourColor/PairHoleStar.lean)
instead flips one apex spoke and folds the resulting four-star.
The [source ordering](../../../lean/fourcolor-classical/MettapediaFourColor/FiveCyclePairOrder.lean)
selects its root geometrically. The [five actual paired fillings](../../../lean/fourcolor-classical/MettapediaFourColor/FiveCyclePairFillings.lean)
are spherical, preserve every old shore edge under the quotient label and
have two fewer darts than the open disk. Their complete fields pull back
with the prescribed pair of source-port colours equal.

The [joint compatibility theorem](../../../lean/fourcolor-classical/MettapediaFourColor/BirkhoffFiveJointColouring.lean)
uses the five paired-port fields and a cone field on each shore to select
complete witnesses agreeing at all five ports. It extracts Gonthier and
Emery's Birkhoff argument without global colouring minimality. The
[actual source reconstruction](../../../lean/fourcolor-classical/MettapediaFourColor/FiveCycleNativeReconstruction.lean)
consumes full colourings of those twelve specified children and glues the
whole source field. Recursive admission and colourability of the children
remain open; Kempe closure alone supplies neither. The
[audit](../../../lean/fourcolor-classical/MettapediaFourColor/FiveCycleNativeReconstructionAudit.lean)
excludes the completed theorem, original repair certificates, discharging
and both unfinished induction interfaces.

The existing [fan-family basis](../../../lean/fourcolor-classical/MettapediaFourColor/BirkhoffFanBasis.lean)
now supplies a second route: all five root contracts together with a cone
contract suffice, although an individual root contract does not imply the
paired-port contract. The [joint fan theorem](../../../lean/fourcolor-classical/MettapediaFourColor/BirkhoffFanJointColouring.lean)
selects complete fields agreeing at all five ports; the
[native consumer](../../../lean/fourcolor-classical/MettapediaFourColor/FiveCycleNativeFanReconstruction.lean)
reconstructs the whole source without paired-cap colourings. Its
[audit](../../../lean/fourcolor-classical/MettapediaFourColor/BirkhoffFanReconstructionAudit.lean)
excludes paired-cap operations and both unfinished induction interfaces.
The required complete fan/cone colourings are explicit premises.

The [source-ordered degree law](../../../lean/fourcolor-classical/MettapediaFourColor/FiveCycleFanDegree.lean)
proves the root gains one incidence, its two neighbouring ports lose one
each, and interior vertices retain their source degrees, in either
orientation. Every fan of a minimum-five source has minimum degree three.
Only the old core and fan root can exceed six when the source has the
corresponding off-core upper bound; a noncore fan root is at most seven.
The [actual source-fan obstruction](../../../lean/fourcolor-classical/MettapediaFourColor/PentagonalSourceFanAdmissionControl.lean)
has two distinct degree-seven vertices, so no marker admits the raw fan.
It is spherical, strictly smaller, and has a degree-three ear. This does
not refute normalization or colourability, or establish original five/six
ancestry. The [audit](../../../lean/fourcolor-classical/MettapediaFourColor/FiveCycleFanDegreeAudit.lean)
and [receipt](../../../tools/fourcolor/classical/source-fan-degree-measurements.json)
retain those limits.

The [literal admission obstruction](../../../lean/fourcolor-classical/MettapediaFourColor/PentagonalAdmissionControl.lean)
is now kernel-checked: all other displayed inputs hold, but a remote vertex
has degree four. The [actual source-cone obstruction](../../../lean/fourcolor-classical/MettapediaFourColor/PentagonalSourceAdmissionControl.lean)
constructs a checked face cut of the 25-vertex two-tip source and applies
the generic native disk and cone. Its actual remote port has degree four,
while spherical geometry, minimum four, off-core upper bound six and strict
source darts hold. Original five/six-source ancestry remains unproved.
A [uniform cone fold](../../../lean/fourcolor-classical/MettapediaFourColor/FiveCycleConeFoldContinuation.lean)
now supplies native normalization when the core degree is at most eight
and the next boundary port has degree four. Geometry covers every possible
low boundary vertex; Euler bounds the odd resource by twelve. The
[actual source-control consumer](../../../lean/fourcolor-classical/MettapediaFourColor/PentagonalSourceConeNormalization.lean)
supplies those degree conditions and a child strictly smaller in original
source darts. Its final colouring consumer uses parent native induction.
The balanced-cut theorem below supplies a cone fold and all five fan
admissions on each selected shore.

The preserved literal cone also has an
[independent complete colouring](../../../lean/fourcolor-classical/MettapediaFourColor/PentagonalAdmissionRepair.lean):
an apex-directed fold uses the
[uniform secondary-core law](../../../lean/fourcolor-classical/MettapediaFourColor/NativeSecondaryEightColouring.lean)
to lower nine odd noncore vertices to the closed eight-odd domain.
No smaller-colouring premise remains in this result. The
[source-labelled transport](../../../lean/fourcolor-classical/MettapediaFourColor/PentagonalSourceConeColouring.lean)
now maps every actual generic source-cone edge into that literal cap and
pulls its complete colouring back. This independently colours the saved
actual cone without either unfinished induction interface. No rotation
isomorphism or universal cone colouring is assumed.
The [normalization audit](../../../lean/fourcolor-classical/MettapediaFourColor/PentagonalConeNormalizationAudit.lean)
separates the geometric and closed roots from the three explicit
induction-dependent colouring consumers.
The original five/six five-cut theorem cannot be applied to the ten-valent
auxiliary hub.

This reduction still takes two strict induction hypotheses. The sphere
theorem supplies the original five/six side. The
[attachment-cut receipt](../../../tools/fourcolor/classical/hat-chord-supply-measurements.json)
records fresh checks and the dependency audit of the cut supplier. The
[pentagonal-cone receipt](../../../tools/fourcolor/classical/native-five-shore-cone-measurements.json)
records the actual smaller caps and whole-shore transport. No additional
certificate removal or whole-proof speedup is credited. The
[joint pentagonal receipt](../../../tools/fourcolor/classical/joint-five-boundary-measurements.json)
records the new paired-cap geometry and conditional complete reconstruction.
The [fan and cone receipt](../../../tools/fourcolor/classical/fan-cone-normalization-measurements.json)
records the alternative joint basis, supplied cone normalization and closed
literal repair.

A [uniform remote-ear normalization](../../../lean/fourcolor-classical/MettapediaFourColor/NativeSecondaryRemoteEar.lean)
handles a secondary degree-seven vertex when an actual remote three-ear
has neighbour degrees seven, six and six. Deletion restores the noncore
upper bound, preserves the odd budget, removes exactly six actual darts
and reconstructs the complete input colouring. Its geometric supplier is
independent of both unfinished induction interfaces. Its final colouring
consumer explicitly retains parent native induction. The
[audit](../../../lean/fourcolor-classical/MettapediaFourColor/NativeSecondaryRemoteEarAudit.lean)
and [receipt](../../../tools/fourcolor/classical/remote-ear-normalization-measurements.json)
keep those scopes separate.

The [exact adjacency bridge](../../../lean/fourcolor-classical/MettapediaFourColor/FiveCycleFanAdjacency.lean)
now identifies every filled edge: it is an old shore edge or a connection
from the chosen root to another boundary vertex. The
[actual fan ear](../../../lean/fourcolor-classical/MettapediaFourColor/PentagonalSourceFanEar.lean)
therefore supplies the seven/six/six profile on the same source-derived fan
that fails raw single-marker admission. Its
[normalization](../../../lean/fourcolor-classical/MettapediaFourColor/PentagonalSourceFanEarAdmission.lean)
constructs the existing native reduction record, with every admission field,
an odd budget at most twelve, retained vertex and edge identities, complete
colouring reconstruction and six fewer actual darts. The output is also
strictly smaller than the actual source. The final colouring consumer
retains parent native induction. The
[uniform record producer](../../../lean/fourcolor-classical/MettapediaFourColor/NativeSecondaryRemoteEarForm.lean)
reuses the paid-ear law; it introduces no successful-choice premise.
The [audit](../../../lean/fourcolor-classical/MettapediaFourColor/PentagonalSourceFanEarAudit.lean)
and [receipt](../../../tools/fourcolor/classical/source-fan-ear-admission-measurements.json)
record its actual supplied occurrence. An independent program constructs
a 34-vertex five/six preimage by reinserting ears and splitting the marked
core. It checks the exact face quotient. Ancestry through the original
all-six-wheel entry remains open.

### Complete separated-tip continuation

For separated six-valent tips with distinct extras, the wheel's twelve
outer positions are all different. A shortest repeated arc would consume
two intervals of one five- or six-valent star. It would have a one-turn
corner and length three, four or five. The actual triangular turns on
that arc contradict the degree lower bound. This excludes every induced
hub four-cycle for this branch. [Geometric separation theorem](../../../lean/fourcolor-classical/MettapediaFourColor/TwoTipOuterSeparation.lean)

- **A rigid chord selects the pentagonal cut.** Its endpoints are opposite
  in the twelve-cycle. Their cyclic sectors choose rim contacts so that
  each cone has degrees `(7, 4, 6, 4, w)` up to reversal, with `w` equal
  to five or six. These degrees supply admission for the cone and all
  five fans. Deleting a degree-three ear adjacent to both high vertices
  lowers both degrees. Marking the fan root handles a newly low neighbour
  even when its old degree was five. All twelve complete child colourings
  come from strict native induction. Their joint boundary relation
  reconstructs one compatible colouring of the whole source.
  [Cut selection](../../../lean/fourcolor-classical/MettapediaFourColor/TwoTipBalancedCut.lean)
  [Cap continuation](../../../lean/fourcolor-classical/MettapediaFourColor/TwoTipPentagonalContinuation.lean)
- **Independent hats give one quotient.** The wheel and six rigid hats
  form a connected cluster with connected complement. Its strict spherical
  quotient has core degree at most eighteen, six low neighbours and at
  most twelve odd noncore vertices. Native normalization supplies a
  complete colouring by strict induction. One paired-fan Kempe exchange
  then reconstructs the original colouring.
  [Whole-branch theorem](../../../lean/fourcolor-classical/MettapediaFourColor/TwoTipSeparatedContinuation.lean)

The original-source theorem combines both cases with the shared-extra
quadrilateral continuation. The adjacent-tip continuation also succeeds. The native cases with up
to three ears remain open in this approach. The original source
colourings follow from the independent theorem above.
The dependency audit checks geometry and full reconstruction separately.
The classical ledger stays at 633 coverage entries, 473 original
certificates and 32 rules.
[Original-source theorem](../../../lean/fourcolor-classical/MettapediaFourColor/OriginalTwoTipPentagonalFrontier.lean)
[Audit receipt](../../../tools/fourcolor/classical/balanced-two-tip-cut-measurements.json)

The earlier foundational constructions and their scoped consumers follow.

The programme starts with actual operations, then proves where geometry
supplies them. The current [joint polygonal operation](../../../lean/fourcolor-classical/MettapediaFourColor/PolygonHoleBatchOutput.lean)
takes explicit ear-removal/fan-filling programs for independent vertex holes.
Contributions at shared boundary vertices are added jointly. Cancellation
yields an actual smaller Eulerian sphere, whose complete three-colouring
reconstructs by restoring the centres in colour four. Each centre removes
six actual darts.

```text
geometry supplies independent holes and compatible fillings
  -> joint parity cancellation on the actual map
  -> smaller spherical Eulerian output
  -> complete three-colouring by constructive Eulerian reductions
  -> reconstruction on every original edge
```

Supplied original-map families now include:

- [All capped antiprisms](../../../lean/fourcolor-classical/MettapediaFourColor/AntiprismColouring.lean),
  with rim length at least five. These also extend the intrinsic assembly
  by geometrically recognized minimum-degree-five pieces.
- [Six-column cylinders](../../../lean/fourcolor-classical/MettapediaFourColor/CylinderPolygonReduction.lean)
  of arbitrary length: two central-triangle hexagon fillings suffice.
- [Five-column cylinders](../../../lean/fourcolor-classical/MettapediaFourColor/FiveCylinderReduction.lean)
  with `2*n+3` rows: `2*n+4` sites, `12*n+24` fewer darts, and complete
  reconstruction. Their odd order separates them from the earlier families.
- Every positive-frequency [icosahedral refinement](../../../lean/fourcolor-classical/MettapediaFourColor/IcosahedralPolygonSupply.lean)
  and every positive-frequency refinement of an arbitrary-length
  [six-column cylinder](../../../lean/fourcolor-classical/MettapediaFourColor/CylinderAffinePolygonSupply.lean).
  These inputs are not further refined. Coarse colourings come from earlier
  geometric operations; the generic affine lemma assumes a coarse colouring.

The earlier [uniform refined transport](../../../lean/fourcolor-classical/MettapediaFourColor/SuppliedNativeFanReduction.lean)
covers frequency `3*m`, `m >= 2`, refinements of every simple spherical
five/six triangulation, without a coarse colouring premise. It colours the
refined map; it cannot be restricted silently across subdivided edges.
Minimum parity-path selection reconstructs
[Došlić–Vukičević, Corollary 5](https://doi.org/10.1016/j.dam.2006.12.003).
The Eulerian foundation reconstructs Golovina–Yaglom with attribution.

The proposed minimum-forest lift to original maps failed: a saved
252-vertex input has a shared-triangle equality obstruction outside the
allowed region. The [general exclusion principle](../../../lean/fourcolor-classical/MettapediaFourColor/TriangleColourPropagation.lean)
is Lean-proved; the physical sphere and chain have an independent replay.
Other regions and unrestricted polygon selection are not refuted.

The revised [connected-region supplier](../../../lean/fourcolor-classical/MettapediaFourColor/DefectRegionGeometry.lean)
contains all twelve defects, has at most ten tree junctions, makes every
retained degree-six vertex separate two defects, and bounds replaceable
connectors by actual ambient distance. A
[joint junction law](../../../lean/fourcolor-classical/MettapediaFourColor/JunctionFiveRepair.lean)
retains complete shared port states and extends along
[three arms of arbitrary lengths](../../../lean/fourcolor-classical/MettapediaFourColor/JunctionArmEdges.lean)
in the actual induced triangular grid. Its finite base is 13 periodic strip
states and 234 whole junction colourings on 97 vertices, with a proved decoder.

A second [replayable obstruction](../../../tools/fourcolor/classical/connected-region-obstruction-replay.json)
has connected support and a three-colourable exterior, yet triangle chains
force two adjacent interior vertices to use colour four. The
[Lean exclusion principle](../../../lean/fourcolor-classical/MettapediaFourColor/ConnectedRegionObstruction.lean)
rules out every cancelling program in that specified region. Minimum
cardinality is not claimed; wider regions remain possible.

The stronger [geometric core theorem](../../../lean/fourcolor-classical/MettapediaFourColor/DefectCoreGeometry.lean)
supplies at most 64 exceptional vertices in a minimum connected defect
region. Its remaining corridors are ambient geodesics, and encounters
between distinct collars occur near marked ends. This bounds region
structure, not collar width or the complexity of a compatible colouring.

The [minimum-region obstruction and repair](../../../tools/fourcolor/classical/boundary-release-core-measurements.json)
show why the boundary must remain a choice. An original 4,539-vertex sphere
has a specified minimum 188-vertex defect region whose exterior has a unique
three-colouring up to palette permutation. No complete colouring can retain
each exterior value or change it only to colour four. Lean proves the
20-variable obstruction and its actual-path interpretation; the native
sphere, occurrence and minimum certificate are independently program-checked.
Absorbing two original vertices admits a 124-hole mixed polygon programme,
with 744 fewer darts and complete reconstruction. This finite repair does
not prove universal adaptive supply or optimality of two absorbed vertices.

Two [overlapping junctions](../../../lean/fourcolor-classical/MettapediaFourColor/JunctionOverlapRepair.lean)
now have a Lean-proved joint repair using one actual Kempe-component switch
in each patch. The resulting 159-vertex field preserves both complete
boundary contracts. No new colouring table is added; universal geometric
supply of the compatible source fields remains open.

A separate [native capacity obstruction](../../../tools/fourcolor/classical/fan-repair-capacity-measurements.json)
rules out every independent hexagonal **fan** programme on a 42-vertex
sphere: cancellation needs at least twelve centres, while independence
allows at most ten. Two pentagonal and ten hexagonal fans repair the same
sphere in Lean. Non-fan polygon fillings are not excluded.

The latest [conical formula](../../../lean/fourcolor-classical/MettapediaFourColor/PentagonalConeBoundary.lean)
colours a pentagonal cone at every radius from two existing strip states.
It preserves every common ray and the complete ordered strip port, with no
new field table. Native occurrence on arbitrary spheres remains a separate
geometric obligation.

[Palette interpolation](../../../lean/fourcolor-classical/MettapediaFourColor/SeparatedPaletteSupply.lean)
now handles arbitrary-shaped flat patches with any number of prescribed
palette domains. A common source three-colouring and actual separator
margins supply compatible supports; one complete field reconstructs every
prescription. The source three-colouring is a hypothesis, not an inferred
property of an odd-degree sphere.

The [bounded palette junction](../../../lean/fourcolor-classical/MettapediaFourColor/PaletteJunctionContract.lean)
constructs its core from three short spare-colour words and retains exact
seven-vertex interfaces through adapters of at most six steps. All 234
admitted combinations are checked, with both outputs in the same field.
The controls use 126 shared columns and 92 adapter sequences, with no
stored complete junction field. The old arbitrary-arm assembly retains its
original witness base; no assembly dependency or classical certificate is
credited as removed by this bounded result.

The [combined receipt](../../../tools/fourcolor/classical/geometric-core-elimination-measurements.json)
records 50 audited roots, 9,796 reachable declarations, nine fresh leaf checks
and the retained finite controls. The new bounded roots exclude the earlier
whole-junction fields; the complete classical baseline remains unchanged.

**Remaining gap:** geometry has not been proved to supply compatible such
patches throughout every original five/six sphere. Crowded defects, turns
and corridor encounters are not covered by the existing joint laws. The
analytic connected-exterior three-colourability argument is stated in the
paper separately from Lean results. Higher-degree supply remains further
work. Neither a supplied cancellation solution nor an already extendible
boundary counts as a universal supplier.

Witness-retaining composition and relational cycle theory provide a precise
way to keep the selected region, intermediate fields and reconstruction
together. They do not assert that a compatible section exists. The remaining
geometric implication must supply a release or merge and prove progress;
absorbing the entire graph is not an independently solved terminal case.

The [living PDF](../goertzel_4cp.pdf) and
[polygonal receipt](../../../tools/fourcolor/classical/polygonal-hole-measurements.json)
record the 98-root audit and fresh replays, excluding the complete theorem,
classical certificates, discharging and minimal-counterexample premises.
No additional classical removals or runtime bound are credited.

## Classical repair record

Updated 30 October 2026. The [complete assembly](../../../lean/fourcolor-classical/MettapediaFourColor/TriangleChainComplete.lean)
retains **633 coverage entries / 473 original repair certificates / 32 rules**.
The [boundary-triangle contraction-repair law](../../../lean/fourcolor-classical/MettapediaFourColor/BoundaryTriangleContractRepair.lean)
accounts for 154 removals from the earlier 628-certificate assembly; the
[native degree-seven fan](../../../lean/fourcolor-classical/MettapediaFourColor/ReferenceFanSevenExclusion.lean)
removes one more independently. The reduction supplies a smaller planar
map, strict original-dart descent and a whole-colouring reconstruction.

The latest [chain audit](../../../tools/fourcolor/classical/triangle-chain-measurements.json)
removes 56 originals from the 529-certificate stage. Five are in the
preserved pilot; 51 further repairs share 38 retained original bases.
Examples include R115 ← R131 ← R160 and R419 ← R559 ← R562.
Each chain preserves one complete field and the same selected edges.
The 89 native-map classifications in the new batch remain finite checks;
no new colouring tables or repair schemes are introduced. All four complete
endpoints lose exactly the intended dependencies and add no originals.

The 57-candidate domain has one retained slot, R360. Its proposed inherited
contract identifies both ends of an uncontracted edge, despite an actual
complete parent field. The [native obstruction](../../../lean/fourcolor-classical/MettapediaFourColor/TriangleChainContractObstruction.lean)
is a precise failure of that chain, not a barrier to every repair of R360.
Independent higher-fan finishing and compact universal coverage remain
open. The original 633-entry coverage and 32 rules are preserved.

The [uniform facial construction](../../../lean/fourcolor-classical/MettapediaFourColor/FacialStripRouting.lean)
supplies complete cyclic stars and routing of every admitted one-hole field
to either end, at arbitrary construction length. It retains actual component
histories and compatible whole fields. [Native consumers](../../../lean/fourcolor-classical/MettapediaFourColor/FacialStripRoutingExamples.lean)
use a straight fifteen-vertex sphere and bent seventeen-vertex sphere.
The [routing receipt](../../../tools/fourcolor/classical/facial-strip-routing-measurements.json)
records the independent geometry and fresh module checks.

```text
actual facial strip construction        proved, at every length
  -> two-ended hole routing              proved
  -> end interactions always finish      open
  -> new native strict reduction         open for this strip law
  -> universal family coverage           open
```

Earlier wheel, cap, collar and branching reductions remain checked on their
stated classes. Their scope does not supply arbitrary-exterior strip repair.
The [living overview](../goertzel_4cp.pdf) separates the current results from
the earlier detailed route reports.

## Construction reports through 26 October 2026

The following reports preserve their original counts and scopes. They are
not the current 473-certificate accounting.

Updated 26 October 2026. Original complete assembly: `2e7aff415`.

The current [complete assembly](../../../lean/fourcolor-classical/MettapediaFourColor/WheelComplete.lean)
retains **633 coverage entries / 628 original certificates / 32 rules**.
Franklin's matched even-wheel law replaces R019's repair certificate;
the four existing diamond replacements remain. The
[assembly receipt](../../../tools/fourcolor/classical/matched-wheel-assembly-measurements.json)
records that unconditional saving with attribution to the reused mathematics.

The [branching closure](../../../lean/fourcolor-classical/MettapediaFourColor/TernaryClosureMilestone.lean)
now extends the constructors beyond serial annuli. A geometric six-hole
octahedral mesh joins three child disks and exposes a new root frontier.
A tree has five leaf shapes and one ternary junction; its definition contains
no colouring or successful history. A separate induction supplies a complete
field in either of two reflected boundary modes, at arbitrarily many junctions.
One connected root fibre, exact ordered attachments, native planar carriers
and strict original-dart descent are proved uniformly in all child sizes.

```text
independently described branching geometry
  -> construct the common mesh and complete child fields
  -> preserve one ordered root observation
  -> root cap quotient, then opposite cap quotient
  -> the existing two-row collar reductions
  -> one formula field for the short parity base
```

The [actual consumers](../../../lean/fourcolor-classical/MettapediaFourColor/TernaryBranchingConsumers.lean)
have vertex histories `354 -> 53 -> 34` and `665 -> 85 -> 66 -> 34`.
The second uses two junctions, four different leaf shapes and a longer collar.
Chains have `72 + 282*j + 16*n` vertices; ternary bushes also belong to the
class. Reconstruction uses the constructed compatible field. It does not
claim that every smaller colouring extends through a locked cap.

The [first loop law](../../../lean/fourcolor-classical/MettapediaFourColor/OctahedralLoopComponents.lean)
retains actual bichromatic components. Each of the two junction layers has
a twenty-cycle and four attached free vertices. A proper switch must use
one phase throughout each whole component. Switching one endpoint fails;
the two compatible component switches give exactly the field consumed by
reconstruction. The [two-step history](../../../lean/fourcolor-classical/MettapediaFourColor/OctahedralLoopHistory.lean)
proves that the second component remains the same actual component after
the first switch; both intermediate and final fields are proper.
Separately, the [physical sewing replay](../../../tools/fourcolor/classical/audit_branching_loop.py)
shows that sewing two whole boundary circles adds a handle: its 292-vertex
rotation has Euler characteristic zero and a nonplanar underlying graph.
Keeping the frontiers separate restores a spherical constructor. That
topology experiment is program evidence; the component and phase laws are
Lean proofs.

The [measurement receipt](../../../tools/fourcolor/classical/branching-closure-measurements.json)
separates proof schemes, geometric input, interface information and replay
cost. No per-size colouring table is added. Sixteen-column interfaces and
eight correlated free-port observations remain. Supplying a decomposition
by these operations in arbitrary spherical triangulations is open. Classical
discharging can validate coverage by a proved family library, but its current
633-entry replay does not itself supply this tree decomposition. The baseline
remains **633 / 628 / 32**.

A family-membership oracle in classical discharging also needs a sound
reducibility theorem for the admitted ambient maps. The selected-field tree
construction supplies complete colourings of its own closed sources; that
alone does not justify using every recognized subdisk as an arbitrary-exterior
repair oracle. Both contracts must retain their exact scope.

The [mixed cap class](../../../lean/fourcolor-classical/MettapediaFourColor/MixedCapInduction.lean)
allows four independent end choices on a sixteen-column triangular annulus
of arbitrary length. Uniform wheel, theta and chorded-theta arguments
reconstruct both ends from one complete terminal colouring. Complete
incidences and spherical rotations define the class independently of
successful colourings. Native planar carriers and strict actual dart
descent are proved at every reduction.

The [joint boundary history](../../../lean/fourcolor-classical/MettapediaFourColor/TwoChordJointMilestone.lean)
then crosses an actual failure of the every-colouring contract. A further
diagonal exchange produces a cap that cannot extend one proper smaller
colouring, even with all cap colours free to change. Two such caps still
compose through a constructed palindromic eight-port signal, obtained
from a greedy three-colouring of a seven-vertex core quotient. Their
shared choices survive arbitrarily many supplied two-row collar reductions.

```text
two boundary-locked caps + an arbitrary-length triangular annulus
  -> construct one joint core and boundary field
  -> two actual planar cap quotients, keeping the same outside values
  -> repeated supplied two-row collar quotients
  -> one binary construction for both short parity bases
```

Actual histories have `104 -> 85 -> 66 -> 34` and
`120 -> 101 -> 82 -> 50` vertices. No per-length colouring table or assumed
successful boundary choice is used. The
[joint receipt](../../../tools/fourcolor/classical/joint-boundary-measurements.json)
records independent geometry, constructive and obstruction audits;
the [mixed receipt](../../../tools/fourcolor/classical/mixed-cap-measurements.json)
records the preceding interchangeable constructors and unchanged complete
endpoint. This establishes closed constructive families, with fixed
circumference sixteen. Supplying such decompositions in arbitrary
triangulations remains open, and no additional classical certificate
or coverage entry is removed.

The new [joint-wheel milestone](../../../lean/fourcolor-classical/MettapediaFourColor/JointWheelMilestone.lean)
proves one simultaneous operation for arbitrarily many separated wheels:

```text
actual spherical geometry
  -> separated, fully recognized wheel patches
  -> one planar quotient with faithful retained darts
  -> one complete smaller colouring
  -> one complete reconstructed colouring + strict dart descent
```

All surviving interfaces use the same colouring. The proof allows varying
even circumferences and shared free neighbours within a matched pair;
the different contracted clusters retain distinct labels. Empty batches
are the identity. Removed vertices and darts have exact additive counts.

For a sphere with degrees five or six, Euler and bounded-degree packing
give `N - 72 <= 16807 * selected.card`, with centres at distance at least
six. Turning those candidates into valid occurrences additionally uses
explicit short-cycle geometry: facial triangles, chorded four-cycles and
a degree-five filling of every induced five-cycle. The reference domain
supplies these facts. The geometry and reconstruction theorems themselves
use no noncolourability premise; minimality appears only in the final
reference exclusion.

Two colourable spheres consume the same general joint theorem. Two
degree-six wheels with matched pentagon pairs reduce 44 to 22 vertices
and 252 to 164 darts. Two degree-eight wheels reduce 66 to 34 vertices
and 384 to 256 darts. Complete cyclic stars, sphere geometry, connected
open boundaries and explicit whole quotient colourings are checked.
The [joint receipt](../../../tools/fourcolor/classical/joint-wheel-supply-measurements.json)
separates constructive audits, positive consumers and final minimality.

This is supplied simultaneous composition. It adds no certificate
removal to 633 / 628 / 32, leaves the at-most-72 residual and concentrated
curvature cases open, and asserts no near-linear recognition or schedule.
The [living PDF](../goertzel_4cp.pdf) and [source](../goertzel_4cp.tex)
give the current mechanism before the retained technical history.

The following records concern earlier scoped routes. P2 and the general
L0 selector remain open and are not premises of the wheel result.

The [conditional P2 theorem](../../../lean/fourcolor-classical/MettapediaFourColor/P2Replay62Complete.lean)
now proves the real-plane Four Colour statement from the explicit,
unproved adjacent-pentagon exclusion law using exactly 62 original repair
certificates. All seven changed-checker presentations are kernel-replayed.
The checker uses 62 configuration-quiz inputs plus seven P2 inputs; the
633-entry source catalogue and original decoding equality remain imported.
The [receipt](../../../tools/fourcolor/classical/p2-replay62-measurements.json)
separates the logical dependencies, imported unused certificates and proof
cost. This does not prove P2 or alter the unconditional assembly's 629
original repair dependencies at that checkpoint. The earlier structural 118-certificate
assembly remains checked and available separately.

The stronger physical L0 law was tested on the exteriors of internally
six-connected triangulations, allowing larger faces in the cubic dual.
The [bounded replay](../../../tools/fourcolor/classical/p2-internal6-stress-measurements.json)
checks exact geometry and one complete 84,214-field exterior orbit in that
domain. Its single-class success is not a universal selection theorem.
The [persistent-core replay](../../../tools/fourcolor/classical/p2-persistent-core-measurements.json)
also retains minimum degree five at every one of the 40 vertices after
opening. Its 68,618 complete fields form one class reaching the rim.
An independent vertex-four calculation confirms field and boundary counts;
it does not independently certify the class partition or prove general repair.

The [reference realization](../../../lean/fourcolor-classical/MettapediaFourColor/ReferenceRotationMinimal.lean)
now derives the actual spherical cubic map class, endpoint simplicity,
cyclic-five connectivity and strict smaller-colouring witnesses directly
from a reference minimal counterexample, preserving its original darts
and facial lengths. The
[original-geometry supplier](../../../tools/fourcolor/classical/p2-original-geometry-measurements.json)
also removes the smaller map's five/six face restriction from the existing
least-area escaping-exchange argument. The
[reference P2 consumer](../../../lean/fourcolor-classical/MettapediaFourColor/ReferenceP2Exterior.lean)
now supplies literal six-port recognition, strict reduction and an actual
smaller colouring for every adjacent pentagon pair. It reaches the existing
essential escaping exchange from a hypothetical minimal counterexample.
The implication from escape to successful selection or a smaller witness
remains open. These are geometric and reconstruction theorems, separate
from the conditional certificate count.

The [native selection audit](../../../tools/fourcolor/classical/l0-native-selection-status.json)
records the exact open statement, supplied geometry, scoped repairs and
the limits of the saved counterexamples and literature results.
The [living PDF](../goertzel_4cp.pdf) and [source](../goertzel_4cp.tex)
now give the current overview before the retained technical appendices.
The unresolved six-port L0 class-selection law states that
every actual exterior Kempe class admitting the smaller path must also
admit the larger rim. The
[three-port transport theorem](../../../tools/fourcolor/classical/three-port-kempe-class-transport-measurements.json)
preserves reachable complete outside fields through arbitrary properly
coloured cubic three-port pieces. It does not select a successful core repair.
The [native selector replay](../../../tools/fourcolor/classical/l0-defect-selector-replay.json)
rejects one-phase escape from minimum-defect fields, and unlimited closed
preparation followed by one escape phase, on a genuine fullerene pair.
Both supplied inputs still have actual two-switch repairs. Global L0 repair
remains open.

The [native marked-pair law](../../../lean/mettapedia/Mettapedia/GraphTheory/FourColor/L0MarkedPairNativeRepair.lean)
now closes both possible closing-edge colours for two marked pentagons
with the stated canonical original path readings and adjacent five/six
face bound. Spherical cyclic-five geometry supplies the injective source,
all nine exposed contacts and noncrossing for every current outside field.
The blue branch uses 102 exact class-count balances, with arbitrary finite
exterior size. Exact vertex, dart and six-port isomorphisms carry the
selected history back to the original exterior, and the finishing law
reconstructs a literal larger-rim witness. A general refinement turns the
whole history into single current maximal-component switches, including
closed components. The
[31-root audit](../../../lean/mettapedia/Mettapedia/GraphTheory/FourColor/L0BlueNativeRepairAudit.lean)
uses only standard axioms and excludes complete Four Colour and old repair
tables. The [receipt](../../../tools/fourcolor/classical/l0-blue-native-repair-measurements.json)
keeps the geometry, finite base and scope separate. Supplying this marked
source or another valid exchange in every relevant class remains open;
no classical coverage entry or certificate dependency is removed.

The [isolated-pentagon source](../../../lean/mettapedia/Mettapedia/GraphTheory/FourColor/L0IsolatedPentagonSource.lean)
rules out unconditional supply of that marked facial pattern. A canonical
proper smaller-path field outside Ready occurs on the saved 78-vertex
rotation, yet no root has two incident pentagons. Source facial geometry
and the field are kernel checked; the
[native replay](../../../tools/fourcolor/classical/l0-isolated-pentagon-source-replay.json)
checks the 78/82 endpoints and a one-component literal rim repair.
This distinguishes repair from this particular recognition mechanism.
Supply under hypothetical permanent blocking remains open.

The [alternating-cap repair](../../../lean/mettapedia/Mettapedia/GraphTheory/FourColor/L0WiredCapPhysical.lean)
now supplies actual successful choices for a literal seven-vertex cap with
an arbitrary attached cubic outside piece. The alternating boundary and
literal smaller path force its two starting joint observations. Every
current noncrossing outside matching supplies a compatible exchange, and
the complete intermediate field is retained through the 36-profile closing
base. The final physical history reaches the existing rim-finishing domain.
The [spherical adapter](../../../lean/mettapedia/Mettapedia/GraphTheory/FourColor/L0WiredCapSphericalOutside.lean)
derives that matching guard from actual spherical shores and their retained
seven-port order. The exact cap decomposition and that order are now
derived from the stated native facial readings. The other root placements
and larger minimum regions remain open. This result uses an 8,538-byte local data source; it
removes no coverage entry or classical certificate dependency. The
[replay receipt](../../../tools/fourcolor/classical/l0-alternating-cap-check.json)
records the finite obligations separately from native occurrence supply.

The [geometric trace theorem](../../../lean/mettapedia/Mettapedia/GraphTheory/FourColor/L0WiredCapSeparation.lean)
now derives thirteen actual internal edges and eleven distinct vertices
from the facial periods and the same source colouring. An unexpected
internal pairing among the seven candidate ports initially yields an exact
cyclic five-edge cut in the original graph. The
[spherical exposure theorem](../../../lean/mettapedia/Mettapedia/GraphTheory/FourColor/L0WiredCapCyclicFiveExposure.lean)
now excludes it for this concrete cap: every extra edge either closes a
forbidden short path or splits the remaining boundary into two orbits,
whereas the independently derived connected complement forces one orbit.
Ordinary cyclic-five connectivity suffices. These geometric roots use no
repair table. Source-pattern supply in larger minimum regions remains open.

The [native repair](../../../lean/mettapedia/Mettapedia/GraphTheory/FourColor/L0WiredCapNative.lean)
now acts on the original path exterior. Its eleven-vertex recognition
constructs the exact cap decomposition, proves the order of every original
port, and derives outside connectedness and noncrossing from spherical
geometry and actual cut counting. The history transports whole colourings
and actual component selections; it starts from the exact supplied native
field. Under the independently admitted endpoint conditions, it reconstructs
the literal larger rim. The
[face-conditioned supplier](../../../lean/mettapedia/Mettapedia/GraphTheory/FourColor/L0WiredCapNativeRecognition.lean)
joins recognition and selection on the spherical cyclic-five domain.
It assumes no occurrence, accepted profile or successful intermediate field.
The [nineteen-root audit](../../../lean/mettapedia/Mettapedia/GraphTheory/FourColor/L0WiredCapNativeAudit.lean)
uses only standard axioms and excludes the complete Four Colour theorem.
No new repair table or catalogue dependency is added. The remaining universal
obligation is to supply this source pattern and alternating boundary in
every trapped native class, or to repair the remaining alternatives.

For the aligned two-pentagon branch, the
[marked-region supplier](../../../lean/mettapedia/Mettapedia/GraphTheory/FourColor/L0MarkedPentagonPair.lean)
now derives the alternating boundary from the actual marked component and
the same canonical source colouring. The
[native consumer](../../../lean/mettapedia/Mettapedia/GraphTheory/FourColor/L0MarkedPentagonNative.lean)
derives the original path witness and constructs a physical repair from
the literal restriction of that field, followed by larger-rim reconstruction.
The [eleven-root audit](../../../lean/mettapedia/Mettapedia/GraphTheory/FourColor/L0MarkedPentagonAudit.lean)
uses only standard axioms and excludes the complete Four Colour theorem.
The [58-to-62 replay](../../../tools/fourcolor/classical/l0-marked-pentagon-replay.json)
checks one retained graph and two actual switches, without a colouring or
history search. The other root placements and larger marked regions remain
the coverage obligation; no catalogue entry is removed.

The [exact orientation check](../../../tools/fourcolor/classical/l0-cap-orientation-obstruction.json)
shows why another branch is necessary. On the retained 40-to-44 site,
neither path direction nor a global mirror supplies the cap's joining edge.
The target correspondence fixes the entire exterior. This failure is
independent of colouring; it rules out covering all native sites with this
cap alone, while leaving the global L0 contract open.

There is a further [root-one exchange obstruction](../../../lean/mettapedia/Mettapedia/GraphTheory/FourColor/L0RootedExchangeForkObstruction.lean).
At an independently replayed native site with a two-pentagon marked side,
both orders of the two rooted exchanges miss the finishing domain. The
endpoints have the same six port colours while differing on twenty-eight
exterior edges. Lean verifies all four actual component moves, all five
smaller-path witnesses, and failure of every initial fixed-pair phase.
The [replay](../../../tools/fourcolor/classical/l0-rooted-exchange-fork-replay.json)
checks the native geometry and exact correspondence with those fields;
the [audit](../../../lean/mettapedia/Mettapedia/GraphTheory/FourColor/L0RootedExchangeForkAudit.lean)
checks the proof dependencies. This excludes that two-order argument,
without asserting that the class permanently avoids repair. Indeed, a
different red/purple component at the same first intermediate field
reconstructs the literal larger rim. That alternative is checked in the
same module and replay.

The [single-contact law](../../../lean/mettapedia/Mettapedia/GraphTheory/Kempe/SingleContactGrowth.lean)
gives a uniform progress mechanism for interacting cycles. If two actual
colour-pair cycles share exactly one edge, switching one puts every other
edge of the marked cycle and two new edges in one strictly larger component.
The [blue-window lens](../../../lean/mettapedia/Mettapedia/GraphTheory/FourColor/L0BlueClosingLens.lean)
retains the same actual outside field in two local attachments and forces
one such junction under its explicit window hypotheses. Outside paths
have arbitrary length.

The [native blue source theorem](../../../lean/mettapedia/Mettapedia/GraphTheory/FourColor/L0BlueClosingNative.lean)
now derives a twelve-vertex core and its eight-port outside from the marked
pentagons, canonical original path colours and blue closing edge. All
thirteen readings are distinct. The last old-path vertex stays outside;
possible return attachments at that vertex are retained. Girth, cap
exposure and colour exclude extra core edges. The blue matching stays on
its own side and the eight-port cut bound proves the complement connected.
The complete dart occurrence derives the literal cyclic order, proper
source restriction and noncrossing for every proper future outside field.
The [core replay](../../../tools/fourcolor/classical/l0-blue-core-replay.json)
checks that source correspondence and both local attachments. The native
class-count law above now supplies blue selection for this marked source.
Continued geometric supply after growth, larger marked regions and
unrestricted L0 remain open.

The [retained example](../../../lean/mettapedia/Mettapedia/GraphTheory/FourColor/L0SingleContactGrowthExample.lean)
kernel-checks the whole components, fixes the original path including its
ports, and enlarges the marked component from eight to forty edges.
The [replay](../../../tools/fourcolor/classical/l0-blue-junction-replay.json)
checks its native 40/44 geometry, correspondence with both attachments,
and subsequent literal larger-rim reconstruction. These fixture geometry
and reconstruction checks remain program evidence. The
[twenty-seven-root audit](../../../lean/mettapedia/Mettapedia/GraphTheory/FourColor/L0BlueJunctionAudit.lean)
uses only standard axioms, with no repair table or complete Four Colour
dependency. Repeated exchange supply and universal classwise selection
are still unproved; no coverage entry or certificate dependency is removed.

The [Hamiltonian input replay](../../../tools/fourcolor/classical/l0-hamiltonian-replay.json)
adds a native 46-to-50 pair with three Hamiltonian colour-pair factors.
It has no closed exterior component, and all current pair phases miss the
rim co-closure. Keeping the smaller path colourable throughout an arbitrary
preparation cannot repair this input. Its actual two-switch repair passes
through a field extending neither patch. The complete finite phase invariant
and literal endpoint colourings are program checked, not Lean checked.
This input is not a global minimum; the existential minimum-orbit candidate
and the full class-selection contract remain open.

The [complete defect-observation theorem](../../../tools/fourcolor/classical/kempe-defect-observation-measurements.json)
provides a faithful representation for this geometric investigation.
The complete uncoloured non-singular-edge set and one ordered cubic root
star determine a proper colouring on any connected retained vertex graph.
Its native six-port consumer proves this for every proper exterior field,
including the ports. The proof retains all internal edge identities and
cyclic stars. It does not bound interface width or supply a useful switch.

The [capped-corridor result](../../../tools/fourcolor/classical/capped-corridor-cursor-depth-measurements.json)
now closes an unbounded constructor family: literal two-row deletion,
independent whole-tube facial recognition, strict class-preserving descent,
compatible reconstruction and a native twenty-vertex base. Its face and
cursor guards are derived at every height and attachment phase, including
both smaller maps. The
[worked account](tube-example/README.md#an-unbounded-capped-constructor-family)
explains descent, construction and shared colouring witnesses. General
geometric supply remains open, and the classical counts are unchanged.
The [growing-cap source result](../../../tools/fourcolor/classical/refined-source-topology-measurements.json)
now derives the full connected, bridgeless spherical cubic source geometry
at every positive triangular refinement frequency. Coarse paths lift to the
fine cells, short faces exclude actual bridges, and the retained corner
fibres give twelve pentagons and Euler's equation. The actual caps and row
witnesses supply a native one/two-row terminal; every proper final input
reconstructs the source. Two reductions use one intermediate colouring.
The source geometry is proved rather than passed as a hypothesis. Recursive
enlarged-class recognition, universal branched or chorded repair and
arbitrary planar coverage remain open. No new growing colour table or
classical dependency saving is claimed.
The [changed-interior stopping branch](../../../tools/fourcolor/classical/residual-interior-exchange-measurements.json)
now preserves the original ring occurrence and all thirty-six stopping
paths after exchanging two actual cap attachments. Its universal
reconstruction passes through 336, 264 and 192 vertices, and a native base
closes every aligned odd-height corridor. The equal-size exchange keeps
one joint colouring witness under an explicit leg-colour equality; the
subsequent row deletions supply strict descent. This is one cap-interior
variation, not independent cap growth or general planar coverage.
The [pentagonal-stop result](../../../tools/fourcolor/classical/pentagonal-stop-measurements.json)
now proves why equal-width continuation fails: a pentagonal face joins two
candidate names at the same original vertex. The actual reduction-or-stop
consumer retains this exact rotation slot and the joint colour constraint.
The vertex guards are now derived uniformly: the candidates are outside the
entire old shore, and their only identifications are the adjacent pentagonal
joins. The complete interface is now proved while retaining original internal
chords: all old incoming ports remain, and exactly the unpaired hexagonal
output candidates form the enlarged shore's boundary. Explicit indexing
equivalences retain their original positions. Chord endpoints observe one
shared colour. The 24-root audit checks these laws and their actual-cut consumer.
The [expanded replay](../../../tools/fourcolor/classical/pentagonal-collar-boundary-probe.json)
finds a 26-vertex counterexample to unconditional chord exclusion and passes
the revised contract on all 1,204 observations across 181 maps. Compatible
strict reduction and subsequent geometric supply remain open; this is progress
on the stop obligation, not its completion.
The distinction-interface milestone is `c65fa92ec`; the latest adjacent-cap
laws and their scope are recorded in the
[replay receipt](../../../tools/fourcolor/near-linear/cap-lift-selection-measurements.json).
The [path-fold geometry](../../../tools/fourcolor/near-linear/fold-geometry-measurements.json)
and [neighbour-controlled reconstruction](../../../tools/fourcolor/near-linear/neighbour-release-measurements.json)
record the induction and repair laws and their remaining selection obligations.
The [geometric preparation law](../../../tools/fourcolor/near-linear/hole-preparation-measurements.json)
now consumes every fan induction input without assumed component guards.
Successful continuation of its prepared ends remains open.
The [joint boundary geometry](../../../tools/fourcolor/near-linear/component-boundary-measurements.json)
now supplies complementary connection alternatives for every exterior
colouring, and interprets shared component choices as physical joint histories.
The [nine-layer boundary game](../../../tools/fourcolor/near-linear/planar-boundary-game-audit.json)
remains program evidence; useful-update selection and full restoration are
not yet kernel checked.
The [finite-profile interpretation](../../../tools/fourcolor/near-linear/boundary-profile-measurements.json)
now proves that component labels preserve equality, connected boundary runs
share a choice, and label decisions realize actual joint colouring histories.
This supplies the physical interpretation of finite choices; completeness
of the enumeration and selection of a successful choice remain open.
The [crossing selector](../../../tools/fourcolor/near-linear/crossing-repair-measurements.json)
now supplies a successful one-component repair for one explicit boundary
pattern from complementary planar connection alternatives. Its whole-map
consumer restores all three holes and coordinates every compatible initial
five-vertex witness with the same reconstructed colouring. All-input
selection, varying internal constructors and independent coverage supply
remain open.

## Earlier account at the 629-certificate stage

- The audited classical endpoint retains 633 coverage configurations and 629
  original certificate dependencies. Four dependencies and 619 independent
  discharging computations have shared replacements; no coverage entry has
  been removed.
- Actual colouring witnesses compose on a common seam. Uniform tube, cap,
  prism and diamond laws have literal reconstruction consumers under their
  stated hypotheses. Some retain finite repair certificates; these costs are
  distinct from structural compression.
- Uniform three-port history lifting and projection retain the complete
  exterior field, coordinate closed internal components, and use the same
  terminal patch witness for L0 reconstruction. The sixteen-root audit uses
  only standard axioms and no complete Four Colour endpoint. Geometry,
  fullerene closure and successful selection on the remaining core are
  separate obligations.
- The classwise global L0 contract is unproved. A small independent program
  replay on a 40-to-44-vertex fullerene pair refutes two proposed selectors;
  it does not exhibit a trapped physical class. No catalogue entry or
  classical certificate dependency is removed by these results.
- Two opposite pentagonal caps and a width-five corridor now give a complete
  native family induction at every even additional height. Deleting two rows
  retains the original cap and prefix stars, advances the right attachment
  by one port and loses exactly twenty vertices. Every smaller colouring
  reconstructs; the actual cursor independently supplies the facial guards.
- The new [general distinction law](../../../lean/mettapedia/Mettapedia/Cybernetics/DistinctionCalculus/PartitionedBoundary.lean)
  supports exact region-labelled updates, coarsening and common refinement.
  Its [D0099 consumer](../../../lean/fourcolor-classical/MettapediaFourColor/BoundaryDistinction.lean)
  reconstructs the full source through every admitted finite history.
  One shared interior witness and proper final boundary remain explicit.
- The [independent report census](../../../tools/fourcolor/near-linear/boundary-distinction-measurements.json)
  has 44,040 common-refinement profiles among 44,286 labelled proper
  boundaries. It is evidence of information growth, not a minimum-interface
  lower bound or a compression saving.
- The [adjacent-cap law](../../../lean/fourcolor-classical/MettapediaFourColor/KempeCupSplice.lean)
  preserves noncrossing at arbitrary boundary width and retains the exact
  original-component choices through closing and readback. Its parity law
  proves that guarded cap histories cannot manufacture the selected corner
  pair. [Reverse lifting](../../../lean/fourcolor-classical/MettapediaFourColor/KempeCupLift.lean)
  transports coherent choices through any finite cap history, determining
  the hidden updates jointly. The [D0099 selector](../../../lean/fourcolor-classical/MettapediaFourColor/AdjacentCapSelection.lean)
  derives the matching and exit from each accepted original exterior of the
  three base forms. Both exits reconstruct all nineteen source vertices
  using two explicit core-colouring formulas and retain the same exterior
  chromogram. No caller-supplied route or new strategy table is required.
- The selector's thirty-two-root audit passes. The six routing modules replay
  in 27.264 frontend seconds with dependencies already built. This local cost
  is not a whole-proof saving or a colouring-algorithm runtime bound.
- Two [parameterized cap laws](../../../lean/fourcolor-classical/MettapediaFourColor/StripCrossCapRepair.lean)
  repair six further original inputs by shared component anchors and
  existing symbolic continuations. Their
  [actual graph consumer](../../../lean/fourcolor-classical/MettapediaFourColor/StripCapReconstruction.lean)
  reconstructs source and exterior colourings agreeing at all eleven ports;
  planar disk geometry supplies exterior closure. The
  [receipt](../../../tools/fourcolor/near-linear/variable-cap-repair-measurements.json)
  records the fourteen-root audit, finite colour-and-partner checks and
  replay cost. No matching or full-colouring table is added.
- A further [shared selector](../../../lean/fourcolor-classical/MettapediaFourColor/StripAlternatingEntry.lean)
  repairs all three alternating R0 inputs. It selects one or two whole
  components from up to four jointly retained anchor partners. Two
  continuation forms reuse that argument and reconstruct through exact
  source ear relations. [Materialized relation evaluation](../../../lean/fourcolor-classical/MettapediaFourColor/StripSourceDecision.lean)
  retains the same shared witnesses for arbitrary boundary colours.
- The [actual-map consumer](../../../lean/fourcolor-classical/MettapediaFourColor/StripAlternatingReconstruction.lean)
  reconstructs the entire graph and proves that its retained exterior is
  strictly smaller, under explicit occurrence, complete-star and admitted
  initial-colouring hypotheses. Its [receipt](../../../tools/fourcolor/near-linear/alternating-cap-measurements.json)
  records the eighteen-root audit and 141.160-second replay. The five new
  modules contain 24,398 bytes; no strategy, matching or colouring table
  is added.
- Twelve of the fifteen displayed inputs are repaired without additional
  strip geometry. The [geometric edge law](../../../lean/fourcolor-classical/MettapediaFourColor/StripCapEdgeRelease.lean)
  repairs the three R3 inputs under a ten-vertex triangle strip and local
  degree bounds. It isolates one actual component and uses one shared core
  colouring. Automatic input supply, replacement-class preservation,
  independent geometric supply and global termination remain open. No
  coverage entry or classical certificate dependency is removed.
- A separate [actual-exterior fibre replay](../../../tools/fourcolor/near-linear/audit_actual_fibre_supply.py)
  now checks every colouring of the existing sphere's induced exterior.
  All 54,988 colourings, up to palette renaming, reach direct full-source
  extension in at most three actual component switches. The
  [receipt](../../../tools/fourcolor/near-linear/actual-fibre-supply-measurements.json)
  includes independent reconstruction of every input, including the 287
  colourings requiring three switches. This is program evidence on one
  fixture, not a uniform Lean input-supply theorem or geometric coverage.
- The [next bounded test](../../../tools/fourcolor/near-linear/joint-prefix-supply-measurements.json)
  covers eight actual exteriors retaining the source stars, triangle strip
  and degree guards. All 462,694 normalized exterior colourings reach
  extension without decreasing their ear prefix, but 5,801 have no strictly
  progressing component-union query. Neutral preparation is therefore
  needed for that policy. All 210,750 joint colourings retaining seven core
  vertices can be repaired to admit the last vertex. These are finite tests.
- The [joint transport law](../../../lean/fourcolor-classical/MettapediaFourColor/StripJointPrefixTransport.lean)
  is uniform over omitted core sets and actual joint histories. It preserves
  common source witnesses at the endpoint and supplies a physical exterior
  history. The [sphere consumer](../../../lean/fourcolor-classical/MettapediaFourColor/StripJointPrefixExample.lean)
  supplies the actual readings; the six-root audit passes. Selecting a
  useful update from independent geometry remains the missing theorem.
- [Structural preparation](../../../lean/fourcolor-classical/MettapediaFourColor/StripSpinePreparation.lean)
  removes a favourable-hidden-colouring assumption. The path left after
  omitting core vertices 0, 2 and 5 has a relative degree-three order,
  including its exterior attachments. The relative Las Vergnas–Meyniel
  argument supplies an initial witness for every exterior colouring and
  lifts every exterior Kempe history to any compatible path witness.
  Exact core stars suffice in arbitrary finite exteriors. The
  [physical consumer](../../../lean/fourcolor-classical/MettapediaFourColor/StripSpinePreparationExample.lean)
  uses this law in the existing geometric cap repair; the eleven-root audit
  passes. Useful arbitrary-input hole restoration, replacement-class
  preservation and independent occurrence supply remain open.
- The earlier eight fixtures all have degree six at boundary port eight,
  where the existing diamond alternative applies in a minimal counterexample.
  A [new degree-seven fixture](../../../lean/fourcolor-classical/MettapediaFourColor/StripHighPortExample.lean)
  retains the exact source stars and facial reading. Lean proves that one
  input defeats every one-pair component union and every static complementary
  pair batch, even with preparation of the two degree-three corners before
  and after. The [obstruction](../../../lean/fourcolor-classical/MettapediaFourColor/StripQueryObstruction.lean)
  uses connected-chain root choices and the interpreted source relations.
  Two sequential component switches, followed by a corner switch, reconstruct
  the whole sphere. The second support is not an original component; applying
  it before the first switch makes a literal edge monochromatic.
  The [bounded replay](../../../tools/fourcolor/near-linear/high-port-selector-measurements.json)
  repairs all 49,354 normalized exterior colourings with a sequential revision.
  One-round repair misses 2,521 preparation classes; a static complementary
  batch still misses 939. The [proof receipt](../../../tools/fourcolor/near-linear/high-port-obstruction-measurements.json)
  records the fourteen-root audit and retained verification costs. These results
  determine a tested change of repair policy, not a uniform two-round bound,
  flatness classification, independent supply theorem or catalogue saving.

## Detailed development

The path fold now has uniform planar contraction geometry and exact colour
transport. Its raw smaller dual remains planar, bridgeless, plain and
precubic, with four fewer darts. An induction colouring supplies a proper
quotient colouring and a compatible five-vertex preparation. The
[neighbour-release law](../../../lean/fourcolor-classical/MettapediaFourColor/StripNeighbourRepair.lean)
then reconstructs the source over explicit initial colour lists and actual
component connections: one switch changes three neighbours, a fresh
singleton switch releases a boundary vertex, and one core formula colours
all eight internal vertices. Its
[whole-map consumer](../../../lean/fourcolor-classical/MettapediaFourColor/StripNeighbourReconstruction.lean)
glues this colouring to the repaired exterior and lifts any compatible
old five-vertex witness to the common endpoint.

Two actual planar spheres supply smaller-map inputs and consume that law.
A [palette obstruction](../../../lean/fourcolor-classical/MettapediaFourColor/StripFoldRepairInvariant.lean)
shows that their proper intermediate exterior leaves the auxiliary folded
input class. Quotient compatibility is an induction entrance condition,
not an invariant needed by this repair. The twenty-three-root audit excludes
complete Four Colour endpoints and bulk repair tables. Uniform selection
from arbitrary induction colourings, a varying internal construction
parameter and independently justified geometric supply remain open.

The [joint triangle law](../../../lean/fourcolor-classical/MettapediaFourColor/StripTriangleBlocking.lean)
now isolates the final selection obstruction. A failed closing with a
nonempty seven-vertex witness relation has one available colour common to
every pair, or two available colours forcing one unordered pair. An unblocked
choice reconstructs the whole source and ambient graph while fixing the
current exterior. Both neighbour-release spheres consume this contract.
The [28-root receipt](../../../tools/fourcolor/near-linear/triangle-blocking-measurements.json)
records a short shared proof with no strategy table. Earlier empty relations
remain a separate branch; this classification does not supply a successful
repair or geometric coverage.

The records below retain their specific theorem scopes and historical
milestones. The current overview above separates the integrated endpoint,
local family results, conditional coverage and finite experiments.

The current assembly additionally consumes a shared joint-profile certificate
for the diamond cores and a general boundary-split law transferring repair from
configuration 2 to configuration 1, and configuration 6 to configuration 3.

The wheel family now has a complete local proof. The
[checked source repair](../../../lean/fourcolor-classical/MettapediaFourColor/WheelFamilyChecked.lean)
handles all proper zero-sum thirteen-port input traces of D3009. One boundary-collapse
argument supplies all six ordered two-five variants, with no separate
target repair tables. Complete embedded occurrences and strict two-vertex
descent reconstruct genuine ambient colourings; two GSLT sectors share the
same centre and seam choices. This closes a repair assumption in the
shared-fan coverage bridge, yielding an actual adjacent pair of flat sevens.
The remaining task is the joint geometric closing law and universal supply.
The [receipt](../../../tools/fourcolor/near-linear/wheel-family-measurements.json)
separates the finite source base, uniform transfer, retained geometry checks
and unchanged classical coverage count.

A [first seam closing law](../../../lean/fourcolor-classical/MettapediaFourColor/RuleFanTripodSupply.lean)
now connects a concrete part of that classification to the completed tripod
repair. The retained six-star has two adjacent free neighbours. When their
degrees are seven and six, in either order, a degree-five outer tip across
their shared edge supplies all four tripod faces and all six degrees.
The complete boundary and genuine colouring reconstruction follow from the
shared geometric theorem. Thus a minimal counterexample must avoid that tip.
When the seven has a unique high neighbour, the same tip must have degree
six or coincide with that very neighbour. This is precisely the joint
information the next overlapping view must retain. It neither settles
those remaining possibilities nor removes a classical coverage entry.

A [joint charge law](../../../lean/fourcolor-classical/MettapediaFourColor/JointTripodRuleSupply.lean)
now makes another piece of that information usable. Three incoming rule
matches around two adjacent six-to-seven edges force the same tripod.
The intermediate six is shared by the readings, rather than chosen afresh
for each rule. Thus the three unit contributions have sum at most two
in a minimal counterexample: if all three apply, the completed tripod
reconstructs a colouring after strict reduction. This connects charge
bookkeeping to the compositional geometric repair. The surrounding
flat-neighbourhood classification still has to show that its residual
cases violate this or another proved constraint. The classical coverage
count is unchanged.

The [next exact identity](../../../lean/fourcolor-classical/MettapediaFourColor/PuncturedCyclicCharge.lean)
retains the high-neighbour boundary of this charge calculation. Low
neighbours can be accounted for locally, provided each tip retains its
adjacent degree guards. Transfers between high vertices stay signed.
When two views are joined, their shared transfer cancels; any additional
high-neighbour input remains visible. In particular, two flat sevens
whose only high edge joins them have combined low budget twenty.
The [actual-map consumer](../../../lean/fourcolor-classical/MettapediaFourColor/PuncturedPairCharge.lean)
also derives the preceding tripod constraint directly from a consecutive
`5–6–6–5` neighbour segment: a degree-five outer tip between the sixes
would supply the full reducible tripod. This is a local constraint for the
joint classification, not yet its closing theorem. The remaining task is
to show that every residual flat pair, path or triangle violates some
proved constraint while retaining its genuine shared boundary. The
[receipt](../../../tools/fourcolor/near-linear/punctured-charge-measurements.json)
separates these Lean laws from finite tests and unchanged coverage counts.

The [rooted development](../../../lean/fourcolor-classical/MettapediaFourColor/SevenPairSectorRecognition.lean)
constructs the next sector from a single actual edge. Twenty-two triangle
attachments retain the same vertices, and one general closing law uses
their degrees to close the remaining seams. All 31 facial correspondences
are proved; a caller checks the fifteen retained degrees. This separates
the geometric construction from the still-open classification that must
supply those degrees or an alternative reduction. No global injectivity
of the chart is assumed.

A [shared seven-pair sector](../../../lean/fourcolor-classical/MettapediaFourColor/SevenPairSector.lean)
now supplies one geometric continuation. Its chart retains fifteen degree
observations and the same directed transfers across the common high edge.
If three marked outer vertices all have degree five or six, the second
seven receives at least eleven net units against its initial deficit of ten.
Thus flatness forces a degree-at-least-seven vertex at one of those positions.
In the actual minimal map, cyclic order and facial triangles separate that
vertex from both selected centres. It lies within two edges of the second
centre; the retained radius-five degree bound makes it exactly seven.
Six further chart degrees remain unrestricted. The new vertex can still
coincide with another previously observed vertex, and its flatness is not
asserted. The next task is to construct this chart from the relevant
shared-fan branches or supply a certified alternative reduction.
The [receipt](../../../tools/fourcolor/near-linear/seven-pair-sector-measurements.json)
records the exact profile, retained finite checks and unchanged coverage
counts. A separate program check realizes the profile and its low guards
in a 32-vertex triangulated sphere; that example is not Lean-certified.

The next joint-neighbourhood test has identified two concrete four-triangle
cores, the D0051 fan and D0052 tripod. One
[Lean geometry proof](../../../lean/fourcolor-classical/MettapediaFourColor/FourTriangleCore.lean)
now handles both shapes: the four face readings retain their shared
vertices, cyclic intervals prevent collisions, and the minimal-map facial
law excludes additional core edges. The complete source graphs now have
[exact bridges and repair](../../../lean/fourcolor-classical/MettapediaFourColor/FourTriangleRepair.lean):
the fan matches classical configuration 33 in its source orientation, and
the tripod matches configuration 37 with orientation reversed. Full rank
coverage gives repair on all proper ten-port inputs, reusing those two
certificates. One actual-map argument then reconstructs colourings after
strict two-vertex descent from either complete occurrence.
The [boundary completion](../../../lean/fourcolor-classical/MettapediaFourColor/FacialBoundaryScheme.lean)
now works uniformly for the two earlier chain layouts, the fan and the tripod.
A boundary port is read once from its owner, and triangle closure forces
agreement with its second reading at a seam. The result preserves all
source edges and complete core rotations, including the shared choices.
For both layouts, [four faces and six degrees](../../../lean/fourcolor-classical/MettapediaFourColor/FourTriangleCompletedOccurrence.lean)
now supply the complete occurrence and hence actual strict reconstruction.
The tripod uses a proved reflection of its entire source disk: edges,
degrees, core turns and ordered boundary are transported together. This
aligns the positive geometric completion with the reversed classical repair
presentation. Universal occurrence supply remains separate. This step removes
no certificate dependency or coverage entry; its [receipt](../../../tools/fourcolor/near-linear/facial-boundary-measurements.json)
records the shared theorem, consumers and audit.
The motivating spherical example also separates a larger observation
radius from a larger repair vocabulary: widening to radius three still
misses all the tested diamond, chain and wheel cores, while the new tripod
core lies within radius two. Only the two selected centres are flat there;
the full shared-fan coverage conjecture retains stronger hypotheses.

The open-piece idea in Goertzel and Fable's compositional note now has a
kernel-checked realization: graph constructions carry actual colouring
witnesses, gluing composes those witnesses, and boundary matrices count them.
A complete classical reconstruction supplies compatible choices for every
bridgeless spherical cubic source map. It also proves four-colourability for
every finite simple graph supplied with a noncrossing drawing in the plane.

The complete proof uses classical reducibility and discharging. The original
proposal to obtain a small generating base from uniform corridor geometry and
finite profiles remains a separate research programme. The present connection
is useful in both directions: the compositional library explains reconstruction,
and the classical proof supplies concrete obligations for further compression.

Start with the [completed theorem][complete], the [integration guide][package],
and the [compression ledger][ledger]. This guide connects them to the original
plan. The [long companion][companion] preserves the detailed development and
earlier attempts; its older sections are historical snapshots.

The latest geometric classification handles both free positions
in the retained six-star. A flat degree-seven first free centre supplies
the existing single-five wheel or a new high neighbour. At a flat degree-seven
second free centre, the
[new theorem](../../../lean/fourcolor-classical/MettapediaFourColor/SecondFanResidual.lean)
gives a further high neighbour, a single-five wheel, or an exact two-five
profile. That last profile spends its entire charge budget: one outer
five-tip and no extra transfers. The geometry is proved independently of
repair. The separate complete consumer now supplies the full D3009 repair
contract from its kernel-checked finite certificate.

The next family now reuses that same source repair. A
[boundary-triangle collapse](../../../lean/fourcolor-classical/MettapediaFourColor/TwoFiveWheelRepair.lean)
changes any one of the six degree-six rim vertices to degree five. Lean
checks the entire graph, cyclic stars and ordered boundary for all six
positions; the one repair-transfer theorem covers every placement.
The transfer is parameterized by the source repair; the complete consumer
now supplies it, with no additional per-position repair certificates. The
[colouring equivalence](../../../lean/fourcolor-classical/MettapediaFourColor/TwoFiveWheelColouring.lean)
retains the joint exterior and composes two GSLT sector witnesses through
the same centre and both seam colours. This is a direct use of compositional
repair to explain a family.

The [shared geometric completion](../../../lean/fourcolor-classical/MettapediaFourColor/WheelBoundaryCompletion.lean)
now constructs the original wheel and all six targets inside the actual
minimal facial dual. Each boundary vertex is read from a complete rim star;
triangular closure identifies the shared corners, and short-cycle laws
exclude collisions. The second five is selected from the actual neighbour
orbit, retaining both marked neighbours and the same centre. Thus the
[second-fan classification](../../../lean/fourcolor-classical/MettapediaFourColor/SecondFanWheelOccurrence.lean)
supplies a new high neighbour or a complete one-five or two-five wheel,
with the exact charge observations retained.

The [common reconstruction](../../../lean/fourcolor-classical/MettapediaFourColor/TwoFiveWheelRepairGeometry.lean)
now completes the geometric bridge for all six targets. Exact Y/H programs
supply the source disks, the recognised occurrences supply their injective
ambient readings, and the same marked contract uses strict two-vertex
descent. One source repair then reconstructs each ambient colouring. Thus
both wheel alternatives at the second flat centre are excluded by the same
full D3009 repair premise, leaving an actual new high neighbour.
This premise is now certified and supplied in `WheelFamilyChecked`; broader
occurrence supply and universal coverage remain open. No unavoidable-set
entry is removed.

The [next coverage bridge](../../../lean/fourcolor-classical/MettapediaFourColor/RuleFanSevenCluster.lean)
uses both wheel outcomes to supply an adjacent pair of flat sevens from the
same shared fan. It preserves the selected fan position, excludes returning
to the original receiver, and exposes three joint views: a unique-high-neighbour
pair, an induced three-centre path, or a facial seven-triangle. All complete
radius-two views fit within radius five. The theorem transports the same
resulting occurrence once the corresponding joint closing law is proved;
those closing laws remain open. This connects the existing repairs to the
geometric inputs of the newer paper's Lemmas 8.5 and 8.6.

A completed geometric test concerns two overlapping exceptional neighbourhoods
in the newer catalogue. Their shared rotation forces the D1774 core. Its
[collision alternative](../../../lean/fourcolor-classical/MettapediaFourColor/ExceptionalCoreCollision.lean)
produces an actual nonfacial triangle whenever core injectivity fails. In the
graph-backed minimal regime, the existing three-edge-cut theorem proves that every
such triangle is facial, excluding that branch. The resulting induced core,
eleven-port completion and exact compiled query are checked.

This gives a concrete instance of the construction-or-obstruction approach:
retain the attempted construction, and turn failed identification into a
geometric witness that an existing reduction can exclude. It is not yet a
general theorem for arbitrary triangle construction programs.

The exceptional closing branch is now complete in the graph-backed
vertex-minimal counterexample domain:

```text
aligned exceptional neighbourhoods
    -> actual induced core and joint boundary        proved
    -> cyclic stars and faithful core darts          proved
    -> injective embedded disk                      proved

smaller adjacent-pair cap
    -> colouring from vertex minimality             proved
    -> original conserved field, one zero edge       proved
    -> contract colouring on the same actual dual    proved

contract colouring + D1774 finite repair
    -> compatible exterior and reconstructed colouring
    -> contradiction to minimality                  proved

zero-charge neighbourhood -> reduction or exceptional X
                     classification still open
```

The [local reconstruction](../../../lean/fourcolor-classical/MettapediaFourColor/ExceptionalLocalRepair.lean)
uses one explicit embedding throughout. Different boundary labels may coincide;
the proof retains those identifications while establishing that the off-perimeter
darts are distinct. A general
[kernel-to-disk theorem](../../../lean/fourcolor-classical/MettapediaFourColor/FaithfulKernelEmbedding.lean)
replaces the reference consumer's global Birkhoff-ring and pentagonal hypotheses
with local injectivity and edge reflection of the same kernel map. Complete
cyclic stars and the already proved induced core supply those facts for D1774.

`ExceptionalLocalRepair.overlap_supply` now supplies the specified second
centre and the joint closing law. Classification from zero charge remains an
explicit input; the lower-degree branches, residual alternatives and global
coverage are also open. The actual starting witness uses vertex minimality,
without equating it to reference dart-minimality. D1774 retains its checked
finite repair certificate, and this step removes no additional certificate or
coverage entry. The
[coverage ledger](../../../tools/fourcolor/near-linear/coverage-obligations.json)
and [receipt](../../../tools/fourcolor/near-linear/exceptional-exterior-measurements.json)
record the exact scope.

The remaining classification now has a certified executable foundation.
[Rooted rule traversals](../../../lean/fourcolor-classical/MettapediaFourColor/RuleTraversal.lean)
preserve the same actual occurrence through flips and rotations. All 84 source
rules are reached by 638 checked vertex traces, each using at most seven dart
operations. The [matcher](../../../lean/fourcolor-classical/MettapediaFourColor/RuleMatcher.lean)
checks the resulting candidate's complete degrees, edges and cyclic steps;
Lean proves this check equivalent to an actual rule occurrence, including
possible ambient vertex identifications. Its computed charge equals the
mathematical charge used by the coverage scaffold.

A [replayable program example](../../../tools/fourcolor/near-linear/flat-pair-probe.json)
has two adjacent flat degree-eight centres in a 42-vertex triangulation. A
`D0001` core lies in the union of their radius-two balls but neither ball alone.
Its flatness and that straddling core remain program evidence; other reducible
pieces already occur in the individual balls. The exact rotation and a
different local rule-pair consumer in the same graph are now checked in Lean.

The [joint rule-pair law](#from-interacting-charge-rules-to-an-actual-reduction)
combines rules 003_2 and 004_1 at the same degree-six neighbour. Five known
turns force the sixth, exposing a mixed diamond under a degree-five sender
guard. The actual-map consumer invokes strict reduction and colouring
reconstruction, so this joint profile is forbidden in vertex minimality.
At degree five the same path instead identifies its two outer corners. With
a degree-five remaining corner it gives the pentagonal diamond and a second
strict reduction. Combining both branches proves that a surviving pair with
a degree-five first sender must have shared degree five and remaining-corner
degree six. Finite examples witness both reduction branches. A bound or
classification for the surviving charge profiles is the next obligation.

A subsequent whole-neighbourhood test identifies a case where diamond-only
recognition needs another argument. A concrete flat eight/seven pair has no
mixed or pentagonal diamond core in the union of its radius-two balls, despite
passing the short-cycle obstruction check. It does contain the three-triangle chain `D0004`.
The [checked repair](../../../lean/fourcolor-classical/MettapediaFourColor/NearLinearChainRepair.lean)
transfers from classical configuration 7 through one exact boundary
subdivision; `D0004` needs no separate repair table. Its complete core occurrence
and conditional colouring reconstruction on the example are also checked.
This is the intended feedback between coverage and composition: an actual
remaining profile selects the next piece, and a shared operation supplies its
repair. The
[receipt](../../../tools/fourcolor/near-linear/chain-measurements.json)
records that transfer and its finite example.

The chain now also has an
[actual-map reduction](../../../lean/fourcolor-classical/MettapediaFourColor/ActualChainReduction.lean).
Six Y steps and five H steps construct its exact disk. Five complete cyclic
stars, the core degrees and distinct core vertices give an injective disk
embedding; boundary labels may coincide outside the core. Vertex minimality
supplies the starting singleton contract through the existing strict
two-vertex reduction. The transferred repair and the actual planar exterior
then reconstruct a colouring. No exterior-closure or initial-colouring
hypothesis is left to the caller. The 42-vertex example supplies the geometric
occurrence contract, including the complete rotation, in Lean.

This completes the local consumer for a supplied occurrence. The
[reduction receipt](../../../tools/fourcolor/near-linear/chain-reduction-measurements.json)
retains configuration 7 as the single base certificate and records no change
to the complete assembly's coverage or certificate counts.

Recognition now starts from a short degree word: a degree-six centre with
four consecutive neighbours of degrees `5,6,5,5`. The
[recognition theorem](../../../lean/fourcolor-classical/MettapediaFourColor/ChainFanRecognition.lean)
constructs the three-triangle core, proves it has no identifications or
extra core edges in the minimal domain, and grows the same eight-port
boundary. The complete observation lies within radius two. Its actual
reduction then reconstructs a colouring using the same retained base.
The [recognition receipt](../../../tools/fourcolor/near-linear/chain-recognition-measurements.json)
includes an exact recovery of the retained 42-vertex example. The next
coverage obligation is to derive this degree word or a certified alternative
from every surviving joint charge profile.

A subsequent boundary test shows why the size of the observed neighbourhood
must remain flexible. In a generated 162-vertex triangulation, an adjacent
flat degree-eight/degree-seven pair has neither of the two diamond patterns
nor the chain wholly inside its joint radius-two view. A chain is present
just across that boundary. Its centre is two steps from the degree-eight
vertex; all thirteen reconstructed vertices fit within radius four.

The [continued-rule theorem](../../../lean/fourcolor-classical/MettapediaFourColor/RuleChainRecognition.lean)
extracts the first three chain neighbours from one oriented charge rule.
Their degrees are `5,6,5`; a further degree-five observation completes the
chain around their degree-six centre. The existing strict reduction and
reconstruction therefore exclude this continuation in an actual minimal
counterexample. The same original rule witness bounds the full reconstructed
interface. No new repair certificate is introduced.

The [finite consumer](../../../lean/fourcolor-classical/MettapediaFourColor/ChainBoundaryExample.lean)
checks the rule reading, the continued chain, the crossed observation boundary
and the radius-four bound in Lean. Flat charges, spherical construction,
absence of the known cores in the original joint view, and the short-cycle
conditions have separate [program checks](../../../tools/fourcolor/near-linear/chain-boundary-audit.json).
This excludes a specific rule continuation; coverage of all surviving profiles
remains open. Enlarging the observation view is now a tested option alongside
adding another reduction family.

The [2026 near-linear algorithm](https://arxiv.org/abs/2603.24880) provides an
additional source of family and coverage arguments. The first
[kernel-checked bridge](../../../lean/fourcolor-classical/MettapediaFourColor/NearLinearDiamondRepair.lean)
identifies its catalogue entries `D0000` and `D0001` with our existing diamond
configurations, including their complete embedded graphs and ordered rings.
Relabelling commutes with the same boundary insertion, and both entries inherit
the shared repair rather than new independent rank certificates. The repaired
second-entry witness has a compatible GSLT insertion history. The shared finite
profile remains; the dependency audit excludes all original configuration
certificates and complete Four Colour endpoints.
This establishes reuse across presentations, with no further reduction of the
629 original dependencies or 633 coverage entries in the existing assembly.
The next compression question is whether boundary variations of a larger common
core admit one structural repair law. The newer paper's flat-region coverage
and coordinated Kempe repairs are separate obligations; neither follows from
the two-entry bridge. Source pins, attribution and the exact audit scope are in
the [receipt](../../../tools/fourcolor/near-linear/diamond-measurements.json).

The [shared-tip double diamond](../../../lean/fourcolor-classical/MettapediaFourColor/TwoDiamondConfigurations.lean)
is a direct component example. Configurations 3 and 6 contain two diamonds
sharing one tip. Each piece retains its possible centre and tip colours; one
joint choice identifies the shared tip colour. The resulting equivalence
preserves every constraint on the exterior and reconstructs actual colourings.

For a fixed proper exterior colouring `b`, the component relation is
`R(b) ↔ ∃ c, R_left(b, c) ∧ R_right(b, c)`: both witnesses must use the
same shared tip colour `c`. This is generally a relation between choices,
rather than a unique output for every input. A separate repair law supplies
successful choices from the permitted smaller-graph inputs.

```mermaid
flowchart LR
  L[First diamond choices] --> J[Agree on the shared tip colour]
  R[Second diamond choices] --> J
  J --> G[Assemble the whole graph colouring]
  G --> H[Interpret the actual reference hypermap]
```

The [GSLT interpretation](../../../lean/fourcolor-classical/MettapediaFourColor/TwoDiamondCompositionGSLT.lean)
proves exact compatible histories through these two operations for both
configurations. Forgetting tip agreement fails on a kernel-checked proper
boundary: the first diamond forces colour 3 and the second forces colour 0.
The [embedded split transfer](../../../lean/fourcolor-classical/MettapediaFourColor/TwoDiamondSplitRepair.lean)
then derives configuration 3's repair from configuration 6's existing base
certificate. The complete endpoint audit excludes configuration 3's original
certificate. Four original dependencies are now replaced, leaving 629;
the 633 coverage entries remain. No additional colouring-rank table is added.
A finite check confirms that the retained configuration 6 base covers every
proper nine-port input; no net saving in primitive checks or artifact size is claimed.

The [actual cubic disk](../../../lean/fourcolor-classical/MettapediaFourColor/TwoDiamondTangle.lean)
now connects this joint witness to configuration 3's twenty cubic vertices,
twenty-six internal edges and eight outgoing ports. Its embedding preserves
the original construction's vertex rotations and internal edge identities.
`joint_construction` proves that the GSLT route and this physical piece use
the same complete witness and boundary trace.

The [cycle replacement](../../../lean/fourcolor-classical/MettapediaFourColor/TwoDiamondCycleReplacement.lean)
replaces these twenty vertices by an eight-cycle with the same ordered ports.
Equal boundary face returns and Euler mass preserve the spherical, cubic,
connected and bridgeless map class in every fixed exterior, including
disconnected exteriors. The complete operation has twelve fewer vertices.
The [hub reconstruction](../../../lean/fourcolor-classical/MettapediaFourColor/TwoDiamondHubColoring.lean)
now proves that every smaller colouring reconstructs, with no extra exterior
closure or connectivity hypothesis. It may recolour the exterior. Geometry
and transport have no configuration-colour-certificate dependency; the repair
retains configuration 6's existing base certificate. This advances the
reconstruction part of the compositional plan while leaving arbitrary-source
recognition and global coverage separate.

The [receipt](../../../tools/fourcolor/classical/two-diamond-cycle-measurements.json)
separates these kernel statements from a bounded program test: all 258 proper
colourings of a literal eight-cycle exterior repair with at most two physical
component switches. That test does not establish closure for arbitrary
exteriors. This geometric step changes neither the 629 original certificates
nor the 633 coverage entries in the complete assembly.

The [exact face/edge bridge](../../../lean/fourcolor-classical/MettapediaFourColor/SourceTaitInverse.lean)
connects this physical construction to the reference's colouring language.
Conservation at every vertex puts both coordinates of a Klein edge field in
the literal cycle space. The spherical facial-boundary theorem supplies face
potentials whose differences recover every original edge colour. The
potentials have only one common colour-shift freedom; fixing one face makes
them unique. The [smaller-map consumer](../../../lean/fourcolor-classical/MettapediaFourColor/TwoDiamondCycleFaceTransport.lean)
preserves both component witnesses and all their shared seam colours through
the round trip. It uses no complete colouring theorem or configuration colour
certificate. This is exact transport of supplied witnesses, not a proof that
arbitrary boundary choices extend.
The [transport receipt](../../../tools/fourcolor/classical/source-tait-inverse-measurements.json)
records the nine-root dependency audit and both passing build gates.

The boundary bridge handles disconnected exteriors. A replayable
24-vertex simple spherical cubic bridgeless map of girth five has this source
disk with two exterior components; its faces are twelve pentagons and two
hexagons. This is independent program evidence against inferring exterior
connectivity from those hypotheses. An exhaustive check of all 8,388,607 vertex
bipartitions finds no cyclic cut below five; all twelve cyclic five-cuts
isolate five vertices. The example is not yet connected to a kernel-checked
decoder.

The general kernel proof instead uses one ordered eight-valent hub:

```mermaid
flowchart LR
  S[Supplied smaller-cycle colouring] --> F[Exact face-colour representation]
  F --> H[Colour the ordered boundary hub]
  H --> R[Repair within its closed reference trace]
  R --> E[Read back a genuine exterior colouring]
  R --> D[Reconstruct the joint diamond colouring]
  E --> G[Glue matching ordered ports]
  D --> G
```

The hub retains what the repair needs: the joint ordered boundary relation
and witnesses that reconstruct genuine exterior colourings. It preserves
spherical geometry and exterior cofaciality but has an eight-valent vertex;
the actual smaller induction map remains the cubic eight-cycle. The generic
`glue_of_closed_observation` theorem allows a sufficient closed observation
instead of demanding closure of all physical exterior assignments. This is
the successful-choice principle in a concrete consumer.

The [hub audit receipt](../../../tools/fourcolor/classical/two-diamond-hub-measurements.json)
separates this new strict reduction from the unchanged complete-assembly
counts. It uses the reference Kempe theorem and retained configuration-6
repair, not the complete Four Colour theorem. It does not extract a physical
Kempe-move program or give exact colouring counts. The next geometric target
is to recognize this disk from actual source face incidences and transport
the reduction back to that source; universal coverage remains open.

The [actual-occurrence consumer](../../../lean/fourcolor-classical/MettapediaFourColor/TwoDiamondOccurrenceReduction.lean)
now completes the source-transport part. Given an exact identification with
a literal vertex shore, it constructs the actual complementary exterior and
seam, applies the cycle reduction and reconstructs a colouring of the source.
The [generic occurrence adapter](../../../lean/mettapedia/Mettapedia/GraphTheory/FourColor/OpenTangleVertexOccurrence.lean)
proves that reassembly preserves vertices, edge pairs and rotations; every
assembled colouring transports pointwise. The complete operation removes
twelve vertices and excludes such an occurrence from a vertex-minimal
counterexample. It imposes no exterior-connectivity or extra normal-form
hypothesis. Its [audit receipt](../../../tools/fourcolor/classical/two-diamond-occurrence-measurements.json)
retains only the configuration-6 base in repair. The next obligation is to
derive the exact occurrence from useful face incidences, then prove supply
in a justified residual class. No further catalogue entry is removed.

For one complete example, see [ten charge checks from three representatives](reflection-example/README.md):
semantic bounds, a general reflection theorem, and an audited replacement in
the finished proof. It illustrates discharging compression; the diamond example
below now supplies three configuration obligations from a shared finite profile
certificate and a general split transfer.

For a complete example from the corridor idea, see
[compositional reductions for tube families](tube-example/README.md).
The latest [cyclic seam reduction](tube-example/README.md#two-row-deletion-with-a-cyclic-seam-shift)
removes two rows from any recognized tube of at least three rows, at every
width `k ≥ 2`. Rotating the attachment at one end by one port permits genuine colouring
reconstruction and preserves the source map class; exactly `4k` vertices
are removed. The complementary-ring law supplies this result without a new
finite colouring certificate. The earlier width-five exact-support theorem
remains available when preserving the original seam matching in both directions.

The [joint padded-cap law](tube-example/README.md#a-joint-colouring-law-for-padded-cycle-caps)
now yields a second uniform strict reduction: for every even `m ≥ 2`,
replace a literal `8m`-vertex cap by a `2m`-cycle. The smaller map remains
spherical, cubic, connected and bridgeless; every smaller colouring
reconstructs with the entire exterior fixed. A shared cyclic choice law
closes both varying and constant boundary words at even widths. Exact
representation transport excludes recognized members from a least
counterexample, and GSLT composition retains the joint boundary choices.
An independent all-five/six example reduces 96 vertices to 60.
The [coupled physical repair](tube-example/README.md#repairing-a-constant-cap-boundary)
now extends strict reduction to every `m ≥ 2` for exactly recognized caps
with connected exterior. Spherical geometry derives the actual noncrossing
component matching; an adjacent component switch repairs a constant boundary
and its shared cycle edge together. The repaired witnesses reconstruct an
ambient colouring. The exterior may change in this branch, and the GSLT cell
therefore retains the cap and its exterior as one joint witness. An independent
odd-width example reduces 50 vertices to 20. The new
[face-trace recognition](tube-example/README.md#recognizing-caps-from-their-faces)
constructs the exact cap-shore representation from actual face closures,
an injective vertex trace and short seam faces. A uniform reflection law
derives boundary exposure at every width. The same short seam faces now
connect successive exterior endpoints by one or two actual edges. Boundary
completeness and ambient connectivity prove that the entire exterior is
connected, removing that hypothesis from the actual face-derived strict
reduction. The [pentagonal recognition step](tube-example/README.md#pentagonal-cap-separation)
now derives forty distinct actual vertices through joint dart routes.
Normal form supplies the required girth, so this face-pattern consumer has
no supplied vertex-injection or exterior-connectivity hypothesis. It replaces
forty vertices by a ten-cycle and reuses the all-width colouring repair to
reconstruct the source. The retained compact certificate checks geometric
routes, not colourings. Separation at other widths, broader recognition,
disconnected odd-width exteriors outside this face pattern and global
coverage remain open. The complete classical catalogue
and certificate counts are unchanged.

The [combined occurrence replay](tube-example/README.md#a-residual-map-and-the-two-row-stopping-case)
now identifies a concrete residual: dual-and-truncation of GP(2,0) produces
a 240-vertex map with no matching diamond or padded cap, and at most two
hexagonal rows at every alternating orbit. This excludes universal coverage
by the presently recognized patterns in that unconditional fullerene scope.
A shifted free-wire replacement independently reduces this example to
168 vertices and reconstructs all original edge colours. The new uniform
colouring law proves that two rows accept every nonzero word paired with
its one-port shift, and reconstructs actual closed witnesses in any compatible
exterior. The strict free-wire reduction is now proved at every width
`k ≥ 3` when the exterior has two internally connected shores and the
opposite boundary face return. It removes exactly `4k` vertices, preserves
the map class and fixes every exterior dart colour during reconstruction.
The embedded-slab consumer excludes such rows in a minimal counterexample.
An independent replay verifies these geometric conditions in the saved
240-vertex example. The [short-face recognition theorem](../../../lean/mettapedia/Mettapedia/GraphTheory/FourColor/HexagonalTwoRowWiringRecognition.lean)
now derives both conditions from an actual embedded two-row slab and
five- or six-dart end faces. No separate exterior connectivity or return
hypothesis is retained. An eight-root dependency audit connects these
facts to the actual strict reduction and minimal-counterexample exclusion.
The [constructed-growth consumer](../../../lean/mettapedia/Mettapedia/GraphTheory/FourColor/HexagonalTwoRowGrowthReduction.lean)
now derives this two-row occurrence from a single recognized row with a
hexagonal seam. Its actual collar constructs the successor, with input order
exactly equal to the old output order. Short ambient faces then derive the
exterior conditions and the operation removes `4k` vertices, at every `k ≥ 3`.
Every smaller colouring reconstructs with the exterior fixed. Consequently
a minimal counterexample in the all-five/six-face class has a pentagonal seam
at every recognized starting row: no successful hexagonal extension is possible.
The raw simple alternating-cycle recognizer now locates such a pentagon at
an original outgoing cycle dart. A ten-root audit excludes classical endpoints
and finite tube stabilization. This strengthens the geometric stopping theorem;
initial cycle supply, nonsimple closing lobes and reduction at pentagonal stops
remain the coverage obligations. No catalogue entry is removed.

An [enlarged finite supply test](../../../tools/fourcolor/classical/family-supply-probe.json)
now examines 44 explicit maps, including eighteen isolated-pentagon sources
of orders 60–80 and their dual-and-truncate maps. Thirty-nine contain a
currently recognized reduction; five maps of orders 222–240 contain none.
Four have no simple complete alternating orbit; the fifth has six simple
starting rows, all stopping immediately at pentagons. Explicit colourings
and bounded dual-circuit diagnostics are retained. The shortest lobes in
these failures have lengths 31–35 and separate five pentagons from seven.
This finite obstruction changes the next geometric obligation: the present
union needs a closing-lobe, pentagonal-stop or different representation
operation. It does not refute a supply theorem using stronger minimality
information, and it removes no catalogue entry.

A [uniform representation transport](../../../lean/mettapedia/Mettapedia/GraphTheory/FourColor/DualTruncateColoring.lean)
now addresses that residual family conditionally. A proper three-vertex
colouring of the smaller source reconstructs a proper three-edge colouring
of its literal dual-and-truncate map through one local Klein-group formula.
The source has one third as many vertices when cubic. The
[operational bridge](../../../lean/mettapedia/Mettapedia/GraphTheory/FourColor/DualTruncateConstructionGSLT.lean)
proves compatible colouring witnesses on every complete construction sweep
and transports them through exact dart, vertex and rotation equivalences.
An [independent concrete replay](../../../tools/fourcolor/classical/dual-truncate-colouring.json)
checks all five new residuals. Their
[compact kernel certificates](../../../lean/mettapedia/Mettapedia/GraphTheory/FourColor/DualTruncateResidualCertificates.lean)
now establish the actual source colour words and exact rotation adapters.
One shared formula produces genuine colourings and supported GSLT sweeps
of all five saved targets, covering 1,152 vertices. The
[input receipt](../../../tools/fourcolor/classical/dual-truncate-input-measurements.json)
separates these checked consumers from universal source-colouring existence
and geometric recognition, which remain open. This changes the constraint
type; it is not an unconditional Tait-to-Tait reduction or a new coverage theorem.

The [structural supplier](../../../lean/mettapedia/Mettapedia/GraphTheory/FourColor/DualTruncateStructuralColoring.lean)
now closes the source-colouring step on a stated graph domain. Two nonadjacent
neighbours of a closing vertex receive the same colour. Connectivity after
their deletion supplies the remaining insertion order; each earlier insertion
has a later neighbour, while the closing vertex sees the joint pair as one
choice. A connected noncomplete source whose every two-vertex deletion stays
connected supplies such a pair itself. This finite Brooks argument is consumed
by the literal Klein reconstruction and every complete GSLT sweep; it requires
no saved source colour word.

The [cube example](../../../lean/mettapedia/Mettapedia/GraphTheory/FourColor/DualTruncateCoupledExample.lean)
supplies actual retained paths and reconstructs a 24-vertex map. The
[receipt](../../../tools/fourcolor/classical/coupled-source-colouring-measurements.json)
separates the kernel theorem and cube from the independent tests of all five
larger residuals. Those tests regenerate the choices and check 14,564 connected
two-vertex deletions, but do not kernel-certify that domain for the five sources.
The [geometric cut bridge](../../../lean/mettapedia/Mettapedia/GraphTheory/FourColor/CubicPairDeletionConnectivity.lean)
now derives the connected-deletion hypothesis for every finite simple cubic
source with cyclic edge-connectivity at least four. Its six-dart boundary
accounting reuses the forest-boundary law: a disconnected deletion would
produce a cyclic cut with at most three edges. The
[cut-based supplier](../../../lean/mettapedia/Mettapedia/GraphTheory/FourColor/DualTruncateCyclicSource.lean)
consumes this geometry in actual colouring and GSLT reconstruction. The
[cube consumer](../../../lean/mettapedia/Mettapedia/GraphTheory/FourColor/DualTruncateCyclicSourceExample.lean)
interprets one finite cut check, then derives all 28 pair deletions and the
24-vertex target colouring. The
[audit and measurement receipt](../../../tools/fourcolor/classical/cyclic-source-connectivity-measurements.json)
excludes source colour words and complete classical endpoints.

This closes the connected-deletion bridge on the stated cut domain. The
[actual face correspondence](../../../lean/mettapedia/Mettapedia/GraphTheory/FourColor/DualTruncateFaceGeometry.lean)
now derives the target faces from source vertices and source faces, with
identity and uniqueness preserved. Source cubic vertices become hexagons;
source faces keep their lengths. The resulting face count proves Euler
preservation. Source walks lift, and every target edge has distinct facial
sides, giving the existing connected, bridgeless spherical cubic map class
under explicit source geometry hypotheses.

The [geometry consumer](../../../lean/mettapedia/Mettapedia/GraphTheory/FourColor/DualTruncateMapGeometry.lean)
combines this with the cut-based colouring and GSLT suppliers. A kernel-checked
cube instance has 24 target vertices, 36 edges, six squares and eight hexagons.
The [geometry receipt](../../../tools/fourcolor/classical/dual-truncate-geometry-measurements.json)
records the 19-root audit and separates the cube from the five larger
source-domain replays. Forward construction changes the colouring constraint;
it does not by itself give an unconditional Tait-to-Tait strict reduction.

The [inverse recognition](../../../lean/mettapedia/Mettapedia/GraphTheory/FourColor/DualTruncateInverse.lean)
now starts from actual target faces with exactly one marked corner per vertex.
If every unmarked face is hexagonal, it recovers a cubic source with one third
as many vertices, the same spherical Euler and descended connectivity.
Expanding the recovered source preserves target edges, cyclic order and vertices
exactly. This formalizes the face-cover mechanism associated with classical
leapfrog recognition; see [Fowler and Pisanski](https://doi.org/10.1039/FT9949002865).
The [cube inverse consumer](../../../lean/mettapedia/Mettapedia/GraphTheory/FourColor/DualTruncateInverseExample.lean)
derives a genuine target colouring and compatible GSLT witnesses through the
recovered source. A [24-root audit and replay receipt](../../../tools/fourcolor/classical/dual-truncate-inverse-measurements.json)
exclude source colour words, old target-colouring shortcuts and the complete
classical theorem. Five larger targets are independently recognized without
their saved sources, separately from the kernel cube.

The recovered source’s general colouring domain is now derived from target
connectivity and size by the Brooks bridge below. Occurrence coverage of the
intended target class remains open. The face-cover condition is substantive: a program diagnostic rejects the
dodecahedron. Source vertex and target edge colours remain different constraints.
No additional catalogue entry or original certificate dependency is removed;
the retained counts are 633 and 629.

A [source-domain obstruction and successful alternative](../../../lean/mettapedia/Mettapedia/GraphTheory/FourColor/DualTruncateSourceDomainExample.lean)
now makes that distinction concrete. Actual nonhexagonal target faces recover
a triangular-prism source from an 18-vertex target. The source has a cyclic
three-edge cut, transported through the exact recovered graph isomorphism.
The stronger cyclic-four supplier cannot follow from the broad face-cover
geometry. A suitable nonadjacent pair still admits coupled source choices,
which reconstruct the target colouring and every complete GSLT sweep.
The [14-root receipt](../../../tools/fourcolor/classical/dual-truncate-source-domain-measurements.json)
excludes source colour words, the cyclic-four supplier and the classical
theorem. Triangles and squares distinguish this example from the pentagonal
normal-form domain. The source-colouring task is now discharged on the larger
recognized domain below; occurrence coverage remains separate. No catalogue entry is removed.

The [uniform subcubic source theorem](../../../lean/mettapedia/Mettapedia/GraphTheory/SubcubicThreeColouring.lean)
proves the degree-three, four-clique-free case of
[Brooks’ theorem using Zając’s argument](https://arxiv.org/abs/1805.11176).
It shares three construction laws: insert a low-degree vertex; close a full
path with two equal initial choices; or extend a coloured exterior across a
selected region with one internally supported seed copying an exterior colour.
The final law fixes every exterior value, including the choice used at the
closing seam. The region may have chords.

The [inverse consumer](../../../lean/mettapedia/Mettapedia/GraphTheory/FourColor/DualTruncateBrooksSource.lean)
now derives genuine source choices solely from recognized target geometry,
connectivity and size greater than twelve. It reconstructs target edge colours
and every complete GSLT sweep. The same law handles the prism and cube
expansions without their earlier source-specific suppliers. The
[24-root receipt](../../../tools/fourcolor/classical/subcubic-source-measurements.json)
excludes source colour tables, cyclic-cut suppliers and complete classical
endpoints from the new consumers’ proof closures.

This advances the compositional mechanism by removing a source-colouring
hypothesis on a whole recognized class. It is a reuse of classical Brooks
mathematics, not a new theorem about all planar targets. Establishing where
a face cover or another successful decomposition occurs, handling the small
exception, and proving a suitable strict reduction remain the next obligations.

The [open-patch reconstruction](../../../lean/mettapedia/Mettapedia/GraphTheory/FourColor/DualTruncateOpenPatch.lean)
now makes the boundary-elimination principle exact at every patch size.
It retains the joint polygon-corner colours and restores the cross-edge
colours forced by their two endpoint equations. Projection and reconstruction
are inverse on genuine colouring witnesses. An arbitrary fixed compatible
exterior keeps every colour, including its cut edges; every complete GSLT
sweep receives the reconstructed witness.

The [fourteen-vertex cube patch](../../../lean/mettapedia/Mettapedia/GraphTheory/FourColor/DualTruncateOpenPatchExample.lean)
demonstrates why the relation matters. Ten polygon variables reconstruct
the original seventeen interior edge colours while the ten-vertex exterior
is fixed. Its retained corners vary around source vertices. The
[exact source-collapse criterion](../../../lean/mettapedia/Mettapedia/GraphTheory/FourColor/DualTruncateCornerCoherence.lean)
identifies the next geometric obligation: force or repair the cyclic
differences before replacing those joint choices by one source vertex colour.
Different histories may support other successful choices; this particular
witness is not representable by the smaller source-colouring summary.

The [kernel audit and independent replay](../../../tools/fourcolor/classical/dual-truncate-open-patch-measurements.json)
separate exact witness compression from existential reconstruction and from
strict graph reduction. In the three-cell program test, paired boundaries
still admit successful source choices, while the source summary loses some
actual colourings. The general corner law retains them all. It removes no
coverage configuration: a sound smaller embedded operation, recognition
and occurrence coverage remain necessary to replace classical obligations.
The baseline still retains 633 coverage configurations and 629 original
configuration certificates.

The [separated-forest collapse](../../../lean/mettapedia/Mettapedia/GraphTheory/FourColor/DualTruncateForestCollapse.lean)
now proves a geometric case of the missing coherence step. Selected source
vertices form a forest, and each exterior source vertex has at most one
selected neighbour. The actual source is simple and cubic with cyclic
rotations. Paired visible exterior observations force all exterior corner
differences to vanish. Any remaining nonzero differences would form a
leafless support inside a finite forest, which is impossible. One shared
proof therefore gives inverse maps between actual target extensions and
proper source choices, fixing the exterior and preserving all witnesses
and counts. No colouring of the selected source interior is assumed.

The [two-cell example](../../../lean/mettapedia/Mettapedia/GraphTheory/FourColor/DualTruncateForestExample.lean)
compresses eleven internal edge variables in a ten-vertex target patch to
two source variables, with exactly three compatible colourings. Its
fourteen-vertex exterior stays fixed and its witness composes on every
complete GSLT sweep. A [29-root audit and replay receipt](../../../tools/fourcolor/classical/dual-truncate-forest-measurements.json)
separates the kernel proof from 56 independently checked patches, including
longer paths and a sixty-vertex dodecahedral expansion. This establishes
exact family semantics, rather than a uniform guarantee that arbitrary
boundary values extend. The next obligations are a smaller actual embedded
operation and an occurrence consumer. Catalogue counts remain unchanged.

The [two-cell joint-choice law](../../../lean/mettapedia/Mettapedia/GraphTheory/FourColor/TwoCellBoundaryChoice.lean)
identifies the next coupling requirement. When each insertion has two
distinct exterior colours, its own colour is forced. The two insertions
can fit together only when their forced colours differ. A repeated
exterior pair instead leaves room for repair. This is one condition for
the entire colour alphabet, rather than a list of graph colourings.

The [sixty-vertex example](../../../lean/mettapedia/Mettapedia/GraphTheory/FourColor/TwoCellCycleObstruction.lean)
proves that a spherical cubic map with only pentagonal and hexagonal faces
can have a proper fifty-vertex exterior which does not extend through its
ten-vertex two-cell patch. An eight-cycle accepts the same ordered cut
word. The complete fifty-eight-vertex replacement and its colouring are
checked independently by a program; the kernel checks the original
geometry, exact ports, exterior, rejection and literal cycle acceptance.
The [receipt](../../../tools/fourcolor/classical/two-cell-replacement-measurements.json)
also records a bounded candidate census and an abstract Kempe countermodel,
with their scope kept separate. The lesson for the compositional plan is
to preserve the joint seam relation or justify an exterior recolouring.
The failure of this supplied exterior does not exclude a successful choice
for the map, and does not establish coverage for any smaller catalogue.

The [physical two-cell repair](../../../lean/mettapedia/Mettapedia/GraphTheory/FourColor/TwoCellPhysicalKempeRepair.lean)
now completes a successful compositional history for that exact example:

```text
proper exterior with clashing joint choices
              |
       actual red-purple swap
              |
new joint boundary word BBRRBBPP
              |
       compatible red/purple choices
              |
genuine whole-map colouring and GSLT witnesses
```

Seventeen original edges change; all fifty exterior vertices remain proper.
The uniform colour law explains why the changed pin frees the coupled seam,
and reconstruction matches the physical operation on every exterior edge.
The [receipt](../../../tools/fourcolor/classical/two-cell-physical-repair-measurements.json)
separates the kernel proof from the independent census of eight component
swaps, four of which work. No complete colouring table supplies the witness.
This establishes a successful example of the proposed mechanism. Extending
it to all relevant exteriors, constructing the smaller operation and proving
its occurrence are still needed before any coverage configuration is removed.

The [shared two-insertion constructor](../../../lean/mettapedia/Mettapedia/GraphTheory/FourColor/TwoCellSourceRepair.lean)
now reconstructs the example and an eighteen-vertex prism expansion from
the same incidence-and-pin contract. An [exact representation bridge](../../../lean/mettapedia/Mettapedia/GraphTheory/FourColor/DualTruncateKempeTransport.lean)
derives a physical edge switch from the source vertex switch, with every
exterior observation retained. The joint contract and reconstructed interior
witnesses are the information carried between the representations.

A [second sixty-vertex exterior](../../../lean/mettapedia/Mettapedia/GraphTheory/FourColor/TwoCellSourceRepairExamples.lean)
has a two-step repair: `RBBR → PBBP → BBBP` at its four source pins. The
second source region and physical operation use the state left by the first.
The [receipt](../../../tools/fourcolor/classical/two-cell-source-repair-measurements.json)
distinguishes the kernel reconstruction from the program's finite component
availability census. One-step failure for that source operation does not
exclude a successful history. Availability in all relevant exteriors and
strict reduction remain geometric obligations. No further catalogue saving
is credited to these consumers.

The [alternating-boundary repair](../../../lean/mettapedia/Mettapedia/GraphTheory/FourColor/SourceAlternatingBoundaryRepair.lean)
now proves availability on a geometric domain. Four source pins have colours
`a,b,a,b` in the literal retained facial first-return order of a spherical
cubic embedding with distinct facial edge sides and connected deleted shore
and full face dual. Proper colouring makes the two third-colour path systems
edge-disjoint; actual planar separation excludes simultaneous crossing
connections. Hence a separating component exists, and one shared switch and
joint reconstruction law yields a whole colouring and compatible GSLT
choices. A successful component is a conclusion rather than an assumption.

The [receipt](../../../tools/fourcolor/classical/source-alternating-boundary-measurements.json)
keeps the uniform kernel implication separate from the program-checked
geometric instances and 302 reconstructed partial exteriors. This is a
precise component of the compositional vision: geometry supplies a choice
that the algebra can compose. Adjacent boundary arrangements, a smaller
embedded operation and occurrence coverage remain separate obligations;
the catalogue remains at 633 entries.

The [adjacent-pair geometric adapter](../../../lean/mettapedia/Mettapedia/GraphTheory/FourColor/AdjacentSourceBoundaryRepair.lean)
removes the independent port-order certificate on a connected planar
shore domain. The two local rotations list all four ports, and planar
complementary shores determine the exterior order by reversal. Both
insertion choices are transported together. The resulting repair yields
genuine source and expanded-target colourings, fixes the physically
switched exterior, and supplies compatible witnesses on every complete
faithful GSLT sweep. This is a uniform geometric bridge rather than a
table of source examples. Its [receipt](../../../tools/fourcolor/classical/adjacent-source-boundary-measurements.json)
separates the kernel theorem from thirteen program-checked geometric
instances. A smaller embedded operation and occurrence coverage are still
needed before this bridge reduces the unavoidable catalogue.

The [03|12 splice and reconstruction](../../../lean/mettapedia/Mettapedia/GraphTheory/FourColor/AdjacentSourceSplice.lean)
now connects that bridge to an actual smaller map. Two source vertices are
removed; all parallel-edge identities and cyclic rotations survive. The
expanded target remains bridgeless spherical cubic and loses exactly six
vertices. A proper three-colouring of the smaller source imposes two joint
seam inequalities. Those leave a direct insertion or exactly the alternating
boundary arrangement; the geometric repair then reconstructs both removed
vertices together, an actual target colouring, its physical exterior and
every complete faithful GSLT sweep. This is one uniform argument without a
source-size bound or a table of graph colourings. The
[receipt](../../../tools/fourcolor/classical/adjacent-source-splice-measurements.json)
records seventeen audited roots and an independent replay of 2,680 smaller
source witnesses. The witness domain is significant: the input is a proper
smaller source three-colouring, not an arbitrary smaller target Tait
colouring. Recognition and closure of the reduction domain, occurrence
coverage and catalogue replacement remain open; the catalogue stays at 633.

The [smaller-target diagnostic](../../../tools/fourcolor/classical/adjacent-source-target-kempe-probe.json)
tests whether physical recolouring can supply that source-image contract.
All 2,920 normalized target witnesses on ten small prism splices reach
one of 284 coherent source images. Exact corner reconstruction and saved
physical component paths are independently checked. Counting incoherent
source vertices does not give a strict one-step progress law: six states
on two hexagonal-prism side splices need a different measure or multistep
argument. These finite checks guide the joint contract; they do not establish
a general repair, recursive reduction domain or geometric coverage theorem.

The [spanning-face witness map](../../../lean/mettapedia/Mettapedia/GraphTheory/FourColor/DualTruncateSpanningFace.lean)
now proves one geometric domain of that contract. If one face of the
connected spherical smaller source touches every vertex, with two-sided
faces and cyclic cubic rotations, an arbitrary target Tait witness determines
a proper nonzero source three-colouring. Its corner differences integrate
on the sphere, and the shared phase on that face calibrates every source
vertex. All cross-edge colours are preserved jointly. The
[strict splice consumer](../../../lean/mettapedia/Mettapedia/GraphTheory/FourColor/AdjacentSourceSpanningFaceReduction.lean)
then reconstructs the original and supplies every complete GSLT sweep;
exactly six target vertices disappear in the reduction direction.
The [receipt](../../../tools/fourcolor/classical/adjacent-source-spanning-face-measurements.json)
records twenty-one audited roots, a separate literal parallel-edge geometry
example, and 1,488 independently checked target witnesses on six small
recognized splice interfaces. The other four tested interfaces lack this
face condition. This develops compatible-choice reconstruction without
new finite colouring tables.

The next [uniform law](../../../lean/mettapedia/Mettapedia/GraphTheory/FourColor/DualTruncateFacePhaseKempe.lean)
turns that witness map into physical execution. When the input and source
choice agree on all cross edges, their corner difference is constant around
each source face. A nonzero difference identifies a whole two-colour
polygon. Switching all polygons with that difference fixes it, while every
cross edge stays unchanged. Three region stages produce the exact source
image. They can contain many components, so the number of individual swaps
can grow with the graph.

This is one concrete compositional recipe:

```text
arbitrary smaller target colouring
  → spanning-face calibration of one shared source choice
  → three actual cross-preserving face-region stages
  → coherent source witness extracted from the terminal field
  → coupled splice reconstruction of the original colouring
```

The [strict consumer](../../../lean/mettapedia/Mettapedia/GraphTheory/FourColor/AdjacentSourceFacePhaseReduction.lean)
proves the legal history, embedding class, six-vertex decrease and colouring
reconstruction together; complete faithful GSLT sweeps receive witnesses.
The [receipt](../../../tools/fourcolor/classical/adjacent-source-face-phase-measurements.json)
records thirty-two audited roots and a nontrivial literal parallel-edge
repair. Independent replay checks every intermediate field on 1,488 inputs,
including 1,350 that change, with up to six individual components in this
census. This is a uniform argument with a stated geometric supply condition.
The all-width prism consumer below supplies one literal geometric family.
Universal geometric supply remains open; no additional catalogue entry is
removed.

The [capped-ladder family](../../../lean/mettapedia/Mettapedia/GraphTheory/FourColor/CappedLadderFamilyGSLT.lean)
now closes a complete recursive example of this recipe. One graph operation
deletes an end pair, sews its two exposed rails and yields the preceding
ladder. It works at every width, retaining the parallel edge identities.
Actual face classification supplies the spanning-face geometry. Any smaller
target input repairs and reconstructs through the same joint choice law;
the larger colouring fixes every retained observation of the terminal field.
All initial cross colours remain fixed, while the repair may change polygon
colours.

```text
two-vertex source base with three parallel edges
  → repeated joint end insertion
  → all capped-ladder widths with actual colouring witnesses
  → supported construction sweeps of the expanded maps

reverse end removal: six fewer expanded vertices at each step
  → decreasing width rank → termination at the six-vertex expanded base
```

The [receipt](../../../tools/fourcolor/classical/capped-ladder-measurements.json)
records forty-seven audited roots, excluding classical colouring endpoints
and saved colour words. Independent replay includes 340 smaller target
inputs and 300 nontrivial repairs. This establishes family geometry,
reconstruction and termination through one structural law. Broader
occurrence remains open. The reverse colouring routes retain the compatible
witnesses constructed by the law. No smaller unavoidable catalogue follows;
the complete assembly still uses 633 configurations and 629 original
certificate dependencies.

The [prism rung consumer](../../../lean/mettapedia/Mettapedia/GraphTheory/FourColor/PrismRungReduction.lean)
now establishes that correspondence for every rim width `n ≥ 3`. The
original prism's actual faces prove its spherical geometry. Removing one
rung pair and sewing the four exposed darts yields precisely the capped
ladder of width `n-1`, including its distinct parallel edge identities.
One exact representation map preserves incidence, edge flips and cyclic
rotations, so the ladder's geometry and colouring argument apply directly.

```text
actual n-prism rung removal
  → exact capped-ladder representation at width n-1
  → arbitrary smaller target input and shared physical phase repair
  → coupled insertion with compatible exterior choices
  → actual original target colouring and supported GSLT sweeps

reduction direction: 6n expanded vertices → 6n-6 expanded vertices
```

The [receipt](../../../tools/fourcolor/classical/prism-rung-measurements.json)
records thirty-four audited roots, independent dart replay at twenty-two
widths and 336 small target inputs. Of these, 297 require physical phase
repair and 88 require a component swap in the original exterior before
joint insertion. The cross field is fixed during the three normalization
stages; the entire exterior need not remain fixed through insertion.
No classical colouring theorem or saved family colour table is used.

This gives a concrete map between representations that transfers one
successful structural argument across an unbounded family. To change the
coverage catalogue, a further theorem must recognize such reducible pieces
inside the relevant larger maps and prove that the new family laws cover
the displaced obligations. The 633 coverage entries and 629 original
certificate dependencies remain unchanged.

A smaller interface now connects the pentagonal stopping-lobe work directly
to the shared diamond proof. A central pentagon with three consecutive
pentagonal neighbours gives an actual twelve-vertex core; the other two
neighbouring face lengths are unrestricted. One existing repair replaces
that core by four vertices and reconstructs a compatible whole-map colouring.
For the earlier six-face corona application this avoids its separate 22
terminal-colouring and nine answer-cover checks. The
[worked explanation](tube-example/README.md#using-a-smaller-shared-core)
shows why changing the interface succeeds where a stronger larger-boundary
contract fails. This is a broader local reduction, with global coverage
still to establish; it removes no further catalogue entries.

The next shared member now has [actual face recognition](tube-example/README.md#recognizing-the-mixed-diamond).
A central pentagon with consecutive neighbouring lengths five, six, five
constructs configuration 2's thirteen-vertex, seven-port core. Exact
representation transport brings its existing joint repair to the selected
region, retaining genuine colouring witnesses. Its actual exterior now has
[proved physical Kempe closure](tube-example/README.md#uniform-boundary-reconstruction).
One stack argument translates noncrossing component matchings at every finite
width, replacing the earlier six-port enumeration. Whole-component switches
reconstruct all answers through the same physical matching. The planar order
and exterior connectivity are derived for the mixed diamond, allowing repeated
attachment vertices. The [strict reduction](tube-example/README.md#strict-reduction-of-the-mixed-diamond)
now replaces that core by a five-vertex path, preserving the bridgeless
spherical cubic class and removing eight vertices in total. Restricting a
colouring of the smaller map supplies the genuine exterior colouring needed
by the shared repair. Minimality therefore excludes the actual face pattern.
Six- and seven-port reductions now consume the same map-preservation law.
No fresh colouring certificate is introduced; broader geometric supply
remains the next obligation.

Configuration 4 now has an [actual coupled-wiring strict reduction](tube-example/README.md#the-coupled-eight-port-wiring).
Its repair needs a joint contraction trace. Two free wires and two cubic
vertices joined by an edge realize exactly that contract. The central edge
retains the shared choice that separate insertion summaries lose. At an
exact embedded occurrence, normal form now derives wire separation and
physical Kempe closure of the actual exterior. Colouring the smaller wiring
reconstructs the original map, with twelve fewer vertices in the smaller
graph. The internal hexagon and an eight-port cut lemma supply the exterior
connectivity needed by this argument. The smaller graph's ambient class is
now proved: two different extensions of a hypothetical separating cut
rule out a new bridge, and the complete ordered seam preserves Euler
characteristic. Minimality supplies the smaller graph's colouring.
The four face lengths now construct every internal operation, and joint
dart transport plus a cyclic-cut argument force fourteen distinct vertices.
The outgoing-port condition is now derived as well. A hidden chord would
leave six genuine ports, separated by a cyclic-interval invariant into two
face orbits. The actual spherical embedding and connected exterior require
one orbit. Thus the four face lengths supply the exact occurrence and the
strict reduction, without an additional endpoint check.
The independent replay starts from face lengths and checks 1,424 rooted
patterns in 137 saved fullerene maps; all pass the outgoing-port check and
give connected, spherical, bridgeless replacements. This finite evidence is
separate from the theorem; the fixtures' internal-six connectivity is not
certified. Global coverage remains open.

A first [shared geometric supply law](tube-example/README.md#geometric-supply-from-pentagonal-neighbour-density)
now connects all three reductions. On a five- or six-sided face, three
pentagonal neighbour incidences force two positions separated by one edge.
The resulting edge has pentagonal flanks, and its two incident face lengths
select the six-, seven- or eight-port diamond. Counting these incidences
proves occurrence below 56 vertices in spherical cubic all-five/six maps.
Under the existing normal-form hypotheses, the selected pattern has its
certified strict reduction. The minimal-counterexample consumer uses the
smaller map's colouring and the shared repair, independently of the complete
Four Colour theorem. This establishes coverage for a bounded geometric
class; it replaces no further original configuration certificate.
Independent replay finds a diamond containing each of 1,489 odd closing
seams in the 137 saved small maps. Larger Goldberg controls have no such
diamond, so broader supply remains a substantive obligation.

The [geometric seam result](tube-example/README.md#recognizing-compatible-seams-in-actual-graphs)
now derives compatibility between consecutive recognized rows. Their actual
hexagonal seam faces force the port matching to be a cyclic translation.
Accumulating those offsets now assembles the entire recognized strip as a
literal tube, with exact exterior sewing. The cyclic seam reduction now
bounds every such strip in a minimal counterexample by two rows, at every
width at least two. It preserves the map class and every exterior edge colour
during reconstruction; extra connected-shore hypotheses are unnecessary.
Suitable alternating-row supply and pentagonal stopping transitions remain
geometric tasks. No further catalogue certificate is removed.

The next row is now supplied by the [hexagonal collar theorem](tube-example/README.md#constructing-a-row-from-its-surrounding-faces).
From one recognized row, edge reversal and rotation derive the next vertices;
hexagonal seam geometry proves they are distinct. Short output-port faces
then give the complete next row and compatible colouring reconstruction.
In any finite map with only pentagonal/hexagonal faces, these extensions
terminate at an actual pentagonal seam. In a least counterexample, a supplied
row of any width at least two reaches one within one successful extension. Initial row supply,
reductions at those pentagonal stops and changing widths remain coverage tasks.

The [alternating-cycle recognition theorem](tube-example/README.md#recognizing-the-initial-row)
now derives the initial row's interior and complete interfaces from a simple
cycle and its alternating local turns. It works at every width at least two.
Independent tests find width-10 and width-15 rows in the two Goldberg examples
that had no five-port row. This advances geometric recognition; existence of
a suitable cycle and a reduction at its pentagonal stop remain open.

The [alternating-walk lobe theorem](tube-example/README.md#when-the-alternating-walk-crosses-itself)
now supplies a simple cycle segment even when the full orbit crosses itself.
It retains the actual internal operations and constructs connected facial
shores, leaving one closing transition unrestricted. Independent checks find
a 30-vertex fullerene with no simple complete orbit. This replaces the proposed
universal simple-orbit step with a concrete task: derive a colouring and
reduction contract that includes the marked closing transition.

The [marked cycle contraction law](tube-example/README.md#the-information-a-cycle-contraction-must-retain)
now proves its cycle-colouring component. At every length, merging adjacent
ports commutes with taking the boundary colours; reconstruction is exact
when the retained seam colour passes one explicit guard. Forgetting that
guard fails on a kernel-checked four-cycle. This develops the boundary-algebra
part of the plan. A strict embedded reduction is now available for the
pentagonal eleven-lobe family below; arbitrary stopping lobes still need
a suitable operation and reconstruction contract.

The [pentagonal lobe patch](tube-example/README.md#from-one-seam-to-a-joint-patch-repair)
now supplies a positive joint repair beyond the cycle alone. Its literal dual
disk has six boundary vertices and six interior vertices. Lean proves that
every Kempe-closed exterior with a proper zero-sum six-port trace has a trace
realized by an actual colouring of this disk. This follows the lobe geometry:
an independent program recognizes the same pentagon-plus-eleven-cycle patch
in 29 supplied maps. The boundary proof retains nine finite answer-cover
checks and 22 terminal witnesses. A literal sixteen-vertex cubic tangle now
receives these colouring witnesses with the exact six-port order, then glues
to compatible exteriors. The new physical boundary bridge transports one
common noncrossing Kempe-component matching into Gonthier's chromograms and
reconstructs every permitted answer through that same matching. Cubic cut
parity supplies the required input equation. The patch now glues starting
from any proper exterior colouring under physical noncrossing, with an
embedded spherical-map closure theorem available for cyclic six-port cuts.
This gives the operational and reference representations an exact common
consumer. A chosen four-vertex tree now supplies a kernel-checked strict
replacement. In every connected exterior, it preserves the source's connected
bridgeless spherical cubic class, removes twelve vertices and preserves
exterior cofaciality. Under physical noncrossing, a colouring of the smaller
map reconstructs to a colouring of the original. Vertex minimality supplies
that smaller colouring. The proof retains the exterior's coupled choices and
uses no complete Four Colour theorem or catalogue reducibility certificate.
The embedded consumer now derives noncrossing from spherical geometry for
an exact recognized occurrence with connected exterior. It transports the
patch's return order, accounts for the opposite exterior orientation and
reconstructs the original ambient map. Recognition consists only of local
vertex, dart, port and rotation correspondences. In a minimal counterexample,
exterior connectedness now follows without distinct attachment vertices.
The patch contains a cycle; a disconnected exterior with six ports could
only have two isolated vertices. Euler and minimum face size leave at least
four exterior vertices. Exact local recognition therefore suffices for the
strict reduction and contradiction. The two-cycle recognition theorem below
now constructs the required correspondence. Broader supply and coverage
remain open. No further original certificate is removed. The [worked reduction](tube-example/README.md#from-one-seam-to-a-joint-patch-repair)
separates this theorem from the 406 independent tests of fourteen tree shapes.

One part of recognition now has a uniform geometric explanation, valid at
every cycle length. [Cycle incidence and boundary orientation](tube-example/README.md#recognizing-a-cycle-from-its-graph-incidence)
start from distinct cyclically adjacent graph vertices and an outward spoke
at each vertex. Cubicity reconstructs the complete local dart carrier.
In a spherical map with connected complement, a face-side invariant forces
all local turns to agree, and computes the exact cyclic port return. Rotation
and return order retain the same global orientation choice. This derives
geometry needed for the inner pentagon without enumerating its 32 rotation
assignments. The [eleven-lobe spoke-order theorem](tube-example/README.md#forcing-the-pentagons-spoke-order)
now derives the attachment order as well. Given disjoint inner and outer cycles,
all five inner spokes at the five inward outer positions, and the alternating
outer turns, the matching must be a cyclic shift or reflected shift. Its
direction is the same choice that governs the inner rotations. The closing
gap's extra face step is included. The [full geometric consumer](tube-example/README.md#reducing-the-actual-two-cycle-family)
now reindexes the inner cycle by this shared witness and constructs the
complete sixteen-vertex patch isomorphism. Every edge, rotation and exposed
port is preserved. Under minimum face size five and cyclic edge-connectivity
at least four, the actual map reduces by twelve vertices, with colouring
reconstruction. Minimality supplies those bounds. This completes recognition
and reduction for the stated two-cycle family. Its occurrence in more general
stopping lobes, wider families and coverage remain open. No additional
catalogue certificate has been removed.

The [six-face construction](tube-example/README.md#constructing-the-lobe-from-its-neighbouring-faces)
now supplies that two-cycle arrangement. Start at a pentagon adjacent to
four pentagons and one hexagon. Actual face traversal determines both
cycles, all outer turns and the shared spoke matching. Distinctness of the
sixteen traced vertices is now proved: the same rotation or edge reversal
transports a hypothetical collision to a local contradiction. One general
soundness theorem interprets the finite check in any triangle-free target
graph. Cyclic connectivity also rules out every extra outer chord, since
each would consume two of the six available ports. Minimality supplies the
ambient conditions. The actual face pattern therefore gives a twelve-vertex
strict reduction with genuine colouring reconstruction; neither distinctness
nor inducedness is supplied as an extra local premise.

This completes recognition and reduction for the pattern in arbitrary
qualifying exteriors. The 720 ordered collision/phase checks are recorded
separately from the retained colouring checks. A finite replay finds 76
occurrences in the same 29 maps as the earlier selected lobes; it supplies
examples, not global coverage. The next task is to extend the joint repair
to broader patterns and integrate replacements into the complete proof.

The [diamond insertion example](diamond-example/README.md) connects the local
insertion idea to actual configurations 1, 2 and 4. Their graphs, cyclic orders,
ordered rings, specified contracts and both colouring branches are now proved
in Lean. A GSLT
reconstruction route covers every colouring of configuration 4. The joint
profile law now provides a common finite descent for all three cores. The
complete proof consumes the new configuration-2 and configuration-4 repairs,
and transfers the former to configuration 1. All three original certificate
dependencies are absent. The shared rank uses joint available-colour sets and
boundary length. A structural single-chord exchange theorem now answers every
exterior for 71 of its 100 nonterminal representatives. A shared two-ear law
handles another 24. Joint anchor projection handles the final five, so the
local proof no longer uses the original chromogram-cover checker. The two-ear
rule retains simultaneous exchanges through the same exterior: its six active
ports can have arbitrarily many fixed-colour ports between them. The mask-transport
theorem has no width bound; the two-ear fact is checked once for the finite
six-active-port skeletons. Joint-profile ranks, partner targets and 216 local
ear-pair classifications remain finite data, as do 44 projected joint-anchor
classifications. The projection keeps the complete chord masks at selected
anchors, including their aliases, and forgets unobserved chords. Its general
reconstruction law retains the same exterior. This is a finite core proof
using shared boundary laws; no case-free broader core theorem is asserted.
A broader core-family theorem and geometric coverage remain open.

A bounded [replacement experiment](diamond-example/README.md#testing-a-different-strict-replacement)
now sharpens that task: 90,651 generated smaller disks that retain the eight
boundary vertices each meet the same abstract Kempe obstruction for configuration
4. The first longer fan has the same outcome with its own obstruction. This is
checked program evidence with an explicit enumeration limit. It directs the
next common core argument toward the joint choices retained by the successful
contraction, beyond separate support tests for smaller interiors.

## The nearest completed version of the plan

The July *Compositional Proof Note* organizes the argument into three levels.
The following translation preserves that organization while making the changed
mathematics explicit.

| Original level | Completed component | What changed |
| --- | --- | --- |
| **0. Strict descent:** a smaller obstruction contradicts minimality. | [`ClassicalAssembly.no_embedded_reduction`][assembly] obtains a colouring of a smaller contracted map and reconstructs an actual colouring of the original. | Classical unavoidability supplies an applicable reducible configuration. |
| **1. Construction:** operations generate the relevant objects and preserve the property. | [`SourceConstructionGSLT.class_represented`][source] encodes every source map exactly; `CompositionalComplete.supported_source_construction` supplies a compatible colouring history. | The construction language permits unbounded interfaces. This is not a proof that the manuscript's proposed small set of reductions generates every target. |
| **2. Open semantics:** gluing becomes relational composition and matrix multiplication. | [`OpenTangleWitnessComposition.serialEquiv` and `count_serial`][gluing] identify the actual colouring fibres and their counts. | Finiteness is available at a specified interface. No globally finite image of exact counting matrices is asserted. |

Coverage and composition answer different questions: where can a reduction
be applied, and how do its colouring witnesses fit the surrounding graph?
The completed repair uses classical coverage and compositional reconstruction.
This develops the note's invitation to find compositional structure inside
the classical proof; it does not turn its catalogue into a small generating
base or establish a finite-image monoidal functor for the entire proof.

The complete dependency chain is:

```mermaid
flowchart TD
  C[629 reference reducibility certificates] --> R[Select compatible disk and exterior colourings]
  J[Shared finite profile repair for diamond cores] --> B[One split law supplies configurations 1 and 3]
  C --> B
  B --> R
  J --> R
  R --> G[Glue an actual ambient colouring]
  G --> M[No reducible configuration in a minimal counterexample]
  D[Discharging coverage with shared charge proofs] --> N[No minimal counterexample]
  M --> N
  N --> P[Four colours for finite noncrossing plane drawings]
  N --> T[Tait colouring of the literal spherical cubic source]
  T --> S[Exact source construction with compatible GSLT witnesses]
```

For each classical reduction, [`EmbeddedReconstruction`][reconstruction]
exposes a two-step GSLT route: select compatible assignments, then glue them.
`reconstruct` produces an explicit function colouring the original hypermap;
`routeWitness` and `route_output` identify its operational meaning. The
minimal-counterexample theorem consumes that reconstruction. Selection uses
classical choice; an executable sequence of Kempe moves has not been extracted.

The four completed endpoints in namespace `FourColor.CompositionalComplete`
are `fourColorTheorem`, `colorable_of_planeDrawing`,
`supported_source_construction`, and `supported_source_sweep`.
The drawing theorem includes empty and disconnected graphs and isolated
vertices. Its drawing data consist of distinct vertex positions and
noncrossing injective edge paths, with no colourability assumption. The source
construction retains actual vertices, edge identities and cyclic order,
including parallel edges. `supported_source_sweep` supplies compatible choices
for any complete valid vertex order; it does not extend every partial choice.

## The mathematical core to retain

For a piece `P` and boundary assignments `x, y`, let `W(P; x, y)` be its type of
colouring witnesses. Literal serial gluing gives a bijection

\[
W(P;Q;x,z) \simeq \coprod_y W(P;x,y)\times W(Q;y,z).
\]

Taking nonemptiness gives composition of boundary relations. Taking finite
cardinality gives matrix multiplication. This explains why support, counts,
and witnesses are related but different semantics: equal support permits
existence-preserving replacement even when colouring counts differ.

A configuration can therefore be presented as a recipe of pieces and
operations. Each law is a map or relation between actual witnesses over
their shared boundary assignment. Gluing uses the same intermediate colours
in both pieces; reconstruction retains the choices they share. One such law
can explain many recipes. Reducing the catalogue additionally needs a
geometric theorem that every relevant map contains a piece explained by the
retained laws.

For reduction from an original piece `P` to a smaller piece `Q`, the useful
direction is `support(Q) ⊆ support(P)`. A colouring of the smaller graph then
provides a seam word that can be realized inside `P`. The generic
[context replacement theorem][gluing] retains the chosen exterior colouring.
Classical Kempe reconstruction can first select a different compatible
exterior colouring; it need not preserve the initially supplied contracted
colouring pointwise. Embedding conditions and strict size decrease remain
separate geometric obligations.

The same distinction applies to histories. The theorem sought is
“there exist compatible choices along this complete construction.” It is
stronger than merely constructing the graph and weaker than asking every
current choice to survive every next step. [`VertexCodeTrace.Trace.support_exact`][trace]
and the [GSLT adapter][vertex] prove that these choices describe the colourings
of the literal constructed graph.

The generic [relational route library][relations] proves witness composition,
replacement inside serial contexts, and composition of backward viability.
It makes the compatibility obligation explicit; it does not supply missing
choices by calling the system a fibration.

## How the research reached this point

| Stage | What survives in the current mathematics |
| --- | --- |
| **v23: annular algebra and Kempe execution** | Local purification and boundary algebra have checked results; several proposed peeling and execution bridges needed stronger hypotheses. Spanning an algebraic space and executing a physical Kempe history are distinct obligations. The [historical audit][v23] records the precise distinctions. |
| **Goertzel/Fable: corridors, Count and pumping** | Exact gluing, support composition, physical splicing and finite reflection at a supplied width are reusable. Global corridor or bounded-width supply was not established by the proposed defect argument. |
| **Literal constructions and geometry** | Source traces actually construct the given map. Facial sweeps, contour boundaries, curvature laws and tube replacements connect semantic operations to embedded graphs. |
| **GSLT witnesses and representation transport** | Colouring choices compose along routes, survive certified replacements and transfer between graph layouts. A MeTTa premise-engine application uses the same theorem. |
| **Classical reconstruction and compression** | The complete theorem consumes the classical catalogue through witness reconstruction. Shared charge arguments save 619 independent member-check obligations: 506 at arities 9–11 and 113 across a degree-seven region and siblings. This includes reuse of the reference's universal transfer cap throughout degree eleven. |

This changes the original playbook's last two phases. The transfer engine
remains useful, but universal corridor supply is no longer a premise of the
completed baseline. Assembly obtains coverage from classical discharging.
Uniform tube, support and Kempe lemmas become candidates for replacing parts
of that baseline, with every replacement measured.

## Reusable results and where they fit

| Result | Mathematical content and present role |
| --- | --- |
| [Open-tangle witness composition][gluing] | Bijection of gluing witnesses, counting law and replacement preserving exterior witnesses. The reusable semantic foundation. |
| [Exact source constructions][source] | Structural source coverage and equivalence between route support and literal Tait colourability. Consumed by the complete construction endpoint. |
| [Hypermap transport][transport] and [source Tait bridge][tait] | Preserve the required permutations and colouring data across the classical and source representations. Consumed by the completed endpoints. |
| [Graph representation GSLTs][representations] | Six layouts share simple-graph meaning; conversion paths preserve actual vertex colourings, boundary constraints and counts. Query implementations can have different primitive step counts. These adapters do not retain multiedge identity or an embedding unless separately supplied. |
| [Zigzag tube compression][tubes] and [physical replacement][tube-geometry] | For circumference `k ≥ 3`, support stabilizes by `2k(k−1)` rings. At circumference five, the [finite-certificate integration](tube-example/README.md) sharpens the physical normal form from forty rings to four. GSLT chains compose the replacements in arbitrary contexts. This is a family theorem, not coverage of all source maps or a removed classical configuration. |
| [Facial sweeps][sweeps] and [boundary changes][face-boundary] | Construct actual face-addition histories and prove exact contour updates. Adding a face of length `l` changes boundary degree imbalance by `l−6`. These results support geometric research; the complete assembly currently reuses the reference discharging proof. |
| [Kempe channel recomposition][kempe] | Computes the changed channels by composing connectivity through retained internal attachments. External boundary mates alone are insufficient. |
| [Finite physical fork code][fork] | Exact finite reflection for supplied decompositions. Its usefulness for a new independent proof still requires an adequate width supply and the corresponding base audit. |
| [Boundary-triangle alternatives][alternatives] | Four-colourings split exactly into old-graph and contracted-graph branches. The [diamond instances](diamond-example/README.md) retain actual graphs, cyclic orders and rings, and reconstruct every target colouring through GSLT. The coupled boundary repair replaces configuration 4’s certificate. A general split law transfers repair from configuration 2 to configuration 1; wider family transport remains open. |
| [MeTTa premise routes][metta] | A verified consumer outside Four Colour: `deduplicate_freshness_iff` transports compatible premise answers through surrounding routes. A shared-binding counterexample records why separate satisfiability is insufficient. |

Adjacency matrices in the representation library encode graph incidence.
Boundary transfer matrices encode colouring counts. Changing one graph layout
does not automatically prove a fact about the other kind of matrix.

## What the obstructions actually rule out

Finite syntax does not imply finite semantic state. Repeated boundary *types*
do not justify deleting a segment: deletion must also preserve the relevant
relation and geometry. The [branching obstruction][branching] rules out the
specified bounded-atom, bounded-interface presentations by actual graph pieces;
it is not an impossibility theorem for every graph grammar or readable proof.

Exact transition-path counts can grow even when support repeats.
[Tube counting growth][growth] separates those assertions in the specified
local-ring system. A finite profile used for pumping therefore needs
a proved quotient appropriate to the property being preserved.

The [five-port Kempe support model][pentagon] admits a nonempty language
avoiding the pentagon's extending words. Abstract Kempe closure alone cannot
exclude that language. This does not prove that a planar pentagon exterior
realizes it. The conjecture that the relevant pentagon complements realize
more than 30 of the 60 parity-allowed words remains a research question; finite
search evidence is not a universal theorem.

None of these results establishes that a human-readable proof is impossible.
They specify hypotheses that a shorter proof must supply or replace.

## Compression achieved, and the next proof obligation

| Quantity | Current checked result |
| --- | --- |
| Catalogue entries retained / removed | 633 / 0 |
| Independent discharging checks at arities 9–11 | 11,363 → 10,857: 506 replaced |
| Degree-seven regional and sibling member checks | 120 → 7: 113 fewer; nine part inclusions remain. Sixteen regional fits become one; eight sibling fits use semantic assemblies |
| Separate symmetry input identities or classifications | 187, counted separately from the nine part inclusions |
| Degree-eleven transfer cap | One existing universal bound removes 275 further recursive checks without new inclusion tests or configuration certificates; fresh presentation replay takes 121.59 → 86.84 seconds and 2,267,200 → 2,001,040 compiled bytes |
| Discharging-rule labels retained | 32 |
| Reference configuration certificate dependencies retained / replaced | 629 / 4 |
| Uniform repair transport | One split law: configuration 2 supplies configuration 1's repair, and configuration 6 supplies configuration 3's; one arbitrary-width matching codec reconstructs all chromogram answers through the same physical components |
| Uniform contextual family | All three diamond repairs extend through arbitrarily many retained-edge ears, with actual GSLT witnesses |
| Geometric corridor reduction | Any recognized tube with at least three rows and width `k ≥ 2` loses two rows with a cyclic seam shift: net `4k` vertices, map class preserved, all smaller colourings reconstruct with fixed exterior colours |
| Two-row free-wire reduction | At every width `k ≥ 3`, a rotation-compatible two-row slab with five- or six-dart end faces disappears entirely: net `4k` vertices, map class preserved, every smaller colouring reconstructs with the exterior fixed. Connected shores and opposite return are derived; broader geometric supply and coverage remain open |
| Geometric successor supply | Hexagonal seam faces force distinct candidate vertices and construct the complete next row under short output-face hypotheses; finite growth reaches a pentagon, within one extension at every width at least two in a minimal counterexample |
| Geometric cycle supply | Every alternating trajectory supplies a simple cycle segment and connected facial shores; its embedded closing operation remains open |
| Cycle boundary contraction | One marked-seam law reconstructs literal cycle colourings at every length; forgetting the seam guard fails on a kernel-checked four-cycle |
| Pentagonal lobe reduction | A pentagon with neighbours of lengths 5,5,5,5,6 supplies the complete local recognition and a twelve-vertex reduction. Noncollision, chord exclusion and exterior conditions are derived; broader supply and coverage remain open. Nine finite answer checks remain |
| Corona geometric separation | One operation-preservation theorem interprets 720 ordered collision/phase checks in every triangle-free realization; at most six simultaneous operations per case. These are additional geometric checks, with no colouring-certificate saving claimed |
| Common finite core explanation | Joint-profile descent for configurations 1, 2 and 4; 92 ranked types, 236 representatives, 291 answers |
| Original chromogram-cover obligations | 100 → 0: single chords handle 71 representatives, coupled ears 24, and joint anchors 5 |
| Retained local classifications for the two-ear rule | 216 disjoint-ear pair checks; the six-active-port planar fact is checked once |
| Retained joint-anchor classifications | 44, using three shared signature sets of sizes 7, 10 and 10 |
| Finite matching translations replaced | Six-port matching enumeration replaced by a proof for all finite widths; five-port cyclic-arc enumeration replaced by uniform cyclic arithmetic |
| Mixed-diamond strict reduction | The actual thirteen-vertex core is replaced by a five-vertex tree: net decrease eight, ambient class preserved, and genuine colouring reconstructed using the shared repair |
| Shared replacement geometry | One theorem for arbitrary finite interfaces preserves the map class from equal ordered returns and Euler mass, connectedness and boundary-essentiality; six- and seven-port consumers are checked |
| Coupled eight-port strict reduction | Four face lengths and spherical normal form construct the complete ordered occurrence, including all eight outgoing ports. The coupled operation gives a strict reduction by twelve vertices and genuine colouring reconstruction; broader supply and coverage remain open |
| Uniform broader core reduction and geometric coverage | Open |
| Runtime or artifact-size saving | Not claimed |

The 231 replacements use periodicity, reflection, exchange of paired
endpoints and shared charge bounds. Their complete consumers are checked in
[`CompleteAudit`][audit]; they are not merely lemmas beside an unchanged proof.
The audit also rejects the original unconditional theorem and 236 superseded
checker declarations. It now requires the joint-profile law and the split transfer, and
excludes the original configuration-1, configuration-2 and configuration-4
certificates from the complete endpoint dependencies. Shared reference modules still load those
old declarations;
runtime and artifact-size savings are not claimed. Declaration counts and
independent-computation savings are different metrics.

The [degree-seven regional replacement](../../../lean/fourcolor-classical/MettapediaFourColor/Sector7Region.lean)
adds 105 fewer member-check obligations, for 336 saved across the complete
assembly. Seven signed bounds hold on the whole retained region, so its
sixteen separate hubcaps can be replaced before splitting that region.
Eight rebuilt ancestors connect this local result to the complete theorem.
The existing recursive checker and configuration certificates remain;
this is proved regional reuse, without a claim of a new uniform repair law
or fewer coverage configurations. The
[receipt](../../../tools/fourcolor/classical/sector7-region-measurements.json)
records the exact removed dependencies.

The split transfer establishes a first pair sharing one base repair. The
joint-profile certificate now gives a common finite core explanation including
the coupled configuration-4 case. Three shared boundary laws now supply all
its exterior-cover premises, with finite profile ranks and local classifications
still explicit. The next milestone is a justified broader core family and its
recognition or geometric supply, while preserving the completed theorem. The
current triangle-subdivision work connects exact two-branch colouring semantics
to the actual configurations. The integration obligations are:

1. **Proved:** configurations 1, 2 and 4 realize the two graph operations with
   their actual cyclic orders and ring coordinates. The composed equivalence
   and GSLT route cover every configuration-4 colouring. See the
   [diamond example](diamond-example/README.md).
   One interior-elimination law now describes all three actual configuration
   boundaries and reconstructs their full colouring witnesses. Its fan model
   has arbitrary lengths; extending reducibility to those lengths is separate.
2. **Proved:** the specified contracts and their boundary traces are identified in
   the same graph coordinates. The joint contraction now has an exact
   six-colour boundary formula with reconstruction. Either insertion's
   side-edge contraction alone fails the Kempe obligation, proved in Lean.
   The earlier ten-step proof established the joint repair. A shared profile
   certificate now covers all three cores, choosing both centres jointly and
   constructing the tips against that same choice. A general chord-exchange
   rule handles 71 nonterminal representatives; coupled two-ear exchanges
   handle 24 more, retaining 216 local pair classifications. Joint anchor
   projection handles the final five, retaining 44 classifications. The two-ear
   fact has six active ports; the general mask and anchor-projection proofs
   allow arbitrary width and reinsert the fixed ports.
   Its cover and input checks retain every required exterior alternative.
3. **Integrated:** the complete assembly uses the shared profile proof for
   configurations 2 and 4. Configuration 1 inherits repair from 2 via the
   general split law, with actual witness reconstruction and the validated
   contract. The audit excludes all three original certificate dependencies.
   The profile still includes boundary length, finite partner targets and
   projected signature classifications;
   this is not a proof for arbitrarily long insertion fans. The next task is
   further structural descent and a larger family with proved geometric supply.

The tube example already gives a complete physical reduction and compositional
normalization for its own infinite family. To count as a classical
configuration-check saving, it must additionally replace a dependency of the
completed assembly. That connection remains open; the independent family
result is recorded separately in the ledger.

The [diamond example](diamond-example/README.md#one-repair-through-an-unbounded-family-of-ear-contexts)
now also gives an unbounded contextual family: a triangular ear retains an old
boundary edge and adds a vertex adjacent to its ends. One theorem transfers
each diamond core's repair through any number of these operations, recovers
the intermediate GSLT colouring witnesses, and proves strict size decrease
when the ears are erased. This establishes stability of a repair under a
specified construction family. It adds no new core repair, catalogue saving,
embedded-map recognition or coverage theorem. The failed longer-fan
contraction, further uniform core descent and geometric coverage remain
research obligations. These ear consumers retain the earlier core proofs;
the new profile proof is integrated into the complete endpoint separately.

## A shared repair in the newer catalogue

The [near-linear catalogue bridge](../../../tools/fourcolor/near-linear/README.md)
provides a concrete example of a structural law organizing several published
configurations. One retained classical certificate, configuration 225, supplies
`D0604`. A single joint boundary-triangle law then supplies `D0464`, `D0465`,
`D3202` and `D0370`. Each application checks the actual complete graph, cyclic
orders and ordered boundary; the source rows and prescribed degrees are also
validated.

```text
  one retained repair certificate
                 |
     joint triangle reconstruction
                 |
      five actual catalogue entries
                 |
   compatible GSLT colouring histories
```

There is also a consistency test across two decompositions: starting with the
same colouring of `D0370`, either insertion order gives the same complete
colouring of `D0604`, including the inserted vertices. One repaired witness
therefore supports both construction histories. Independent Kempe-repair
outcomes need not coincide.

This advances the proposed compositional explanation: four local repair
obligations use one common structural argument and its retained base. The
certificate, finite representation checks and new base-coverage mask check
remain explicit. It does not yet remove any of the 633 classical coverage
entries or 629 original certificate dependencies. For this family, the next
bridge is to actual occurrences, a strict smaller-map operation and compatible
exterior reconstruction, followed by geometric supply. The newer paper's
coverage and coordinated-repair running time are not established by these
local results.

## Charge constraints on overlapping flat neighbourhoods

The complete 84 oriented discharging rules from the newer paper now have
explicit actual-graph semantics. Each application retains the full rule's
edges, degree intervals and cyclic steps. Charge counts each applicable rule
once, independently of how many occurrence witnesses describe it.

All rule observations lie within two steps of either endpoint, and every
rule requires a degree-five vertex. Consequently a flat centre of degree
seven or eight must have a degree-five vertex within radius two. This removes
the five-free branch from the classification still needed by the exceptional
closing theorem.

For two distinct flat degree-eight centres, charge exchanged between them
cancels exactly. Their combined external net supply must be forty. The
boundary sum retains the same outside vertices in both centre calculations;
independent local upper bounds need not capture that shared constraint.

These results provide exact pruning conditions for the remaining cartwheel
classification. They do not supply an exceptional pattern from zero charge,
or remove a coverage configuration. The classical ledger remains 633 coverage
entries and 629 original certificate dependencies. See the
[rule and charge account](../../../tools/fourcolor/near-linear/README.md#actual-discharge-and-a-first-classification-prune).

## From interacting charge rules to an actual reduction

There is now a structural bridge from two pinned discharging-rule readings
to the existing mixed-diamond family. Their shared vertex and root alignment
are proved, not separate choices. Two known turns from one reading and three
from the other fill five sectors around a degree-six vertex. Cyclic closure
supplies the final sector, and triangular closure exposes the diamond.

The actual-map theorem identifies dual degrees with original facial lengths,
then invokes the thirteen-to-five replacement, strict decrease by eight and
genuine colouring reconstruction. Thus this aligned rule pair cannot occur
in vertex minimality when the first sender has degree five and the shared
vertex has degree six. The surrounding graph's size and the receiver's degree
are not fixed.

The shared degree-five case illustrates how a construction collision can
supply another reduction. Five prescribed turns now return to their starting
dart, so two named outer corners are the same actual vertex. With the
remaining outer corner of degree five, the overlap exposes three consecutive
pentagonal neighbours of a pentagon. The existing twelve-to-four reduction
and joint colouring reconstruction apply.

Both shared degrees are the only possibilities allowed by these two source
rules. For a degree-five first sender, the combined theorem retains one
residual degree profile in vertex minimality: shared vertex five, remaining
outer corner six. It does not erase
that case or assume independent colour choices at the identified corner.
A second finite instance consumes the collision argument. Together these
are explicit exclusions for the remaining charge classification, with actual
reduction consumers. They do not establish that the forty-unit budget always
forces a reducible profile. Coverage and original
certificate counts are unchanged by this result. The
[rule-pair account](../../../tools/fourcolor/near-linear/README.md#two-charge-rules-force-a-shared-geometric-reduction)
separates the generic theorem, actual reconstruction, finite instance and
remaining classification obligation.

## A composed overlap forces a third charge rule

Part of the surviving degree profile now has a quantitative consequence.
With a degree-six second sender and receiver degree at least seven, the two
original rule readings together contain every edge and cyclic turn of the
larger rule `006_1`. Its actual occurrence is reconstructed by gluing those
readings, including the corner identified by the five-turn closure.

The resulting edge receives at least three net charge units: three distinct
rules apply, and the endpoint degree bounds forbid transfer in the reverse
direction. At a flat degree-eight receiver the total net supply is twenty,
so the remaining vertices contribute at most seventeen. The actual-map
consumer obtains the necessary residual degree profile through the two
previous diamond reductions and their colouring reconstruction.

This is a compositional constraint on discharging itself. Separate rule
checks cannot choose their outcomes independently when they share the same
embedded geometry. The next coverage step must determine which combinations
of these joint constraints force a reduction or a justified residual class.
This result alone changes neither coverage nor original-certificate counts.
The [package account](../../../lean/fourcolor-classical/README.md#shared-rule-readings-constrain-the-remaining-charge)
and [measurement record](../../../tools/fourcolor/near-linear/rule-pair-charge-measurements.json)
separate the general proof, actual-map consumer, finite instance and remaining
classification work.

## Shared choices constrain the whole receiver budget

The paired rule argument now retains both possible degrees of the second
sender. Two distinct incoming edges contribute at least seven net units;
the degree-five branch gives eight. Their distinctness follows from actual
cyclic order. At a flat degree-eight receiver, whose total net supply is
twenty, the rest of the graph consequently supplies at most thirteen.

Both branches have checked local instances and use the same structural law.
The actual minimal-map consumer first excludes the two reducible profiles
by reconstructing their colourings. This illustrates how reduction and
charge arguments compose: excluding a repairable geometry constrains the
remaining shared observations, which constrain the signed budget. The next
step is to classify complete neighbourhoods using those constraints. The
paired bound alone does not guarantee an occurrence or contradict flatness.
The [paired-budget account](../../../lean/fourcolor-classical/README.md#a-paired-budget-retains-both-sender-choices)
and [measurements](../../../tools/fourcolor/near-linear/rule-pair-budget-measurements.json)
record the exact hypotheses and unchanged coverage counts.

The next local repair illustrates the value of changing the decomposition.
In the degree-five sender branch above, a different edge of the same right
rule exposes the mixed diamond. The existing thirteen-to-five replacement
reconstructs its colouring. A surviving pair in a minimal counterexample
therefore has a degree-six second sender, and forces the larger charge rule
without a separate degree hypothesis. This is a removed local branch, not
a removed catalogue entry. The [rerooted-reduction account](../../../lean/fourcolor-classical/README.md#changing-the-reduction-edge-removes-a-residual-branch)
records the geometric law and actual-map consumer.

## The same construction with one additional port

The three-triangle chain now supplies a concrete example of shared geometric
reasoning across different interfaces:

```text
one degree-six centre and four consecutive neighbours
                 |
          same three-triangle fan
                 |
        joint boundary-completion law
          /                    \
     5,6,5,5                 5,6,6,5
     eight ports             nine ports
          \                    /
       existing shared colouring repair
                 |
      strict descent and reconstruction
```

The [common law](../../../lean/fourcolor-classical/MettapediaFourColor/FanBoundaryScheme.lean)
retains the same ambient vertices across all three triangles and identifies
both readings of each shared outer corner. Its geometric proof is independent
of the particular degrees and port count. Both concrete source profiles
satisfy its contracts, and both have actual minimal-map consumers with
colouring reconstruction. The nine-port consumer also recovers all fourteen
source vertices in a checked 162-vertex example.

This is a faithful instance of Ben's proposed compositional method: changing
one local degree changes the interface while the construction argument is
reused. The colouring repair still retains one classical base certificate;
reducibility for arbitrary degree profiles is not claimed. The remaining
coverage task is to show that the surviving joint charge profiles supply one
of these pieces or another certified alternative. No catalogue entry or
additional assembly certificate is removed here. The
[receipt](../../../tools/fourcolor/near-linear/extended-chain-measurements.json)
records the exact scope and audit.

## Combining the family laws into a coverage step

The diamond and both chain laws now cooperate in one geometric argument.
Two exact charge rules on the same edge force this degree pattern around
a six-valent sender:

```text
       receiver, 5, 5, a, b, 5      (one cyclic star)
                        |
             a=5        | mixed diamond
             a=6, b=5   | eight-port chain
             a=6, b=6   | nine-port chain
                        |
       all three reconstruct genuine colourings
                        |
       a surviving minimal map needs a>=7 or b>=7
                        |
       another centre within radius two of receiver
```

The [actual theorem](../../../lean/fourcolor-classical/MettapediaFourColor/ActualRuleFanSupply.lean)
proves the new centre differs from the receiver. When the surrounding ball
has zero final charge and degrees at most eight, that centre also has zero
charge and degree seven or eight. The exact source rules are `002_2` and
`003_2`; the sender has degree six and its next neighbour after the receiver
has degree five.
Three kernel-checked examples realize all three reduction branches.

This is a concrete instance of the intended compositional coverage method:
several compatible reduction laws jointly constrain the geometry that can
survive. Their original colouring witnesses and strict reductions do the
work. The new result supplies a further observation centre for an overlap
argument; it does not claim that walking between centres must terminate.
Supply of the initial rule profile and closure of every remaining overlap
are still required. The [receipt](../../../tools/fourcolor/near-linear/rule-fan-supply-measurements.json)
retains the shared diamond profile and the classical configuration-7 base
certificate. Coverage and complete-assembly certificate counts are unchanged.

## Using charge to continue a shared fan

The previous fan-supply theorem alone does not make a walk of centres
progress: two centres may point back to one another through the same
six-valent sender. One branch now has a stronger conclusion from the actual
signed discharging rules.

```text
same-root rules give [receiver,5,5,a,b,5] around a six
                         |
                   a is a flat seven, b is five
                         |
          three shared senders contribute at least 3+4+3
                         |
       if all neighbours of a are low, two more units follow
                         |
             charge(a) >= -10 + 12 = 2, contradicting flatness
                         |
                a has an adjacent high-degree neighbour
                         |
     minimal-map faciality excludes the original receiver
                         |
           a third distinct centre, within radius three
```

The [signed fan law](../../../lean/fourcolor-classical/MettapediaFourColor/RuleFanCharge.lean)
reuses facial witnesses to construct several compatible rule occurrences.
It counts each rule once per edge, proves the five senders distinct, and
retains all reverse transfers. The [actual-map consumer](../../../lean/fourcolor-classical/MettapediaFourColor/ActualRuleFanCharge.lean)
uses the previously established facial triangle theorem to exclude return.
No new configuration certificate is involved. A finite example satisfies
the positive-charge hypotheses and consumes the general theorem; its exact
charge is independently computed as eight.

This advances the geometric coverage route by deriving a stronger overlap
constraint from shared information. It does not establish termination of
arbitrary centre walks. The degree-eight receiver has a deficit of twenty,
so twelve incoming units alone do not close that case. Other free-degree
profiles, initial profile supply and global coverage also remain open.
The [receipt](../../../tools/fourcolor/near-linear/rule-fan-charge-measurements.json)
keeps this progress separate from catalogue compression: the complete
assembly still retains 633 coverage entries and 629 original certificates.

## One counting law for complete receiver neighbourhoods

The [cyclic charge theorem](../../../lean/fourcolor-classical/MettapediaFourColor/CyclicCharge.lean)
extends the fan budget to a whole neighbourhood. At any receiver of degree
`d >= 7` whose neighbours all have degree five or six, let `k` be the
number of degree-five neighbours. Let `m` count wedges between consecutive
neighbours whose outer facial tip has degree five. Then

```text
final charge >= 10(6-d) + 4k + 2m
flatness therefore requires 2k + m <= 5(d-6)
```

Each five gives its direct two-unit transfer and forces one unit from each
adjacent sender. Each counted outer triangle supplies two oriented rule
occurrences using the same vertices. Reindexing the actual rotation adds
them without duplicating a rule on an edge. The bound retains the full
84-rule signed semantics: reverse transfers vanish under the stated degree
guard, and unused incoming transfers are nonnegative. Different wedges may
share an outer tip; the count is of wedges, not distinct tip vertices.

The original shared fan supplies two such tips. At its flat degree-seven
continuation, the [actual-map theorem](../../../lean/fourcolor-classical/MettapediaFourColor/CyclicFanContinuation.lean)
now proves this alternative without specifying the other free degree:

```text
third distinct high centre, adjacent and within radius three
                          OR
the retained shared vertex is the only five;
all six other neighbours are six
```

At degree eight, the same low-neighbour argument bounds the number of fives
by four. Neither residual is yet eliminated. Lean examples at degrees seven
and eight consume the common law. A separate exact program check realizes
the single-five residual: its second centre is flat, but its original
centre has charge nine. Thus it does not refute a joint-flatness or
minimal-counterexample theorem. The next obligation is to use both views'
flatness or find a certified reduction in that residual.

The [receipt](../../../tools/fourcolor/near-linear/cyclic-charge-measurements.json)
records the 17-root audit and finite checks. This is one uniform charge
argument and a stronger local classification. The complete assembly still
retains 633 coverage entries and 629 original certificates; universal
profile supply and termination remain open.

## An extra transfer exposes an existing repair

The cyclic budget leaves a precise degree-seven residual: one retained
five-valent neighbour and six six-valent neighbours. Joint flatness alone
does not remove it. Three further legal flips of the earlier example make
both centres flat, while retaining the same source fan and this profile.
The resulting example contains an eight-port chain.

The reusable step is a source-rule closing law in
[ExtraChargeReduction.lean](../../../lean/fourcolor-classical/MettapediaFourColor/ExtraChargeReduction.lean).
Read rule `004_1` on its actual directed edge. Suppose its sender has degree
five, its shared neighbour has degree six, and the sender's second
successor has degree five. Closing the sender's five-step rotation supplies
the missing facial triangle at the outer vertex:

```text
one complete source rule + retained five-valent companion
                            |
             close the actual five-step star
                            |
                shared outer facial triangle
                     /                 \
             outer degree 5       outer degree 6
                     |                 |
                mixed diamond     word 5,6,5,5
                     |                 |
                existing compatible colouring reconstructions
```

The same argument recognizes the two repairs without choosing independent
boundary colourings. The actual-map consumer uses the existing strict
reductions and reconstructs the original colouring. In the preceding
single-five residual, the companion is supplied by the original shared fan,
and the shared degree-six hypothesis follows from the residual profile.
Consequently that extra source-rule check must be false in a minimal map.
This is a restriction on the remaining actual observations, not a claim
that all other incoming charge is absent.

Two finite examples consume the common theorem, one in each outer-degree
branch. The eight-port example also constructs the full boundary occurrence.
The modified jointly flat example and its exact signed transfers are
independently program checked. The existing classical configuration-7
certificate and shared diamond profile remain in the reconstruction path.
No new catalogue entry or assembly dependency has been removed. See the
[receipt](../../../tools/fourcolor/near-linear/extra-charge-measurements.json)
for proof scope and replay costs.

## The residual has an exact budget

The next step makes all the remaining incoming information explicit.
For a receiver of degree `d >= 7` with only degree-five and degree-six
neighbours, the complete signed charge is

```text
10(6-d) + 4 × five-neighbours + 2 × marked outer five-tips
        + number of extra oriented rule-edge matches.
```

Each marked wedge uses its actual outer vertex. If two wedges share a tip,
they still correspond to different oriented rule-edge pairs; nothing is
counted as an independently chosen boundary colouring. One proof covers
all receiver degrees in this domain and all 84 source rule types.

The shared fan already supplies two marked tips. In its single-five
flat-seven branch the exact identity leaves only:

```text
                 retained single-five profile
                             |
             +---------------+---------------+
             |                               |
       two marked tips                 three marked tips
       two extra matches               no extra matches
             |                               |
             +---------- geometric closure OPEN
```

Both charge budgets occur in independently checked spherical examples with
both centres flat. The two-extra example is already excluded by the preceding
marked-edge reduction; it does not realize that additional residual constraint.
The no-extra example satisfies the marked-edge exclusion and shows that complete elimination
of additional transfers does not, by itself, eliminate this profile.
The common source is `D3009`: its core is exactly the seven-valent
centre and its one five-valent and six six-valent neighbours. Both finite
examples have a complete source-graph match with distinct vertices and
an induced core. The general occurrence is now proved in the next section;
its colouring reconstruction remains open.

The general identity and actual-map budget classification are proved in
Lean. Two base receivers also consume the identity, giving exact formulas
`2 + E` and `8 + E`. Their numerical extra counts and resulting charges
are independently program checked. This adds one uniform accounting
law, not a colouring repair or a smaller unavoidable catalogue. See the
[receipt](../../../tools/fourcolor/near-linear/exact-charge-measurements.json)
for the distinction between kernel proofs and finite program evidence.

## The residual now constructs a complete wheel

The source-occurrence obligation has closed. From the seven-valent centre,
one five-valent neighbour and six six-valent neighbours, Lean constructs
all 21 vertices of D3009, with every source edge, prescribed degree and
interior cyclic turn. All vertices are distinct and within radius two of
that same centre. This is a theorem about the actual minimal facial dual,
not an inference from the tested examples.

```text
actual degree profile
        |
ordered wheel core                 PROVED at arbitrary degree
        |
complete neighbour stars
        |
identify shared outer corners      PROVED
        |
exclude core capture and
boundary collisions                PROVED using short-cycle laws
        |
complete D3009 occurrence           PROVED
        |
compatible colouring repair        OPEN
        |
strict descent and reconstruction  OPEN
```

The key retained information is who owns each outer port and how the other
star reads the same corner. If two ports collide, their owners and the centre
form a four-cycle. Its necessary chord forces the owners to be consecutive;
faciality then forces the port to be their already identified seam. That
rules out a collision between different source ports. The geometry has a
single joint map throughout, matching the construction-and-gluing mechanism.

The [actual consumer](../../../lean/fourcolor-classical/MettapediaFourColor/ActualWheelOccurrence.lean)
retains the previous fan's centre, marked neighbour, rule exclusion and exact
charge budget. Both budgets produce the same complete source shape. It does
not yet colour that shape in every required exterior. The
[receipt](../../../tools/fourcolor/near-linear/wheel-occurrence-measurements.json)
records the sixteen-root audit and regression gates. Geometry adds no repair
certificate; the prior residual supply retains configuration 7. Coverage
remains 633 entries /629 original certificate dependencies.

## The wheel's colouring choices now compose exactly

The residual D3009 wheel now has a complete bridge from its source construction
to a shared cyclic colouring argument:

```text
eleven Y steps + eight H steps       [proved exact source and cyclic order]
                |
choose one centre colour
                |
compose allowed rim colours         [proved uniformly for wheel interfaces]
                |
close at the retained starting colour
                |
actual source colouring              [proved, fixing every boundary colour]
```

The [witness equivalence](../../../lean/fourcolor-classical/MettapediaFourColor/WheelColouring.lean)
retains the full colouring, so it preserves both existence and multiplicities.
The [GSLT interpretation](../../../lean/fourcolor-classical/MettapediaFourColor/WheelColouringGSLT.lean)
allows any split into sectors. Both sectors use the same centre colour and
must agree at both seams. The
[D3009 consumer](../../../lean/fourcolor-classical/MettapediaFourColor/D3009Colouring.lean)
proves this for the actual pinned source and its thirteen ordered ports.

The small checked example shows why this matters. For boundary colours
`0101010101013`, all seven rim vertices must use only colours 2 and 3.
Each sector has a colouring history, but an odd cycle cannot close with two
colours. An actual successful source colouring supplies a second example in
which both sectors do stitch. Thus the theorem identifies the information
composition must keep; it does not demand that every partial choice survive.

An [independent finite test](../../../tools/fourcolor/near-linear/wheel-repair-probe.json)
finds no surviving obstruction under full noncrossing Kempe-pairing closure
for the corresponding wheels of widths five, six and seven. The degree-seven
test uses D3009 itself: 66,430 canonical boundary traces, 7,496 direct
extensions and eleven repair rounds. These are discovery results, not a Lean
D-reducibility proof or an unbounded family theorem.

The remaining task is to certify compatible exterior repair and actual
strict reconstruction, then integrate the geometric supply argument. A
first kernel-cost test is now certified below. The earlier eleven-port
D1774 repair required about 100 minutes of finite kernel checking, and this
source has nine times as many canonical states; the full-table cost remains
to be measured. The uniform extension theorem can serve
that checker, but it does not eliminate the repair obligation. Coverage and
original certificate counts remain 633 /629. The
[receipt](../../../tools/fourcolor/near-linear/wheel-colouring-measurements.json)
records the exact scope and audit.

## Repairing the failed wheel closure

The boundary `0101010101013` above now has a
[kernel-certified repair](../../../lean/fourcolor-classical/MettapediaFourColor/WheelSeedRepairChecked.lean).
It does not extend unchanged. Instead, every Kempe-closed exterior relation
containing its trace admits another trace that both the exterior and the
actual D3009 source permit.

```text
sectors with incompatible closing colours
                  |
retain the actual exterior's joint chord pattern
                  |
one of eight checked source colourings
                  |
both sectors close with one centre and two shared seams
                  |
actual Y/H construction has the same repaired trace
```

The finite certificate has nine states: the failed initial trace and eight
terminal source colourings. Its one repair step covers all 132 noncrossing
pairings of twelve active ports. It supplies whole-chord masks, including
three-chord exchanges, rather than choosing a colour independently at each
port. The checker also verifies every edge of each terminal source colouring.
The three-chord answers are permitted choices; their presence does not prove
that three-chord moves are necessary.

`repaired_sectors` consumes the certificate through the uniform cyclic law;
`repaired_construction` transports the same trace back to the exact source
construction. This is a concrete instance of successful compatible choices
repairing an unsuccessful initial composition. It retains a small finite
certificate and makes no claim of a uniform repair theorem for all widths.

The [measurement record](../../../tools/fourcolor/near-linear/wheel-seed-repair-measurements.json)
records replay costs and dependency checks. All remaining thirteen-port
traces still need certified coverage. The actual disk and strict-reduction
consumer are now established conditional on that full repair law, as follows.
The complete assembly still has 633 coverage entries and 629 original
configuration certificate dependencies.

## The recognised wheel and its actual exterior

The [wheel embedding](../../../lean/fourcolor-classical/MettapediaFourColor/D3009Preembedding.lean)
now connects the complete occurrence to the same construction used by colouring
semantics. Its 94 source darts retain their endpoints and cyclic positions;
the off-perimeter disk is injective. The
[geometric repair consumer](../../../lean/fourcolor-classical/MettapediaFourColor/D3009RepairGeometry.lean)
then has this dependency structure:

```text
actual degree profile -> complete wheel -> same injective disk     proved
chosen interior edge -> valid contract                            proved
strictly smaller map -> initial contract colouring                proved
all proper thirteen-port traces -> compatible wheel repair        required
joint repair + actual exterior -> whole-map colouring              proved conditionally
```

The all-input repair law is the only remaining local input for this wheel
consumer. It may be supplied by a checked finite certificate or a uniform
argument; the current seed proof supplies only one initial trace. Conditional
on the full law, the exact flat residual must instead expose another
high-degree neighbour within radius three. This is one geometric branch,
not universal coverage. Catalogue counts remain 633 /629.

## Verification and attribution

The classical mathematics is due to Robertson, Sanders, Seymour and Thomas;
the formal development follows Gonthier and Werner through Chris Emery's MIT
Lean port, pinned at `3db71e0a786a1f19be04c5266fe3d06fed216885`.
The [source record][sources] gives provenance and licences. The contributions
here are the compositional adapters, representation and geometry bridges,
reusable witness theory, family results, and measured certificate sharing.

The [complete replay record][measurements] contains source and artifact hashes
for 818 reference modules. Their recorded frontend times total 28,891.49
seconds, including earlier pilot runs; imported Mathlib and Mettapedia builds
are outside that total. The original final integration gate took 27.174
frontend seconds and audited 124,340 imported public declarations. Only
`propext`, `Classical.choice` and `Quot.sound` occur in the audited roots.
The [joint repair record](../../../tools/fourcolor/classical/diamond-joint-repair-measurements.json)
records the later family and complete-assembly checks.
The [summary record](../../../tools/fourcolor/classical/diamond-summary-measurements.json)
records the subsequent shared elimination law and its consumed reconstruction.
The [profile record](../../../tools/fourcolor/classical/diamond-profile-measurements.json)
records the shared finite core certificate and its complete endpoint audit.
The [reusable-semantics audit][reuse-audit] separately checks the graph and MeTTa
consumers. Build instructions are in the [package guide][package].

[complete]: ../../../lean/fourcolor-classical/MettapediaFourColor/Complete.lean
[package]: ../../../lean/fourcolor-classical/README.md
[ledger]: ../../../tools/fourcolor/classical/compression-ledger.json
[companion]: ../goertzel_4cp.tex
[assembly]: ../../../lean/fourcolor-classical/MettapediaFourColor/ClassicalAssembly.lean
[source]: ../../../lean/mettapedia/Mettapedia/GraphTheory/FourColor/SourceConstructionGSLT.lean
[gluing]: ../../../lean/mettapedia/Mettapedia/GraphTheory/FourColor/OpenTangleWitnessComposition.lean
[reconstruction]: ../../../lean/fourcolor-classical/MettapediaFourColor/EmbeddedReconstruction.lean
[trace]: ../../../lean/mettapedia/Mettapedia/GraphTheory/FourColor/VertexCodeTrace.lean
[vertex]: ../../../lean/mettapedia/Mettapedia/GraphTheory/FourColor/VertexConstructionGSLT.lean
[relations]: ../../../lean/mettapedia/Mettapedia/GSLT/Core/RelationalRouteSemantics.lean
[v23]: ../../Goertzel_4cp.tex
[transport]: ../../../lean/fourcolor-classical/MettapediaFourColor/HypermapTransport.lean
[tait]: ../../../lean/fourcolor-classical/MettapediaFourColor/SourceTait.lean
[representations]: ../../../lean/mettapedia/Mettapedia/GraphTheory/Representation/README.md
[tubes]: ../../../lean/mettapedia/Mettapedia/GraphTheory/FourColor/ZigzagTubeCompression.lean
[tube-geometry]: ../../../lean/mettapedia/Mettapedia/GraphTheory/FourColor/ZigzagTubeReplacement.lean
[sweeps]: ../../../lean/mettapedia/Mettapedia/GraphTheory/FourColor/FaceRegionSweep.lean
[face-boundary]: ../../../lean/mettapedia/Mettapedia/GraphTheory/FourColor/FaceRegionStepBoundary.lean
[kempe]: ../../../lean/mettapedia/Mettapedia/GraphTheory/FourColor/Compositional/KempeChannelSplice.lean
[fork]: ../../../lean/mettapedia/Mettapedia/GraphTheory/FourColor/PhysicalForkCodeBase.lean
[alternatives]: ../../../lean/mettapedia/Mettapedia/GraphTheory/FourColor/BoundaryTriangleAlternatives.lean
[metta]: ../../../lean/mettapedia/Mettapedia/OSLF/MeTTaIL/PremiseRouteSemantics.lean
[branching]: ../../../lean/mettapedia/Mettapedia/GraphTheory/FourColor/BranchingInterfaceObstruction.lean
[growth]: ../../../lean/mettapedia/Mettapedia/GraphTheory/FourColor/GoertzelV24TubeCountGrowth.lean
[pentagon]: ../../../lean/mettapedia/Mettapedia/GraphTheory/FourColor/Compositional/PentagonKempeSupport.lean
[audit]: ../../../lean/fourcolor-classical/MettapediaFourColor/CompleteAudit.lean
[sources]: ../../../tools/fourcolor/classical/README.md
[measurements]: ../../../tools/fourcolor/classical/complete-assembly-measurements.json
[reuse-audit]: ../../../tools/fourcolor/classical/audit/ReusableSemanticsAudit.lean
