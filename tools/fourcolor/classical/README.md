# Classical Four Colour sources and compression baseline

## From the contact graph to a complete colouring

[FiveSixSeventeen](../../../lean/fourcolor-classical/MettapediaFourColor/FiveSixSeventeen.lean)
closes every original five/six source through 17 vertices by strict
induction on darts. A nonempty group closed under contacts among sixes
needs at least five members to avoid the matched wheel and single-six
choice by this test. At equality it touches at most eleven fives.
[The size bound](../../../lean/fourcolor-classical/MettapediaFourColor/FewEarSize.lean)
closes the auxiliary branch below 90 darts, precisely enough for the
source branch through 90. The [audit](contact-selection-measurements.json)
records which conclusions still require the two continuation clauses.

The contact threshold is sharp. On a
[concrete sphere of order 18](../../../lean/fourcolor-classical/MettapediaFourColor/EighteenContact.lean)
the centres form a ring and the simple choice fails. A shared
[periodic construction](../../../lean/fourcolor-classical/MettapediaFourColor/ContactBelt.lean)
nevertheless succeeds. See the [Micromath comparison](../micromath/selection/README.md)
for two proofs on the same set of 96 directed edges.

## Two covers of a five/six sphere

[The direct base](../../../lean/fourcolor-classical/MettapediaFourColor/FiveSixFifteen.lean)
colours all original five/six spheres through 15 vertices, before any
recursive reduction. At least one vertex has only degree-five neighbours.
A five-centre supplies a pentagonal shore or the whole icosahedron.
A six-centre supplies two six-rings and at most two vertices farther out.
Alternate colour pairs on the rings and reuse the inner pair outside.

The bound for this particular supply test is sharp. A
[16-vertex sphere](../../../lean/fourcolor-classical/MettapediaFourColor/SixteenContact.lean)
has a six next to every vertex. Its two ordered six-edges admit exactly
a reversal or a disjoint pair. [Joining two or more copies](../../../lean/fourcolor-classical/MettapediaFourColor/ContactPairChain.lean)
removes the order restriction and preserves the same three colour
pairings as a long pentagonal strip.

[The same overlap argument](../../../lean/fourcolor-classical/MettapediaFourColor/WingCoverage.lean)
helps at the upper end. The closed stars of adjacent vertices share the
two ends and two distinct triangle witnesses. Thus twelve connected
degree-five centres cover at most 28 vertices. If each has a degree-five
neighbour, they cover at most 48. Exceeding the corresponding bound
forces an all-six wheel. General five/six coverage remains open.

See the [joint audit](two-sided-supply-measurements.json) and
[local Micromath comparison](../micromath/README.md#which-spokes-matter-for-geometric-coverage).
The classical assembly still uses 633 coverage entries, 473 original
certificates and 32 rules.

## What a pentagonal strip remembers

Across seven or more successive bands, two proper ordered five-rings
extend jointly exactly when they induce the same pairing of the four
colours. Read any cyclic x,y,x and pair x with y. Three states suffice
and all three are necessary. Six bands can fail.

The [native reduction](../../../lean/fourcolor-classical/MettapediaFourColor/FiveRingNative.lean)
keeps the original registration at both caps. Given the embedded cells
and n ≥ 6 interior rows, it deletes all n rows, saves 30n darts and
lifts every smaller colouring. The [companion proofs](../micromath/README.md)
include a witness generator, the full Lean audit and local Micromath
checks. Geometric supply of a chart remains a separate obligation.
Classical counts stay at 633 coverage entries, 473 original certificates
and 32 rules.

## Exact hole counts from a repeating pair of rows

On every five-column capped cylinder with **h ≥ 2 rows**, the smallest
possible fourth-colour class has **⌊h/2⌋ + 2** vertices. This is also the
minimum number of hubs in an independent simultaneous polygonal filling
with cancelling parity. If t closed vertex neighbourhoods contain the hubs,
then **4t ≥ h + 1**. The spatial range grows while the rule stays fixed.

* [One band](../../../lean/fourcolor-classical/MettapediaFourColor/FiveBandPalette.lean)
  forces all four colours. With three, successive triangles force a
  period of three around five columns. Each cap with its first two rows
  requires two occurrences of the designated colour.
* [The row construction](../../../lean/fourcolor-classical/MettapediaFourColor/FiveCylinderMinimum.lean)
  repeats 01012 and 23201, shifting one place to the left after every
  pair. The first pole takes 3. At odd height the last row is a shift of
  01012 and its pole takes 3. At even height replace the final second row
  by the corresponding shift of 23203 and give its pole 1.
* [Minimum support](../../../lean/fourcolor-classical/MettapediaFourColor/PolygonSupportMinimum.lean)
  transfers the whole colouring to and from a joint polygonal program
  on simple five/six spheres. The [sharp reduction](../../../lean/fourcolor-classical/MettapediaFourColor/FiveCylinderOptimalReduction.lean)
  uses the actual spherical cylinder and loses six darts per site. The
  [covering bound](../../../lean/fourcolor-classical/MettapediaFourColor/FiveCylinderLocality.lean)
  counts bands and caps touched by a closed star.

The earlier cylinder family already had a colouring. The new argument
gives an optimal support and exact readback at every height. Its lower
bound applies to this simultaneous reduction and leaves successive
changes of map open.

## Selecting the fourth-colour sites from a region

[Triangle propagation](../../../lean/fourcolor-classical/MettapediaFourColor/TriangleFront.lean)
names the three remaining colours by one ordered triangle. Two distinct
neighbour names force the third. Inside the allowed region, a vertex
seeing all three must use colour four. [Shrinking the region](../../../lean/fourcolor-classical/MettapediaFourColor/TriangleFrontZone.lean)
by removing its neighbours preserves every feasible support. A conflict
outside the region rules out every subset of that region.

On the [25-vertex two-ear child](../../../lean/fourcolor-classical/MettapediaFourColor/TriangleFrontEdgeZone.lean)
two closed stars are necessary and sufficient to contain the fourth
colour. On the [32-vertex sphere](../../../lean/fourcolor-classical/MettapediaFourColor/TriangleFrontThreeStars.lean)
three are necessary and sufficient. The [same sphere](../../../lean/fourcolor-classical/MettapediaFourColor/TriangleFrontExamples.lean)
has two independent five-site choices meeting every pentagonal wheel.
Exchanging one vertex changes a forced conflict into a complete colouring
that also respects two extra contacts.

The [joint induction](../../../lean/fourcolor-classical/MettapediaFourColor/FiveSixJointInduction.lean)
uses the new reduction on original graphs and after native ear deletion.
Universal supply on the two residual domains remains open. See the
[proof and replay receipt](triangle-front-measurements.json) and the
[dependency audit](../../../lean/fourcolor-classical/MettapediaFourColor/FiveSixJointAudit.lean).

## Few-ear continuations beyond midpoint restoration

The [subcubic rim law](../../../lean/fourcolor-classical/MettapediaFourColor/SubcubicRimColouring.lean)
extends one two-coloured boundary through an actual exterior. A copied
colour closes the last greedy step. The marked hub uses the third
colour, and the independent corners use the fourth. The
[face cover](../../../lean/fourcolor-classical/MettapediaFourColor/FaceCentreRimSupply.lean)
supplies the degree bound by pairing consecutive spokes in the cyclic
rotation.

The [one-ear and three-ear controls](../../../lean/fourcolor-classical/MettapediaFourColor/FewEarSubcubicExamples.lean)
have 33 and 59 vertices. Both exclude midpoint restoration. Their
compatible polygon fillings yield Eulerian spheres with 21 and 40
vertices in the independent replay. The 25-vertex two-ear child defeats
subcubic packing. Six mixed fans give it an actual 19-vertex Eulerian
reduction. The joint induction consumes both kinds of continuation.
Universal supply for the remaining one-to-three-ear maps stays open.
[Audit and replay receipt](few-ear-continuation-measurements.json).

```sh
python3 tools/fourcolor/classical/check_few_ear_face_centres.py
```

## Joint five/six induction and its geometric remainder

[One strong induction on actual darts](../../../lean/fourcolor-classical/MettapediaFourColor/FiveSixJointInduction.lean)
supplies both strict smaller-map interfaces from two named residual clauses.
The native domain excludes parallel edges away from its marked core by a
two-cap incidence count. The four-ear branch handles adjacent and separated
tips with compatible complete witnesses.

The [independent small base](../../../lean/fourcolor-classical/MettapediaFourColor/SmallFiveSixBase.lean)
colours every original five/six sphere on at most fourteen vertices by
recognizing a capped antiprism. The [midpoint recognition law](../../../lean/fourcolor-classical/MettapediaFourColor/MidpointRecognition.lean)
determines the corner set from a degree-five vertex. An actual coarse sphere
has one quarter of the darts, and one coarse field lifts across all retained
and added corner-to-midpoint contacts. Joint native ear reconstruction uses
that same field.

The open domains are the one-to-three-ear chordless mixed native rims beyond
midpoint restoration and the original 18–72-vertex cases beyond the proved
entry operations. The 32-vertex native child in the replay has a vertex count
incompatible with midpoint restoration. A mixed fan repair colours it and
reconstructs the 33-vertex parent. A separate original 32-vertex terminal has
a six-fan repair. The [receipt](five-six-joint-measurements.json) gives the
formal results, fixed physical examples and classical baseline.

```sh
python3 tools/fourcolor/classical/check_five_six_joint_examples.py
```

## Earlier geometric receipts

The [antipodal pentacap receipt](native-antipodal-pentacaps-measurements.json)
strengthens the geometric branch. An unfilled original induced five-cycle
supplies two actual degree-five centres with five degree-five neighbours
each. Their complete closed neighbourhoods lie on opposite native shores,
are disjoint, and exhaust all twelve source defects. Every remaining
source vertex has degree six. The eight-root geometry audit uses no
colouring, finite repair base, discharging or minimality. This reconstructs
the antipodal-pentacap part of Kutnar--Marušič's Theorem 2.4; whole-source
cylinder recognition and an independent source colouring remain open.

```sh
python3 tools/fourcolor/classical/check_native_antipodal_pentacaps.py
python3 tools/fourcolor/classical/replay_family.py \
  --reference lean/externals/fourcolor --mettapedia lean/mettapedia \
  --package lean/fourcolor-classical \
  --output lean/fourcolor-classical/.lake/native-antipodal \
  --library-output lean/fourcolor-classical/.lake/build/lib/lean \
  --modules NativePentagonalCutPurity NativeAntipodalPentacaps \
    NativeAntipodalPentacapsAudit
```

The [native wheel/diamond receipt](native-wheel-diamond-supply-measurements.json)
records an operation supplied by every original connected simple spherical
triangulation with degrees five or six and more than 72 vertices. If an
induced five-cycle has no common degree-five neighbour, actual inward
peeling supplies a pentacap and hence the existing shared diamond repair.
Its smaller spherical bridgeless cubic map has exactly 24 fewer original
darts; every complete Tait colouring reconstructs an original four-colouring.
Otherwise the original wheel supplier gives a nonempty separated batch,
an actual smaller planar carrier and complete shared reconstruction.

The pentacap argument reconstructs known mathematics from
[Kutnar--Marušič, Theorem 2.4](https://arxiv.org/abs/math/0702511), with literal
native shores and original facial transport. The 14-root audit excludes
the completed Four Colour theorem, original configuration certificates,
discharging and minimality. The geometric roots have no finite repair data;
the diamond consumer retains the existing shared base of 236 representatives
and 92 joint-profile types. No new colouring table or certificate removal
is credited. The baseline remains **633 / 473 / 32**.

This supplies operations, rather than a closed colouring induction. Smaller
outputs need not remain in the five/six class, and the at-most-72 residual
is open. The [native replay](check_native_wheel_diamond_supply.py) checks
four terminal shores on the preserved 17- and 32-vertex sources, and actual
retained-dart wheel carriers on the 4,539- and 4,327-vertex sources. Both
large contractions lose 48 darts but create a degree-30 node and twelve
digons. These are actual parallel-edge carriers; merging their edge
identities would conceal the output-domain obligation.

```sh
python3 tools/fourcolor/classical/check_native_wheel_diamond_supply.py
python3 tools/fourcolor/classical/replay_family.py \
  --reference lean/externals/fourcolor --mettapedia lean/mettapedia \
  --package lean/fourcolor-classical \
  --output lean/fourcolor-classical/.lake/native-wheel-diamond \
  --library-output lean/fourcolor-classical/.lake/build/lib/lean \
  --modules FifteenPortPentagons NativePentacapSupply NativePentacapDiamond \
    NativePentacapReduction NativeFiveSixOperationSupply NativeFiveSixOperationAudit
```

The [native chart receipt](native-chart-fold-measurements.json) records a
boundary-fixed cyclic-band fold, its actual capped-cylinder consumer, and
mixed-polygon reduction for every row length of the five-column cylinder.
It also records a native two-dimensional transport theorem: a five/six
sphere cannot have a translation orbit avoiding every pentagon. This is
defect encounter, not an injectivity or collision-to-reduction theorem.
The 32-root constructive audit excludes the complete theorem, classical
repair certificates, discharging and minimal-counterexample premises.
The classical ledger remains **633 / 473 / 32**.

Replay the solver-free native folds, whole-colouring reconstruction and
six-direction transport words:

```sh
python3 tools/fourcolor/classical/check_cyclic_band_fold.py
python3 tools/fourcolor/classical/check_flat_transport_defect.py
```

The [intrinsic reduction theorem](../../../lean/fourcolor-classical/MettapediaFourColor/IntrinsicParityColouring.lean)
now closes a geometric class independently of this classical assembly:
maximal pieces without a small clique separator are tetrahedral or Eulerian.
A degree-only test suffices; native sphere geometry supplies the piece
embeddings, reductions and strict descent. Whole-colouring reconstruction
and two unbounded mixed consumers are checked. A paired parity-defect fold
also covers indecomposable odd bipyramids. Universal supply for the remaining
odd pieces is open. The [receipt](intrinsic-reduction-measurements.json)
records the independent 31-root audit and fresh leaf checks; it credits no
additional removal from the **633 / 473 / 32** classical ledger.

The [adaptive boundary receipt](boundary-release-core-measurements.json)
records a more recent, precisely scoped obstruction. A specified minimum
188-vertex defect region in an original 4,539-vertex sphere admits no
four-colouring that leaves each exterior value unchanged or changes it only
to colour four. The 20-variable contradiction and its actual-path
interpretation are Lean-proved. The native occurrence and minimum are
independently program-checked. Absorbing two original vertices permits a
124-hole polygon programme with complete reconstruction and 744 fewer
darts. This does not prove that two is optimal, or supply the adaptive choice
universally. The classical ledger remains unchanged.

Replay the native geometry, obstruction and positive programme from the
repository root (Python with NetworkX):

```sh
python3 tools/fourcolor/classical/check_boundary_release_core.py
```

The optional minimum certificate uses NumPy and a C++17 compiler. Generate
the terminal-subset bounds, then verify their inequalities independently:

```sh
mkdir -p build/boundary-release
python3 tools/fourcolor/classical/check_boundary_release_core.py \
  --write-steiner-input build/boundary-release/sphere.txt
c++ -O2 -std=c++17 tools/fourcolor/classical/terminal_tree_probe.cpp \
  -o build/boundary-release/terminal-tree
build/boundary-release/terminal-tree build/boundary-release/lower.bin \
  < build/boundary-release/sphere.txt > build/boundary-release/tree.json
python3 tools/fourcolor/classical/check_boundary_release_core.py \
  --minimum-bounds build/boundary-release/lower.bin
```

The independent checker uses the stored matching tree and tests all root,
edge and split inequalities; it does not trust the C++ recurrence. These
native and minimum checks are not Lean proofs. The
[fan-capacity receipt](fan-repair-capacity-measurements.json) separately
records a native Lean obstruction to hexagonal fans alone and a mixed
pentagonal/hexagonal repair.

The [current complete assembly](../../../lean/fourcolor-classical/MettapediaFourColor/TriangleChainComplete.lean)
retains **633 coverage entries / 473 original repair certificates / 32 rules**.
Its [dependency audit](triangle-chain-measurements.json) removes 56 originals
from the preceding 529-certificate assembly: five in the first extension
batch and 51 in seven further batches. All four complete endpoints have
exactly the same removal set and add no original certificate.

The operation is one uniform boundary-triangle contraction-repair law.
It retains every selected old edge and transports a complete colouring
through one common exterior. Examples include R115 from R131 from R160,
and R419 from R559 from R562. The 51 new repairs share 38 retained bases;
89 complete native maps, ordered boundaries and contraction geometries
remain finite checks. No new colouring tables or repair schemes are used.

The saved domain of 57 candidates is fully classified: 56 are installed;
R360 retains its original certificate. For the proposed R394 → R377 → R360
chain, [Lean proves](../../../lean/fourcolor-classical/MettapediaFourColor/TriangleChainContractObstruction.lean)
that R377 has a complete contracted field, while the inherited R360
contract forces equality across an uncontracted edge. The obstruction
concerns that contract, not every possible repair of R360.

This is a reduction in independent repair dependencies. The 633-entry
coverage argument and 32 rules remain; independent higher-fan finishing,
ambient strip repair and universal coverage by a few laws remain open.
Reference modules can still bundle unused original declarations. This is
a theorem-dependency reduction; no whole-proof time or byte saving is credited.

The geometry-only [batch specification](triangle-chain-spec.json) can be
regenerated with `generate_boundary_triangle_extensions.py`. It uses the
pinned RSST source supplied by the caller. Recheck the leaf modules in
batch order (Inputs, Repair, Audit), then TriangleChainResidual,
TriangleChainSound, TriangleChainComplete and TriangleChainCompleteAudit.
The obstruction modules are checked separately. The audit command is:

```sh
python3 tools/fourcolor/classical/audit_triangle_chains.py \
  --configurations "$FOURCOLOR_RSST_CONFIGURATIONS" \
  --kernel-reports build/chain-*/family-results.json \
  --output build/triangle-chain-measurements.json
```

The following sections retain the independently scoped results and earlier
assembly stages that lead to this endpoint.

The [uniform middle proof](../../../lean/fourcolor-classical/MettapediaFourColor/FanMiddleRepair.lean)
handles every auxiliary middle length `m >= 3`. Its graph starts as an
`m`-cycle plus one leaf, receives `m-1` four-neighbour insertions, then one
three-neighbour cap. The original joint boundary predicate survives every
step. One affine change aligns the final proper triangle with the retained
cap, carrying the entire middle colouring and observation together.

The [native inputs](../../../lean/fourcolor-classical/MettapediaFourColor/FanMiddleNative.lean)
check complete edge covers, prescribed degrees and ordered boundaries for
all five one-six fans, hub degrees seven through eleven. Two further
consumers are local fan disks in supplied spherical triangulations; exterior
boundary chords remain constraints of the outside relation. The
[receipt](fan-middle-repair-measurements.json) records the 41-root dependency
audit, exact geometry regeneration and preserved complete-assembly artifacts.
The proof uses neither original configuration certificates nor a completed
Four Colour endpoint. The generator produces only geometric inputs.

This proves the auxiliary repair uniformly. It does not prove that every
persistent fan obstruction conserves the middle sum. Consequently no new
oracle, strict native reduction, certificate removal or kernel saving is
credited by that middle-repair result; its assembly baseline was **633 / 529 / 32**.

```sh
python3 tools/fourcolor/classical/replay_family.py \
  --reference lean/externals/fourcolor --mettapedia lean/mettapedia \
  --package lean/fourcolor-classical \
  --reference-artifacts "$FOURCOLOR_REFERENCE_ARTIFACTS" \
  --library-output lean/fourcolor-classical/.lake/build/lib/lean \
  --output build/fan-middle-kernel \
  --modules MiddleFrontierWitness FanMiddleConstruction FanMiddleCycle \
    FanMiddleInitial FanMiddleRepair FanMiddleGlue FanMiddleNative \
    FanMiddleNativeConsumers FanMiddleRepairAudit
python3 tools/fourcolor/classical/audit_fan_middle_repair.py \
  --kernel-report build/fan-middle-kernel/family-results.json
```

The [existing-cap audit](existing-cap-observer-measurements.json) proves an
actual planar counterexample to refining a Kempe-closed observation without
new boundary geometry. On a tetrahedron, the three vertices of one face give
a closed relation; the four vertices of a nonfacial cycle do not. The same
graph and all complete colourings are used. The two explicit matching
responses force equal colours at adjacent vertices of the complete graph.
This does not refute a cofacial refinement or ambient fan repair.

The [final-flip replay](probe_fan_final_flip.py) constructs the five one-six fans
from a smaller three-interior-vertex source by four-neighbour insertions
and one final diagonal flip. It checks exact minors, rotations and counts.
For middle length `m`, the source and target have `m+9` and `2*m+8` vertices;
their actual disk-dart counts differ by `8*(m-1)`. These are program geometry
checks. The proposed local flip helper fails in three- and four-petal
contexts: 24 and 48 source-supported boundary orbits survive the target
co-closure. The disks do not satisfy the RSST reader configuration conditions;
the replay uses the independent generic balanced-chromogram calculation.
No physical trapped exterior or full fan refutation is asserted.

```sh
python3 tools/fourcolor/classical/probe_fan_final_flip.py
python3 tools/fourcolor/classical/replay_family.py \
  --reference lean/externals/fourcolor --mettapedia lean/mettapedia \
  --package lean/fourcolor-classical \
  --reference-artifacts "$FOURCOLOR_REFERENCE_ARTIFACTS" \
  --library-output lean/fourcolor-classical/.lake/build/lib/lean \
  --output build/existing-cap-kernel \
  --modules ExistingCapObserverObstruction ExistingCapObserverAudit
python3 tools/fourcolor/classical/audit_existing_cap_observer.py \
  --kernel-report build/existing-cap-kernel/family-results.json
```

The [fan-cap replay](fan-cap-projection-measurements.json) checks two
structural laws and their native consumers. Conservation of a boundary
block's colour sum separates every chord of the same matching at its
boundary. Its middle fibre is then Kempe-closed with the complete cap
and palette phase fixed; every matching response lifts. A complete native
fan contraction assignment projects to a proper colouring of the nine-vertex
cap when its middle gap vanishes. Its three interior vertices form a triangle
and have degree five. The six-edge observation is exactly the
first two and last four edge colours of the ordered full boundary.

The Lean audit has fifteen structural roots, six consumers and twenty
controls. Two explicit zero-gap sources on spherical triangulations of
16 and 18 vertices fail fixed-boundary extension in all 1,024 and 4,096
core assignments. A four-port control also refutes inferring conservation
from a zero sum at one word. The matching controls are admitted chromograms;
they are not asserted to be the physical matchings of those two exteriors.

A separate [program probe](probe_fan_terminal_factorization.py) finds the
same terminal obstruction core in all five one-six fans. The bad counts
are 81, 284, 810, 2,471 and 7,371. They factor exactly as a zero middle sum
and a fourteen-orbit six-edge bad core. Every initial support is checked
by independent graph search, and the six-ring core by independent Python
chromograms. Fixed-cap middle games on rings three through seven clear
all fourteen directly colourable cap profiles in at most three rounds.
No colouring table is saved. These finite checks do not prove uniform
terminal-kernel containment or universal fan finishing. No oracle or
certificate removal is credited by that probe; its assembly baseline was 633/529/32.

The small [paired-fold fixture](fan-paired-fold-obstruction.json) now has an
independent [Lean proof](../../../lean/fourcolor-classical/MettapediaFourColor/FanPairedFoldObstruction.lean).
Its proper 14-vertex spherical source has 72 darts; the 16-vertex target has
84. Neither choice of the prescribed adjacent component extends to the
target. A forced-colour chain proves both nonextensions without enumerating
core assignments. A different actual component repairs it in one switch.
The [37-root audit](fan-paired-fold-measurements.json) checks both rotations,
the exact vertex/edge operation, whole fields, both saturated components and
the alternative physical history, excluding originals and complete endpoints.
Its replay also matches the public fixture to the native Lean definitions
and preserves the earlier source/object pairs. Both hosts have minimum degree
three. This refutes that immediate fold, not ambient fan repair or a trapped
class in a minimal counterexample.

```sh
python3 tools/fourcolor/classical/replay_family.py \
  --reference lean/externals/fourcolor --mettapedia lean/mettapedia \
  --package lean/fourcolor-classical \
  --reference-artifacts "$FOURCOLOR_REFERENCE_ARTIFACTS" \
  --library-output lean/fourcolor-classical/.lake/build/lib/lean \
  --output build/fan-paired-fold-kernel \
  --modules FanPairedFoldObstruction FanPairedFoldObstructionAudit
python3 tools/fourcolor/classical/audit_fan_paired_fold.py \
  --kernel-report build/fan-paired-fold-kernel/family-results.json
```

```sh
python3 tools/fourcolor/classical/replay_family.py \
  --reference lean/externals/fourcolor --mettapedia lean/mettapedia \
  --package lean/fourcolor-classical \
  --reference-artifacts "$FOURCOLOR_REFERENCE_ARTIFACTS" \
  --library-output lean/fourcolor-classical/.lake/build/lib/lean \
  --output build/fan-cap-kernel \
  --modules KempeConservedBlock KempeConservedFiber FanCapProjection \
    FanCapProjectionNative FanConservedCapConsumers FanCapProjectionAudit
python3 tools/fourcolor/classical/probe_fan_terminal_factorization.py \
  --source "$FOURCOLOR_RSST_REDUCE_SOURCE" --output build/fan-cap-factorization
python3 tools/fourcolor/classical/audit_fan_cap_projection.py \
  --kernel-report build/fan-cap-kernel/family-results.json \
  --terminal-report build/fan-cap-factorization/results.json
```

The [contraction-transport replay](facial-contract-transport-measurements.json)
checks a new source-level law and its native consumers. A simple path of
actual degree-five vertices supplies a facial peeling at any length. Every
one-hole field either finishes or becomes a complete single-edge contract
assignment at its selected endpoint. Actual exterior histories retain all
vertices and allow a component to split into several exterior components.
The two spherical fan controls have 16 and 18 vertices, hub degrees seven
and eight, and different caps. Their fixed-exterior reconstruction fails
in all 16 and 64 path assignments respectively, checked both in Lean and
independently in Python. These are ordinary spherical occurrences, with
minimum degrees three and four; no minimal-counterexample host is asserted.

The [Lean audit](../../../lean/fourcolor-classical/MettapediaFourColor/FacialContractTransportAudit.lean)
covers six structural roots, two universal native consumers and six
geometry/source/obstruction controls, with standard axioms and no original
configuration certificates. The replay preserves 95 earlier source/object
pairs. The endpoint contract still needs its own finishing law and native
smaller-map admission with strict descent. No oracle, certificate removal
or kernel saving is credited by this transport result.

```sh
python3 tools/fourcolor/classical/replay_family.py \
  --reference lean/externals/fourcolor --mettapedia lean/mettapedia \
  --package lean/fourcolor-classical \
  --output lean/fourcolor-classical/.lake/facial-contract-transport \
  --library-output lean/fourcolor-classical/.lake/build/lib/lean \
  --modules FacialContractTransport FacialContractTransportNative \
    FacialContractTransportAudit
python3 tools/fourcolor/classical/audit_facial_contract_transport.py \
  --kernel-report lean/fourcolor-classical/.lake/facial-contract-transport/family-results.json
```

The preceding [boundary-triangle pilot assembly](../../../lean/fourcolor-classical/MettapediaFourColor/BoundaryTriangleExtensionComplete.lean)
retains **524 original configuration certificates**, down from 529. The same
proved operation supplies R011 from R015 and R027 from R035. It also composes
along three complete chains:

```text
R334 -> R327 -> R324
R576 -> R570 -> R567
R626 -> R623 -> R622
```

Each arrow deletes an actual boundary triangle and transports a complete
contracted colouring assignment. The last two chains change the selected
contract throughout, so their lower repairs no longer require the old
R570 or R623 certificates. Exact native maps, ordered boundaries and all
selected edges are checked. The
[dependency audit](boundary-triangle-extension-measurements.json) verifies
that R011, R027, R327, R570 and R623 disappear from all four complete
endpoints, with no original certificate added. The existing R024 native
fan exclusion and the other shared repairs remain.

This is additional use and composition of one existing mathematical law.
No colouring table, new repair scheme, coverage entry or discharging rule
is introduced or removed. Coverage remains **633 entries / 32 rules**;
compact universal coverage and independent higher-fan selection remain open.
No kernel-time or certificate-byte saving is credited.

```sh
python3 tools/fourcolor/classical/replay_family.py \
  --reference lean/externals/fourcolor --mettapedia lean/mettapedia \
  --package lean/fourcolor-classical \
  --reference-artifacts "$FOURCOLOR_REFERENCE_ARTIFACTS" \
  --library-output lean/fourcolor-classical/.lake/build/lib/lean \
  --output build/boundary-triangle-extensions \
  --modules BoundaryTriangleExtensionInputs BoundaryTriangleExtensionRepair \
    BoundaryTriangleExtensionAudit BoundaryTriangleExtensionResidual \
    BoundaryTriangleExtensionSound BoundaryTriangleExtensionComplete \
    BoundaryTriangleExtensionCompleteAudit
python3 tools/fourcolor/classical/audit_boundary_triangle_extensions.py \
  --kernel-reports build/boundary-triangle-extensions/family-results.json \
  --configurations "$FOURCOLOR_RSST/unavoidable.conf"
```

The preceding [fan-degree assembly](../../../lean/fourcolor-classical/MettapediaFourColor/FanDegreeComplete.lean)
is unconditional and uses **529 original configuration certificates**.
The native degree-seven fan law removed R024 from the skeleton assembly.
The shared boundary-triangle law now also replaces R324, R567 and R622
using retained one-six bases R327, R570 and R623. Its four native consumer
pairs include R024/R026 as a calibration; R024 is counted only once.
The [receipt](fan-degree-contract-assembly-measurements.json) checks four
complete endpoints, exact native contractions and the unchanged earlier
artifacts. All 1,677 sole-match R024 inputs close, as do both sole-match
inputs for each new replacement, in the guarded five-presentation replay.
The preceding [532-certificate proof](../../../lean/fourcolor-classical/MettapediaFourColor/FanComplete.lean)
is preserved. Coverage remains 633 entries and 32 rules; independent
higher-degree source selection and compact universal coverage remain open.

The seven local modules can be replayed against the pinned prepared reference
artifacts. This checks the new geometry, repairs, residual classification and
four complete endpoints; it does not rebuild the original catalogue:

```sh
python3 tools/fourcolor/classical/replay_family.py \
  --reference lean/externals/fourcolor --mettapedia lean/mettapedia \
  --package lean/fourcolor-classical \
  --reference-artifacts "$FOURCOLOR_REFERENCE_ARTIFACTS" \
  --library-output lean/fourcolor-classical/.lake/build/lib/lean \
  --output build/fan-degree-replay \
  --modules FanDegreeContractInputs FanDegreeContractRepair FanDegreeContractAudit \
    FanDegreeCatalogueResidual FanDegreeCatalogueSound FanDegreeComplete FanDegreeCompleteAudit
python3 tools/fourcolor/classical/audit_fan_degree_contract_assembly.py \
  --kernel-report build/fan-degree-replay/family-results.json
```

The preceding [skeleton-degree assembly](../../../lean/fourcolor-classical/MettapediaFourColor/SkeletonComplete.lean)
uses 533 original configuration certificates.
Ninety-five configurations now share retained base repairs through one
boundary-triangle law. The fifteen aligned classes contain 247 members and
retain 152 original certificates; their individual counts are recorded below.
The existing wheel and four diamond replacements remain. The
[audit and measurements](skeleton-degree-assembly-measurements.json) record
the exact difference from the preserved 628-certificate wheel assembly.
Coverage remains 633 configurations and 32 rules. Shared reconstruction
laws are proved; universal coverage by a compact family library remains open.

Earlier construction reports retain their original ledger snapshots below.

The [branching closure receipt](branching-closure-measurements.json) records
the extension from annuli to independently defined ternary cap trees.
Arbitrarily many junctions have supplied complete fields, native planar
root contractions, strict original-dart descent and compatible continued
cap/collar reductions. Actual vertex histories are `354 -> 53 -> 34` and
`665 -> 85 -> 66 -> 34`. The actual loop components have a proved shared-phase
law; they are not replaced by independent boundary possibilities.

Replay `python3 tools/fourcolor/classical/audit_branching_loop.py` for the
physical circle-sewing obstruction and its spherical repair, together with
the actual 24-vertex bichromatic components. The sewing creates Euler
characteristic zero; filling the frontiers separately gives Euler
characteristic two. These topology checks are program evidence, distinct
from the Lean component, geometry and witness proofs. Global coverage by the
tree grammar is open, and **633 / 628 / 32** is unchanged.

The [six-star supply theorem](../../../lean/fourcolor-classical/MettapediaFourColor/SphericalSixStarSupply.lean)
adds a geometric occurrence guarantee for the degree-five/six spherical
subclass. More than 72 triangulation vertices force a degree-six hub with
six degree-six neighbours. The actual reference consumer therefore bounds
a minimal counterexample in this subclass by 72 dual vertices. The
[measurement](six-star-supply-measurements.json) separates this coverage
branch from certificate compression; the complete ledger remains
**633 / 628 / 32**.

The [joint-wheel theorem](../../../lean/fourcolor-classical/MettapediaFourColor/JointWheelMilestone.lean)
now contracts arbitrarily many separated recognized wheels in one planar
smaller map. One complete colouring reconstructs the whole original,
with exact additive dart counts and strict descent for every nonempty
batch. A radius-five packing bound gives
`N - 72 <= 16807 * selected.card` in the degree-five/six spherical class;
explicit short-cycle geometry supplies the occurrence guards.
Two actual colourable spheres use the general law, including matched
pentagon pairs and degree-eight wheels. The
[joint receipt](joint-wheel-supply-measurements.json) separates these
constructive results from the final reference-minimality consumer.
No further original certificate is removed; residual and high-curvature
coverage remain open.

The [coupled-rim law](../../../lean/fourcolor-classical/MettapediaFourColor/ThetaWheelCarrierRepair.lean)
also repairs touching odd wheels. Their two rims form a theta graph;
one joint list argument works for arbitrary path lengths and reconstructs
the complete colouring from the actual smaller planar carrier. Checked
72- and 88-vertex spherical consumers have no standard matched even-wheel
degree profile. A further consumer performs two actual reductions,
`72 -> 53 -> 34` vertices, with an exact intermediate graph identification.
Its intermediate degree-three vertices are handled explicitly. The final
quotient uses one uniform annular-band colouring for arbitrary width and
length, rather than a colouring table.

This does not give universal supply. A checked 72-vertex sphere obtained
by two diagonal flips retains the degree-five/six/seven and short-cycle
conditions but has neither recognition form. Increasing the number of
wheel nodes in a connected overlap network cannot fix that absence.
An additional program check finds standard diamond degree profiles in
this saved obstruction; it does not refute coverage by a library that
also includes diamond repairs and their geometric guards.
A separate 38-vertex sphere defeats all nine declared ways of treating
the endpoints of a cross-hat edge, each on an actual proper smaller
colouring. These are scoped recognition and witness-transport obstructions;
other operations and compatible exterior choices remain open. The
[coupled-rim receipt](theta-wheel-measurements.json) records 43 audited
roots, the exact positive and negative domains, and the unchanged
**633 / 628 / 32** baseline. The list argument follows
[Erdős, Rubin and Taylor](https://users.renyi.hu/~p_erdos/1980-07.pdf).

The [closed cap-and-annulus class](../../../lean/fourcolor-classical/MettapediaFourColor/ThetaCappedBandInduction.lean)
now extends those consumers to every length. Its graph is specified by a
sixteen-column triangular annulus and two independently prescribed end
states: a coupled 5/7-wheel cap or its collapsed pole/free-port cap.
Every full end supplies the actual theta occurrence. Its literal quotient
is the next geometric state, whose spherical rotation and connected open
boundary are proved again. The cap projections commute and give one exact
joint simple quotient.

One complete final band colouring reconstructs both caps and retains the
entire annular field. Successive vertex counts are
`72 + 16*n -> 53 + 16*n -> 34 + 16*n`; each normalized simple quotient
removes exactly 114 actual simple darts. Strict descent for each actual
retained-dart carrier is proved separately, without conflating its
parallel edges with the normalized simple graph.
This closes a constructive induction on an independently described
unbounded class, with one analytic base argument for all lengths.
The two-row, 88-vertex consumer also has checked absence of matched
even-wheel and all three short-face diamond degree profiles. The earlier
shortest consumers do contain diamond patterns elsewhere; no claim of
previously uncovered graphs is based on those examples.
The [receipt](theta-capped-band-measurements.json) records 24 independent
geometry roots and 11 reconstruction roots. They use no complete theorem,
reference noncolourability, original configuration certificates or example
colouring tables. General geometric coverage remains open; the checked
recognition obstruction above remains outside this class. No additional
certificate or coverage entry is removed from **633 / 628 / 32**.

The [mixed cap class](../../../lean/fourcolor-classical/MettapediaFourColor/MixedCapInduction.lean)
allows each end to choose independently among the collapsed disk, a
Franklin wheel, a coupled cap and its specified diagonal exchange.
All sixteen combinations have actual spherical rotations at every length.
The new chorded-theta list law repairs the exchanged cap uniformly in its
two path lengths. Exact cap projections and their commuting joint quotient
retain one complete exterior field through both reconstructions; native
planar carriers and strict actual dart descent are proved separately.

Two actual mixed chains have `88 -> 69 -> 50` and `69 -> 53 -> 34`
vertices. The first also satisfies the short-cycle geometric guards while
excluding the three declared old degree-profile recognizers. This does not
exclude every possible generic occurrence or other known reductions.
The [mixed receipt](mixed-cap-measurements.json) records 31 geometry roots,
19 reconstruction roots and a fresh replay of the unchanged complete
assembly. The closed class has fixed circumference sixteen and arbitrary
length; general supply and continued reduction outside this class remain
open. The baseline stays **633 / 628 / 32**.

The [joint boundary history](../../../lean/fourcolor-classical/MettapediaFourColor/TwoChordJointMilestone.lean)
continues beyond a proved failure of universal cap repair. After a second
diagonal exchange, a proper complete smaller colouring can prescribe a
two-colour first row that no recolouring of the whole cap can extend.
This is a witness-transport obstruction, not noncolourability.

Nevertheless, two such caps compose for every annular length. A general
greedy three-colouring of a seven-vertex core quotient supplies eight
correlated binary free-port observations, proved invariant under reversal.
One actual complete annular field uses those observations at both ends.
Its cap projections retain all nonactive values. A supplied two-row collar
then contracts 32 vertices at a time; the same field commutes with every
collar projection. The two short parity bases have one binary construction,
without a table or a favourable-choice input.

Actual chains have `104 -> 85 -> 66 -> 34` and
`120 -> 101 -> 82 -> 50` vertices. Each native cap and collar carrier is
planar with strict retained-dart descent. The collar identification
preserves every complete cyclic neighbour list, dart reversal and outer
dart. Its native carrier is formed directly from the original annular
rotation. An 88-vertex two-cap member satisfies the short-cycle
geometric guards. The [receipt](joint-boundary-measurements.json) separates
geometry, constructive and obstruction audits. Circumference remains
sixteen and general geometric supply is open. The baseline stays
**633 / 628 / 32**.

The conditional P2 development separates a checked payoff from the open
repair law. `P2Replay62.fourColorTheorem_of_P2` proves the
reference's real-plane Four Colour statement under the explicit hypothesis
that minimal counterexamples have no adjacent pentagonal faces. Its exact
logical closure has 62 original repair certificates. All seven changed
presentations and 35,412 member checks have been kernel-replayed. The
checker selects 62 configuration quizzes plus seven P2 quizzes; the source
catalogue's 633 entries and decoding equality are still imported. The
[receipt](p2-replay62-measurements.json) records proof transport, exact
dependencies, imported-but-unused bodies, bytes and fresh frontend costs.
No unconditional saving or whole-proof speedup is credited.

The earlier `P2ConditionalCatalogue.fourColorTheorem_of_P2` remains a
separate result: one uniform recognition-question argument excludes 515
quizzes, leaving 118 original repairs while retaining the full recognition
tree. Both conditional results leave P2 unproved. The earlier unconditional
assembly retains 629 original repair roots and its 619 shared charge checks;
the latter sharing is not included in the 62-certificate replay.

The [restricted-pipeline probe](p2_pipeline_probe.py) independently checks
60 retained configurations for hubs 7–11 and the corrected 62-entry set for
all seven hub arities. Its native Boolean evaluations are distinct from
the small kernel controls and the complete conditional Lean theorems.
Run `lake build p2PipelineProbe` in the classical package; the
[receipt](p2-pipeline-measurements.json) records the exact selected indices
and original-proof queries.

The [bounded replay prototype](../../../lean/fourcolor-classical/MettapediaFourColor/P2ReplayPrototype.lean)
rechecks actual source proof terms after substituting the exact 62-entry
checker. It retains all checker-dependent type and value dependencies,
with synchronous kernel checking and a rejected wrong-checker control.
Only two small roots were replayed; the
[cost receipt](p2-replay-prototype-measurements.json) separates those checks
from metadata-only estimates for the complete presentations.

The [internal-six replay](check_p2_internal_six.py) checks geometric admission
by both short-cycle deletion and actual embedded sides. All 25 adjacent
pentagon occurrences in its 80-vertex cubic input have complete rotation
roundtrips and strict four-vertex reduction. At one selected site it checks
all 84,214 exterior colourings modulo palette renaming and every current
two-colour component, including closed components. The exterior has one
class and no failed repair; this does not establish universal classwise
selection. A negative geometric control and independent Python/C colour
controls are retained in the [receipt](p2-internal6-stress-measurements.json).
Run `python3 tools/fourcolor/classical/check_p2_internal_six.py --check`.

The [persistent-core test](check_p2_persistent_core.py) selects a more
constrained admitted source: deleting its adjacent degree-five pair leaves
all 40 remaining triangulation vertices at degree at least five. Literal
opening and inverse rotation checks retain the six ordered ports. The
exterior has 68,618 palette-normalized complete fields and one actual Kempe
class, which meets the rim. Independent vertex-four backtracking, through
the same anchored star and XOR edge observations, reproduces the total,
22,247 path fields and 28,822 rim fields. It independently checks counts,
not the class partition. This is one targeted finite test, with no universal
repair claim. Run `python3 tools/fourcolor/classical/check_p2_persistent_core.py --check`;
the [receipt](p2-persistent-core-measurements.json) pins its input and sources.

The [exterior-cut law](../../../lean/mettapedia/Mettapedia/GraphTheory/FourColor/OpenTangleExteriorCutTransfer.lean)
also applies to arbitrary sewn replacement cores. Its literal L0 consumer
retains one actual complete colouring and the shared component junction.
Only the cut cardinality is transferred; cyclic shores and successful
selection remain separate obligations. The
[receipt](p2-cut-transfer-measurements.json) records the checked scope.

The [original-geometry supplier](../../../lean/mettapedia/Mettapedia/GraphTheory/FourColor/L0OriginalMinimumSupply.lean)
now derives the least-area argument's guards from the literal expanded
map alone. Endpoint simplicity, spherical cubic geometry and cyclic-five
connectivity force a connected exterior. The four-vertex replacement is
again simple, bridgeless and spherical. Exact tree recognition and whole
component transport derive noncrossing for every proper exterior field.
No five/six face bound on the smaller map is assumed.

Every permanently blocked class therefore supplies the existing essential
escaping exchange under these broader original-map hypotheses. Proving
that this exchange finishes or yields a strictly smaller witness remains
open. The literal occurrence is now supplied from the reference's
arbitrary minimal-hypermap data by the realization below. The
[receipt](p2-original-geometry-measurements.json) separates both scoped audits
and the actual strict-reduction and exchange consumers.

The [reference realization](../../../lean/fourcolor-classical/MettapediaFourColor/ReferenceRotationMinimal.lean)
now closes the map-class bridge. Vertices and edges are actual node and edge
orbits of the original darts; the face permutation and every face length
are preserved exactly. Sphere geometry and facial lengths derive endpoint
simplicity. Reference minimality supplies actual smaller-map Tait witnesses,
and compatible small-cut reconstruction derives cyclic-five connectivity.
Euler's identity gives at least 20 vertices, so the size guard for six-port
exposure is available. The [sixteen-root audit](p2-reference-rotation-measurements.json)
excludes every catalogue repair certificate and the complete Four Colour
theorem. Run `lake build kernelReferenceRotation` in the classical package.

The [pentagon-pair recognizer](../../../lean/mettapedia/Mettapedia/GraphTheory/FourColor/L0PentagonPairRecognition.lean)
derives all eight distinct vertices, nine internal edges and six exposed
ports from the actual two facial lengths. It preserves cyclic order and
reassembles the original source exactly. The
[reference consumer](../../../lean/fourcolor-classical/MettapediaFourColor/ReferenceP2Exterior.lean)
supplies the smaller map's actual Tait colouring and both complete open
pieces with their shared boundary equation. If the source were a minimal
counterexample, every actual exterior class would avoid finishing; the
existing least-area theorem supplies an essential escaping exchange.
Only the implication from that escape to finishing or a smaller canonical
witness remains open in this contradiction argument. No P2 law or
unconditional certificate saving is claimed.

The [reference structural supplier](../../../lean/fourcolor-classical/MettapediaFourColor/ReferenceP2Structural.lean)
derives Birkhoff's internal-six condition on that same source and its exact
eight-vertex sewing. The retained quizzes are excluded in both orientations
using exactly the 62 original repair roots. The geometric roots use none
of those certificates. Run `lake build kernelReferenceP2Structural`;
the [receipt](p2-structural-measurements.json) records its eight-root audit.

The [lens charge replay](check_p2_lens_charge.py) tests localization of that
coverage argument using the original discharge rules. For an actual disk,
internal transfers cancel and its final charge is
`10*(6-n2+n3) + incoming - outgoing`. In the preserved internal-six/no-62
source, all three overlap disks bounded by two simple arcs are individual
pentagons: each starts with charge ten and sends all ten out. Their final
charges are zero. The whole marked side has final charge seven, carried by
the other two intersection cells, which have more complicated boundaries.
Neither positive-charge cell contains a P2 site. Thus positive marked-side
charge does not supply positive charge in a two-arc lens, and positive
overlap-disk charge does not by itself locate a P2 inside that disk.

This is an independent program mirror of the pinned Lean `Fitp` and rule
definitions, including all 71 symmetrized rule variants and multiplicities.
The replay checks both orientations, total charge 120 and every disk's exact
boundary balance. No equivalence theorem for this mirror is asserted.
The source is colourable and has another proved family reduction; it is
neither a canonical L0 packet nor a globally minimum trapped witness. The
minimum-dependent supplier therefore remains open. No new graph or
colouring-class census, Lean proof or certificate saving is claimed. Run
`python3 tools/fourcolor/classical/check_p2_lens_charge.py --check`;
see the [receipt](p2-lens-charge-measurements.json).

The [hexagonal-collar law](../../../lean/fourcolor-classical/MettapediaFourColor/ReferenceP2HexSupply.lean)
now supplies a limited geometric alternative on the actual reference map.
Consider a hexagon with a pentagonal neighbour. If all six neighbours have
degree at most six, that pentagon has a pentagonal partner in one of the
two consecutive collar positions. The proof reads the retained quizzes
3, 6 and 20 from their literal cyclic dart operations. It returns the
actual common edge, so the conclusion meets the existing P2 recognizer's
interface. Otherwise it retains a specified neighbour of degree at least
seven. These degree conditions do not mean zero final discharging charge.

The generic cyclic argument uses no repair certificate. Its minimal-map
consumer uses exactly those three certificates, all already retained in
the 62-certificate endpoint; it uses neither P2 nor a complete Four Colour
theorem. Run `lake build kernelReferenceP2HexSupply`; the
[receipt](p2-hex-collar-supply-measurements.json) records its thirteen-root audit.
This supplies an edge near the chosen hexagon, not a new disjoint core inside
the marked region. Its pair may reproduce or overlap the original one,
while the existing two-hole transport requires disjoint cores. Compatible
relocation and strict marked-area decrease remain open. No coverage or
certificate saving is credited.

The [local density alternative](../../../lean/fourcolor-classical/MettapediaFourColor/ReferenceP2DensitySupply.lean)
removes a separate global five/six assumption. Three pentagonal incidences
at one five- or six-sided face supply a flanked edge on that same face.
If its opposite face has length five or six, one of the existing diamond
reductions applies. Otherwise the proof retains that actual opposite face
of length at least seven and its two pentagonal flanks. Minimality supplies
the face lower bound and excludes the reduction branch on the original
reference map; no catalogue repair or complete Four Colour endpoint is used.

The corresponding density bound now needs only a bound of six on the
chosen face's neighbours. Faces elsewhere may be arbitrarily long.
The old global supplier and classifier reuse these local arguments.
The [receipt](p2-density-supply-measurements.json) records the nine-root
audit and complete classical regression. Run
`lake build kernelReferenceP2DensitySupply`. The large-face branch remains
an obstruction: it gives neither a new P2 site nor compatible transport or
strict marked-area descent. No configuration saving is credited.

The [large-face bridge](check_p2_large_face_bridge.py) identifies this
obstruction with the previously tested four-vertex diamond family of
prescribed degrees `(n,5,5,5)`, whose ordered boundary has length `n+1`.
It checks an actual `n=8` occurrence in the saved internal-six/no-62 map:
all core degrees and cyclic stars, facial triangles, an injective boundary,
and the native fifteen-vertex cubic patch with nine ordered ports. The
central pentagon has neighbour lengths `5,5,8,5,8`, so it satisfies the
three-pentagon density hypothesis. The corresponding wrong degree-seven
pattern is rejected on the same map.

The first larger member, `n=7`, already has a saved 882-word abstract
Kempe-closed obstruction. The new replay checks its chromograms and colour
permutations and verifies that none of these words extends inside the
literal patch. It also verifies a particular side-contraction colouring
whose trace lies in that obstruction. This stops the unconditional fan
repair extension; it is not a result excluding every possible contraction.
The triangular fan insertion also erases an old edge, whereas the proved
boundary-ear law retains it. An explicit proper fan colouring fails to
restrict to the old graph, so the ear law cannot be substituted here.

These are independent program checks, reusing saved witnesses without
repeating closure discovery. The structural source has a checked complete
colouring and another reducible family patch; it is not a minimum or a
trapped class. No physical exterior realizing the abstract obstruction is
asserted. Thus the test rejects eliminating the large-face branch from
internal-six/no-62 alone, and rejects the stated unconditional repair
extension; MCE-dependent relocation remains open. No certificate saving is
credited. Run
`python3 tools/fourcolor/classical/check_p2_large_face_bridge.py --check`;
see the [receipt](p2-large-face-bridge-measurements.json).

An [overlap-transfer counterexample](check_p2_overlap_transfer.py) tests the
missing interface directly on one preserved source. Two P2 sites share a
pentagon and six core vertices. Their union has six contacts with the
common exterior. The existing complete source colouring gives the joint
word `(3,1,3,2,1,2)`. None of the four valid cyclic readings at the new site
extends that same field, including after global palette renaming.

The [receipt](p2-overlap-transfer-measurements.json) records a short
obstruction instead of a colouring search. Each target contains a
pentagonal cycle with one attached leaf. Vertex colour-conservation
equations force the cycle's partial potentials to meet all four elements
of the colour group. Whatever nonzero initial edge colour is chosen, one
cycle edge would have colour zero. Every target remains simple,
bridgeless and spherical and reconstructs the original rotation exactly;
some have a quadrilateral, which is allowed in the smaller-map class.
These are independent program checks. The original source satisfies the
internal-six and minimum-face-five tests, but contains a retained
configuration and is not a global minimum or trapped class. This stops
unconditional transfer with the common exterior fixed. It does not refute
relocation that recolours that exterior or uses the full minimality
hypotheses. Run `python3 tools/fourcolor/classical/check_p2_overlap_transfer.py --check`.

The [six-cut leaf theorem](../../../lean/mettapedia/Mettapedia/GraphTheory/FourColor/CyclicSixCutLeaf.lean)
proves that deleting an induced leaf decreases a cubic shore's boundary by
one and preserves every contained cycle. At a cyclic six-edge cut with
complement size at least seven, Birkhoff forces the shore to be a five-cycle
with one attached leaf. Its six-root audit uses no reference configuration
certificate or complete theorem. The reference sewing is an actual consumer;
the hypotheses of this cut theorem are not supplied by escape alone.

The [structural-input replay](check_p2_structural_inputs.py) checks two
previous obstruction sources against the new restrictions. They satisfy
the geometric internal-six tests but contain nine and seven retained
configurations respectively. Thus they do not refute an implication that
assumes all 62 exclusions. Complete adjacency, interior degrees, cyclic
orders and inner facial triangles are checked by the existing program
mirror, whose equality to the Lean decoder is not proved here. All 62
cores require a degree-six vertex, so their absence alone gives no
restriction on a hexagon-free source. These are program checks recorded
in the [receipt](p2-structural-inputs-measurements.json), not new Lean
occurrence theorems. Run `python3 tools/fourcolor/classical/check_p2_structural_inputs.py --check`.

One [explicit structural countermodel](p2-hexagon-free-junction-input.json)
also passes those internal-six checks. Its 140-vertex cubic source has 52
pentagons and 20 octagons, no hexagons and no retained configuration. One
literal proper field has an actual cross-pair component escaping a marked
facial side; their connected cyclic junction has 20 vertices, a twelve-edge
boundary and no induced leaf. The same replay reconstructs the field from
its vertex-four witness and verifies both component maximality and the
switch. Thus the structural restrictions and an actual escaping junction
do not imply a six-edge boundary. No least-obstruction, canonical L0 lock
packet or permanently trapped class is asserted. This rejects the stated
structural shortcut, not P2 or progress from whole-class minimality.

The [relocation geometry replay](check_p2_relocation_geometry.py) tests
whether an overlapping disk supplies another adjacent-pentagon site.
It uses only preserved graphs and fields, with no class or history search.
For every connected overlap it checks the actual facial boundary and
Euler identity `curvature = 6 - n2 + n3`. In the three canonical escape
profiles, the overlaps are individual pentagons or hexagons. Every such
face is mapped back to the unchanged original face; none contains a P2
site. The boundary contribution can exhaust the Euler contribution.

On the internal-six, no-hexagon/no-62 source, the smaller side of the
fixed marked cycle has four pentagons and one octagon, with curvature two.
Its overlaps with either side of the escaping cycle are single faces.
One actual P2 site straddles the exchange boundary rather than lying in
an individual overlap. Its complete cyclic reading, six ordered ports,
strict 140-to-136 reduction and inverse surgery are checked. Compatible
colour transport and a smaller marked witness are not supplied. This
rejects the inference of a site *inside one overlap* from the stated
structural restrictions; it does not test the global-minimum implication.
The source is colourable and has another already-reducible family patch.

Run `python3 tools/fourcolor/classical/check_p2_relocation_geometry.py --check`.
The [receipt](p2-relocation-geometry-measurements.json) retains the exact
boundary terms and hypothesis scope. The existing
`L0EndPortRigidity.proper_rechoice_not_ready` also prevents filling the
old rim while preserving its four canonical middle colours. A successful
move to another site therefore still needs compatible seam recolouring
and strict descent; changing the root alone supplies neither. P2 remains
open, and the 62-certificate endpoint remains conditional.

The [defect relocation](../../../lean/mettapedia/Mettapedia/GraphTheory/FourColor/P2DefectRelocation.lean)
now gives one concrete transport through two disjoint actual P2 sites in
the preserved nonmonotone source. The second site's two pentagons lie
inside the old marked region and have a seven-edge arc on its boundary.
Removing both cores exposes twelve ordered contacts on one shared
46-vertex exterior. Three switches use its current maximal red/blue,
blue/purple and red/purple components. Their colour-group transfers cancel;
the intermediate nonzero transfer at each hole prevents premature filling.
The final common field fills the old rim and the new four-vertex path.

`P2DefectRelocation.actual_relocation` supplies the three-step history,
compatible local witnesses and a proper complete target incidence map.
Reversing the target path and applying one global palette permutation
gives its canonical second word. Its twenty-two-root audit finds only standard
axioms and excludes original repair certificates and complete Four Colour.
The kernel also checks the vertex bijection and every reconstructed
incidence against the formal rim and path definitions. The new proof checks
in about 46 seconds and the audit in five seconds. Replaying the witness
uses its three specified current components without a discovery search.

Run `python3 tools/fourcolor/classical/check_p2_defect_relocation.py --check`.
The [receipt](p2-defect-relocation-measurements.json) independently checks
the complete cyclic recognition, inverse surgery, all shared observations
and both face projections to the same original graph. The new map has 58
vertices compared with the original 62, and the canonical marked area drops
from eight faces to six. This decrease is a program check; the new region
is not contained in the old one. No colouring-class or history search is
run by the replay, and no new graph input or exterior field table is added.

This is a checked example of actual relocation. The source is colourable
and contains retained configurations, and the starting field is not a
global minimum or trapped witness. Uniform supply of the second site and
the three routes, and a general strict-descent law, remain open. No new
unconditional coverage or certificate saving is credited.

The [cross-hole selector](../../../lean/mettapedia/Mettapedia/GraphTheory/FourColor/P2CrossHoleExchange.lean)
extends the last exchange to arbitrary finite cubic twelve-port tangles
with the same intermediate boundary word. The two old active contacts have
distinct partners. If they meet the new hole, selecting between them avoids
its terminal contact and fills the old rim. The new site is then in the
checked finishing domain or has a canonical path word under one of two
explicit port readings. Otherwise their old-to-old pairing is retained as
an unresolved branch. The proof switches one whole current component and
keeps the shared final field; it does not select independent marginals.

The [native consumer](../../../lean/mettapedia/Mettapedia/GraphTheory/FourColor/P2CrossHoleNative.lean)
checks all 75 common edges, their incidences, the current proper field and
the actual crossing. Its fifteen-root audit checks 10,920 declarations,
with standard axioms and no original repair certificate or complete Four
Colour dependency. The uniform theorem checks in about four seconds, the
native representation in fifteen seconds and its audit in five seconds.
The [replay](check_p2_cross_hole_exchange.py) checks the same source and final
field without a colouring-class search. Geometric supply of the second
site and intermediate word, admission of the alternative reflected reading,
and universal strict descent are still unproved. No coverage saving is
credited by this transport law.

The [supply diagnostic](check_p2_relocation_supply.py) separates parity
from successful selection. After the specified first exchange, five ports
on each hole are blue/purple-active. This forces some crossing. One actual
second crossing, rooted at old port one, leaves all red/purple components
within individual holes. Every union of those components preserves the
nonzero flux at each hole. Its actual original-map separator has eleven
blue edges and two connected cyclic shores, so five-cut triviality does
not exclude it. Another second choice on the same source succeeds.
The source is internally six-connected and has minimum face length five,
but contains retained configurations and is not a global minimum. This
refutes the weaker arbitrary-second-choice rule, not the uniform selector,
minimum-constrained selection or weak P2. The parity-only supplier is stopped.

The same [receipt](p2-relocation-supply-measurements.json) retains the
nonlocal term in the rank comparison. On the common original face indexing,
`target = source - 2 + added - removed_other_than_target_pair`.
The successful example removes seven faces and adds five; after separating
the two deleted pentagons, the remaining terms cancel. No general bound
on those terms is proved. Zero flux alone also loses extension information:
the original and successfully relocated fields have equal zero fluxes,
but only the latter fills the old rim. The complete joint word and field
remain necessary observations.

The [rank and normalization replay](check_p2_transport_rank.py) tests this
term on an adversarial enlargement of the same source. One annulus and its
reflected colour witness preserve all boundary colours and all three
matchings at each of the four recorded stages. The two actual sites remain
disjoint, the second pair stays inside the old marked region with its
seven-edge ear, and the same three current switches reconstruct a proper
target. Nevertheless, marked area changes from `8 -> 12`, compared with
`8 -> 6` before enlargement. The nonlocal term is six instead of zero.

This is an obstruction to assuming immediate descent, and also a successful
test of retaining the actual closed components. One further output
component fixes both local boundary words and restores strict descent:
the six-edge facial component gives `8 -> 7`, while the eight-edge
component gives `8 -> 4`. Both use the same complete shared field and
retain the old rim and new path witnesses. Switching the available closed
components before the transport gives target areas 12, 13, 16 and 18;
their timing matters. Boundary matchings alone omit these internal choices.

The stronger claim that this closed output phase works from an arbitrary
source also fails. Starting with each of the four saved boundary-free
red/blue source choices, the best target areas after every closed
red/purple output union are 4, 11, 16 and 11. The area-16 field has no
closed red/purple component in the common exterior. All four sources
nevertheless have the three global mates required of a canonical trapped
input, so those initial matching constraints alone do not select a useful
area-normalization history.

Crucially, all four transported outputs have an **existing finishing
exit**. The replay switches the actual red/purple component at new port
zero, reads the resulting blue/purple matching, and follows the already
proved `L0RimCoclosure.physical_pattern_repair` plan. It reconstructs and
checks a complete proper colouring of the original 86-vertex map in every
case. This refutes neither `finish OR shrink` nor a descent theorem whose
output must remain permanently locked. No longer-schedule or colouring
class search is used. General supply from a minimal counterexample remains
unproved.

The [receipt](p2-transport-rank-measurements.json) checks native rotations,
both literal reductions, original internal-six connectivity, minimum face
length five, actual escaping-cycle geometry, full proper fields, face
projection and patch Euler identities. The replay uses an explicit
colour formula and prescribed current components, without repeating its
discovery search. These are independent program checks, not new Lean
theorems. The 86-vertex source contains retained configuration 3, and the
area-eight input is not globally least because the checked output has area
four. No trapped class or universal normalization supplier is asserted.
The weak P2 law and its 62-certificate endpoint remain conditional.
Run `python3 tools/fourcolor/classical/check_p2_transport_rank.py --check`.

Known Kempe connectivity results do not supply the missing selection law.
[Feghali's theorem](https://arxiv.org/html/2101.04065v3)
requires a 4-critical planar graph; a proper four-colouring of the smaller
map does not establish that hypothesis. The assertion that Kempe locking
requires a Birkhoff diamond is explicitly a conjecture in
[Tilley's account](https://arxiv.org/pdf/1809.02807v2), rather than an available
classification theorem. Neither supplies a proved P2 bridge.

The [exchange-progress consumers](../../../lean/mettapedia/Mettapedia/GraphTheory/FourColor/L0ExchangeProgress.lean)
separate two requirements. First, arbitrary proper interior recolouring
cannot finish while all four middle ports keep their canonical colours:
cut parity leaves just the two canonical endpoint assignments. Second,
if an exchange changes an actual mate away from its locked pattern, one
further actual component switch reaches Ready. The existing finishing
theorem then reconstructs a compatible literal rim, preserving the whole
preparatory history. An actual canonical-witness consumer is included.

The saved exchange whose marked area grows from eight faces to twenty
has such a continuation. Its new red/blue component connects ports four
and five. Switching that component yields a literal rim colouring. Lean
checks the complete three-component history, maximality of the final
component and the shared rim witness; the program replay also verifies
the native larger map at every vertex. The area change and native geometry
remain program checks. No new graph or exterior field table is added.

Run `lake build Mettapedia.GraphTheory.FourColor.L0ExchangeProgressAudit`
and `python3 tools/fourcolor/classical/check_p2_exchange_progress.py --check`.
The [receipt](p2-exchange-progress-measurements.json) records fourteen audited
roots with no original configuration certificate or complete theorem.
An unlocked actual mate or a strictly smaller genuine witness would
suffice for progress. These consumers settle the unlocked case of that
criterion. The general finish-or-strict-descent implication remains open,
including the possibility of longer successful preparations. Neither the
existence of a useful exchange nor P2 is supplied; no unconditional
catalogue or kernel-time saving is credited.

The [alternating-end repair](../../../lean/mettapedia/Mettapedia/GraphTheory/FourColor/L0EvenEndRepair.lean)
is uniform over an unbounded family. An end cycle of length `2k+2` in the
smaller piece becomes a face of length `2k+3` beside the two pentagons.
The interface has `2k+5` ports and retains the joint word
`purple, purple, blue, red, purple, …, purple`. The actual red/purple
mate of port three cuts off a whole interval of complete components.
Switching that interval admits one of two fixed rim colourings and an
alternating path of arbitrary length. Exact gluing reconstructs the
whole larger piece. Both canonical smaller witnesses are constructed,
and the literal vertex difference is four.

This is a repair for that particular joint word, rather than for every
colouring of the smaller piece. Its width grows with the end face. The
[quadrilateral instance](../../../lean/mettapedia/Mettapedia/GraphTheory/FourColor/L0QuadrilateralEndGeometry.lean)
has a further actual-map bridge: a reduced end of length four becomes an
original pentagon. Its facial period and internal-six geometry force
eleven distinct vertices, rule out every extra internal edge, and supply
the exact seven-port open-tangle occurrence with its cyclic rotation.
The bridge does not assume an embedding or independently chosen ports.
Connectedness and spherical Euler data determine the exterior boundary
order; no additional connectivity of the smaller map is assumed. The
[reference consumer](../../../lean/fourcolor-classical/MettapediaFourColor/ReferenceP2EvenEnd.lean)
supplies this order and the complete occurrence in the actual original
minimal counterexample, using no original configuration repair.
If the marked region consists of this quadrilateral alone, its red/blue
boundary forces purple on all three third edges. The
[exact field restriction](../../../lean/mettapedia/Mettapedia/GraphTheory/FourColor/L0QuadrilateralEndField.lean)
then supplies the entire seven-port word from the same source colouring.
Planarity supplies the actual component matching, and the
[reconstruction theorem](../../../lean/mettapedia/Mettapedia/GraphTheory/FourColor/L0QuadrilateralEndFinish.lean)
sews a complete colouring of the original larger map. The reference
consumer excludes this single-face quadrilateral branch in the actual
minimal counterexample, with no favourable colouring input or original
repair certificate. This does not force a general minimum to be a single
quadrilateral. Longer single-face ends still need their actual attachment
geometry; larger marked regions and general finish-or-strict-descent
remain open.

Run `lake build Mettapedia.GraphTheory.FourColor.L0EvenEndRepairAudit`
and `python3 tools/fourcolor/classical/check_p2_even_end_repair.py --check`.
The fifty-five-root audit excludes original configuration certificates,
complete Four Colour and bulk repair data. The
[bounded receipt](p2-even-end-repair-measurements.json) independently checks
seven literal patch pairs and all 2,054 noncrossing matchings at those
widths. The unbounded assertion comes from the symbolic Lean proof.
No exterior census, coverage removal or whole-proof speedup is credited.

The [wire-aware extension](../../../lean/mettapedia/Mettapedia/GraphTheory/FourColor/L0WiredEvenEndRepair.lean)
allows arbitrary finite sets of actual edges joining two patch ports.
[Wire closure](../../../lean/mettapedia/Mettapedia/GraphTheory/FourColor/PortTangleWireClosure.lean)
promotes both half-edges to one internal edge, with no added vertices.
Its exact colouring equivalence retains their common colour. The full
matching combines current exterior components and the wire pairs. A
closed interval selects complete components and either both wire ends or
neither. Both canonical smaller colourings and a complete wire-closed
larger colouring are proved uniformly. The reference quadrilateral
consumer now uses the empty-wire instance of this shared argument.

Joint noncrossing is essential. A
[five-port countermodel](../../../lean/mettapedia/Mettapedia/GraphTheory/FourColor/JointWireMatchingObstruction.lean)
has individually noncrossing exterior and wire matchings whose union
crosses, even with disjoint active domains and the retained word's wire
equality. This refutes that representation shortcut; it is not a trapped
physical class. The
[partial facial-return law](../../../lean/mettapedia/Mettapedia/GraphTheory/FourColor/PartialOpenFaceReturn.lean)
and [trail separation lemma](../../../lean/mettapedia/Mettapedia/GraphTheory/FourColor/PortFaceReturnSeparation.lean)
remove the assumption that every recorded port leaves a vertex shore.

[Partial occurrences](../../../lean/mettapedia/Mettapedia/GraphTheory/FourColor/PartialOpenTangleOccurrence.lean)
now retain all actual vertex stars, rotations and known internal reversals.
Ambient reversal recovers the missing wire involution and the exact exposed
ports. The [joint route theorem](../../../lean/mettapedia/Mettapedia/GraphTheory/FourColor/PartialPortKempeRoutes.lean)
derives noncrossing of the combined matching. Each wire supplies its actual
edge, and each exterior pair supplies a path in its current Kempe component.
Distinct pairs have disjoint routes. Connecting one route through the
recorded patch gives a separating trail, which excludes an interleaved
second route by its actual face labels. No noncrossing premise or exterior
connectivity is assumed. The existing actual quadrilateral consumer now
uses this shared geometry; its audit excludes the previous exposed-shore
noncrossing proof.

Extracting such a complete partial occurrence from every longer minimum
end face remains open. Larger marked regions still require a finishing
exchange or a proved strict decrease; these geometric laws do not supply
that global step.

Run `python3 tools/fourcolor/classical/check_p2_wired_end_repair.py --check`.
The [wired receipt](p2-wired-end-repair-measurements.json) checks one simple,
bridgeless spherical graph pair, with 42 and 46 vertices and the same
complete starting exterior. Six actual components switch together, and
both ends of its retained wire change from purple to red. Every complete
cubic star and all ordered opposite-face returns are checked. The example
has triangles and makes no minimal-counterexample admission claim.

The [joint-state probe](check_p2_joint_cube.py) stops with a 108-state
abstract countermodel to the tested boundary axioms. The three pair actions
use the same states and exact target profiles. Every pair has commuting
involutive component switches and retained noncrossing matchings; all six
palette permutations act equivariantly. The model contains all 42 path
words which do not directly extend and no rim or finishing word. Equal
word-count fibres glue the three signed matching-cube decompositions onto
one state set, so consistent shared states alone add no exclusion principle
to those integer count identities. The program constructs and independently
checks the transitions and literal path/rim relations without storing a
state table. It does not realize an embedded exterior, shared interior
components or a trapped physical class. No P2 refutation or impossibility
of geometric composition is claimed. See the
[receipt](p2-joint-cube-measurements.json) and run
`python3 tools/fourcolor/classical/check_p2_joint_cube.py --check`.

The [small-fillings test](p2_small_fillings_probe.py) rules out a specific
shortcut: none of the 124 enumerated planar replacements has its entire
ordered boundary relation inside the rim or the checked finishing domain.
The connected cases exhaust simple hexagonal triangulated discs with zero
or one interior vertex; 26 additional disconnected or wire fillings are
listed explicitly. Independent direct Tait-star enumeration checks all
98 connected relations.

A 28-term nonnegative integral model satisfies all three signed
noncrossing count identities from
[Dvořák and Lidický, Section 2](https://arxiv.org/html/1907.04066v2#S2).
It gives positive mass to every tested replacement and zero mass to the
rim and finishing domain. Thus those identities and these smaller-filling
existence tests do not imply successful selection. No physical realization
or trapped Kempe class is asserted; a proof retaining geometry and shared
component histories remains possible. The
[receipt](p2-small-fillings-measurements.json) records exact scope and hashes.
Run `python3 tools/fourcolor/classical/p2_small_fillings_probe.py --check`.

The [native selection audit](l0-native-selection-status.json) records the
unresolved universal L0 contract separately from the completed classical
proof and its compression. Eleven named theorem bindings and four saved
obstruction replays distinguish independent source geometry, actual
class-minimum supply, compatible two-face repairs and the missing useful
exchange for larger regions. Restricted-schedule counterexamples retain
unrestricted repairs; none is a permanent physical lock.

The [universal transfer-cap receipt](charge-cap-measurements.json) records
reuse of Gonthier and Werner's existing five-unit charge theorem through
Emery's Lean port. Its semantic bridge supplies all such entries in the
54 degree-eleven hubcaps. No new inclusion test or configuration certificate
is needed. Recursive member checks fall from 509 to 234, raising the total
shared charge-check saving from 344 to 619. Fresh presentation replay falls
from 121.59 to 86.84 frontend seconds; compiled artifacts fall from 2,267,200
to 2,001,040 bytes. These measurements cover that presentation and its audit,
not the whole reference proof. All three complete endpoints consume it.
The [matched cost generator](generate_charge_cap_costs.py) emits the same
275 semantic conclusions for independent-check and shared-cap controls.
Native L0 successful-choice selection remains open.

The [shared run receipt](sector7-run-measurements.json) records one
degree-seven fourth-spoke bound for `5,5,5,>=7,>=7,6,6` with unrestricted
hats. The same semantic law supplies the existing region and eight leaves
in two sibling branches of the complete proof. All three endpoints lose
those eight original recursive member checks, with nine part-inclusion
checks retained. That step brought the shared charge-check saving to 344; all
633 configurations, 629 original configuration certificates and 32 rules
remain. For the same nine semantic conclusions, three paired controls
measure 3.8 to 2.4 seconds, while compiled size grows from 43,144 to 75,032
bytes. Fresh endpoint replay also grows; no overall runtime or size saving
is credited. The [cost-source generator](generate_sector7_run_costs.py)
reproduces both checked control bodies without new colouring data.

The [far-placement replay](l0-far-pair-replay.json) checks a direct
repair on the preserved native 40/44 graph. Its one actual outside
red/purple matching selects a local eight-edge red/blue component,
followed by a current twenty-edge red/purple component. Every outside
dart survives the first move unchanged; the second uses the original
matching and produces a literal larger-rim colouring.
`L0FarPairNativeRepair.marked_pair_rim_repair` proves the uniform
law with arbitrary finite outside size. It derives source separation and
all nine exposed contacts from the actual source field, spherical cubic
geometry and cyclic five-edge-connectivity. One shared face potential
leaves three possible return pairs; literal facial incidence excludes
each. Fourteen matching plans are kernel checked. The 32-root audit
excludes class-count cancellation, minimal-counterexample assumptions and
complete Four Colour results. Universal marked-source supply remains open.
The program example's native admission remains separate from the general
Lean theorem.
Replay: `python3 tools/fourcolor/classical/check_l0_far_pair_repair.py --check`.

The [minimum-supply receipt](l0-minimum-end-faces-measurements.json)
records a necessary shape derived for every hypothetically blocked native
class. Its actual whole-class minimum contains the original end pentagon
and another pentagon in the same facial side. A two-face side gives an
actual shared dart and adjacent pentagons; otherwise at least three faces
remain. The proof uses the same marked partner and exact face returns.
Literal signed incidence counting proves parity without a colouring
table. The [path-alignment receipt](l0-minimum-path-alignment-measurements.json)
now records all three possible shared-edge positions and the literal
original path and six ordered ports in the corresponding repair traces.
The same complete source colouring is transported. The
[two-face repair receipt](l0-two-face-minimum-measurements.json) records the
completed history bridge: all three source positions consume existing
native repairs, with the same actual component, full starting field,
complementary shore and ordered ports. Euler supplies the size guard.
In the admitted native source domain, permanent avoidance now forces
a minimum with at least three faces and two distinct pentagons. The 33-root
audit excludes complete Four Colour and large legacy tables. The newer
[native cyclic-five receipt](l0-native-cyclic-five-measurements.json) records
the geometric derivation that removes the extra connectivity premise from
these same two-face consumers. A larger-region exchange remains open.
No catalogue or dependency credit is claimed.

The [native small-cut receipt](l0-native-cyclic-cut-measurements.json)
records direct cyclic-three supply from native three-vertex connectivity.
A hypothetical small cyclic cut supplies an actual minimum of size three
or four with connected shores and distinct endpoints. Strict vertex
toggling proves the matching condition while retaining both cycle
witnesses. No noncolourable-minimality premise or colouring table is used.
The newer native cyclic-five theorem excludes the remaining sizes using
the source faces; this earlier receipt records the cyclic-three rung.

The [cut face-budget receipt](l0-cyclic-cut-face-budget-measurements.json)
records exact counting on that actual native minimum. A width-k connected
cut touches k faces, each crossed twice. Total perimeter plus the number
of touched pentagons is 6k; after subtracting two per face, the corresponding
sum plus that pentagon count is 4k. The native source supplies all
observations. The native cyclic-five receipt records their subsequent use
in an actual inward cyclic cut and finite descent.

The [minimum-shore receipt](l0-native-cyclic-shore-measurements.json)
records bridge-free actual shores for the same native minimum. The uniform
argument counts actual cycles and disjoint original ports, and applies to
both remaining cut cardinalities. Every internal edge retains an alternate
endpoint path after its own deletion. This supplies geometry needed for
boundary-cycle extraction. That theorem alone supplies no boundary
cycle, inward cut or successful L0 exchange.

The [subcubic boundary receipt](subcubic-shore-boundary-measurements.json)
records the shared degree-at-most-three facial-cycle law. The
[native induced-shore receipt](l0-native-minimum-face-cycles-measurements.json)
now discharges its carrier and bridge-free premises on both minimum
shores. Explicit vertex/dart equivalences retain original labels, reversal
and first-return rotation. The source supplies nonempty cycles and all
consumed geometry, returning exact canonical facial cycles on its induced
graphs. The [all-port boundary receipt](l0-native-minimum-port-boundary-measurements.json)
now records exact suppression of fixed stubs and independently supplied
cofaciality. Every cut-port vertex lies on one canonical simple cycle on
either side of the same minimum, with ordered darts and complete edges.
The [joint perimeter receipt](l0-native-minimum-perimeter-measurements.json)
records the direct source-dart injection for both actual boundary cycles:
their combined length is at most four times the cut width, and one is at
most twice that width. No facial-arc classification or new colouring table
is used. The subsequent [native cyclic-five receipt](l0-native-cyclic-five-measurements.json)
records original-face inheritance, an actual interior cycle, the exact
inward source cut and strict descent in width or chosen-shore size.
Its 29-root audit uses only standard axioms. All three two-face repair
positions consume this geometry without an added cyclic-five premise.
No new colouring table, catalogue removal or general L0 selection is claimed.

The [facial-forest receipt](l0-tree-region-rigidity-measurements.json)
records a uniform obstruction to an interior-only exchange. If the actual
selected-face dual is acyclic, every touched vertex lies on the marked
component. Fixing that boundary and the outside fixes the entire proper
field. Every whole current component confined to the shore must meet the
boundary, including closed components. The native consumer retains the
same source witness; no colouring table or bound on the number of faces
is used. The theorem supplies no successful exchange and does not assert
that every blocked minimum is a tree.

The [isolated-pentagon source replay](l0-isolated-pentagon-source-replay.json)
checks a native 78-to-82 L0 site in an existing isolated-pentagon fixture.
Its canonical proper smaller-path field is outside Ready, and the source
has no adjacent pentagons at any root. The source's actual facial geometry
and proper field are kernel checked in `L0IsolatedPentagonSource`; native
endpoint admission and an explicit one-current-component rim repair are
independent program checks. This rejects unconditional adjacent-pentagon
source supply, not supply under permanent blocking or unrestricted L0.
There is no graph census, class enumeration or new colouring table.
Replay: `python3 tools/fourcolor/classical/check_l0_isolated_pentagon_source.py --check`.

`L0PhaseContactSynchronizationObstruction` rules out treating arbitrary
phase-labelled contacts as simultaneous choices. In the existing native
58-vertex source, two closed contacts are individually reached before and
after the marked red/blue switch. They share a non-purple edge but choose
different incident edges elsewhere. A uniform fork lemma proves that no
proper common field retaining the purple edges makes both supports
bichromatic. The component certificates and this incompatibility are
kernel checked; native rotations and ordered ports are independently
replayed by `check_l0_phase_contact_synchronization.py`. The two contacts
form a return, not a shortest required contact path. Alternative contacts
and sequential exchanges remain possible, including the existing literal
rim repair. No L0 refutation or native-selection credit follows.

`L0ClosedPhaseExchangeCuts.boundary_paths_contact_connected` proves a
stronger necessary interaction than one off-chain meeting. Any vertex cut
saturated under red/blue reachability that separates the two boundary
paths can be switched without selecting the other boundary path.
Permanent avoidance forces the complete canonical boundary packet after
that phase; parity then supplies a closed cross-pair component across the
cut in one of the two actual fields. These components across canonical
red/blue phases therefore connect the two boundary paths in their joint
incidence relation. `trapped_class_supplies_minimum_contacts` independently
supplies the connection at the same whole-class minimum. Every phase
retains its complete colouring and reconstructs that same marked shore.
The incidence connection is not a compatible finishing history: joining
contacts observed in different complete fields still needs a proved
exchange argument. No native selection or compression credit is claimed.

`L0EssentialClosedComponent.source_exchange_supplies_essential` strengthens
the component supplied by canonical parity. Closed components wholly on
the marked exterior chain cancel after interchanging the red/purple and
blue/purple labels; those wholly off it retain their labels. Consequently
the actual joint count change supplies a closed cross-pair component with
both a marked-chain vertex and a vertex off the entire chain.
`L0MinimumMarkedRegion.trapped_class_supplies_essential_escaping_exchange`
retains that vertex at the independently supplied whole-class minimum,
together with the complete reached colouring, actual source switch and
escaping facial side. The old escape theorem follows by projection.
These are uniform counting and witness-supply laws, with no colouring
table. They do not yet supply a finishing exchange, strict facial descent,
forbidden small cut or native selection subclass.

`FacialMatchingFlipLift.matching_flip_reachable` lifts every valid single
facial hexagon matching flip on a finite simple spherical cubic map to the
exact supplied second proper colouring. A joint binary cancellation law
works on paired regions of arbitrary size; the six-port adapter retains
only the five noncrossing matchings and their interval geometry. Actual
outside paths supply the shared phases, and whole current components make
the preparation, face flip and final transport. The history also projects
to the cut-open exterior. This does not require an even-faced support
region, but the other two colours can change globally. Supplying a valid
flip that leads to L0 finishing remains open. The
[deterministic replay](facial-matching-flip-lift-replay.json) reuses one
existing native field: four matching-alternating face flips have proper
endpoints and complete source/exterior histories; four others acquire odd
complementary circuits and are rejected. No class census or colouring
table is added. Replay:
`python3 tools/fourcolor/classical/check_facial_matching_flip_lift.py --check`.

The [single-flip selector replay](l0-valid-flip-selection-replay.json)
tests the resulting choice obligation on the preserved native 40/44 input.
All four matching-alternating face/colour choices are considered. Three
have proper endpoints: their complementary even circuits give 20 phase
choices, or 18 distinct complete fields. The fourth has odd residual
circuits. All 18 proper endpoints are physically reached by the shared
lift; all 616 choices of a subsequent colour-pair phase miss `Ready`
(288 distinct final fields). A phase may switch any subset of current
components, including closed ones. The existing three-component rim
repair still succeeds. This is a program-checked refutation of this
single-flip selector, not of arbitrary histories or the whole-class
minimum argument. No new graph, initial field or colouring table is added.
Replay: `python3 tools/fourcolor/classical/check_l0_valid_flip_selection.py --check`.

`L0MinimumMarkedRegion.closed_phase_and_partner_at_minimum` derives an
unbounded phase condition from permanent failure: every boundary-free
red/blue component union and its actual marked partner retain the same
minimum facial shore and all three forced matching packets. Complete
fields, source readings and histories are retained; the hypotheses do not
select a favourable phase. `L0JointCycleSwitch.shared_dart_replaced`
also proves that every closed cross-pair exchange meeting the marked
component introduces a new shared dart which was previously red/blue
inactive. Removing a shared dart alone is therefore not progress. These
are uniform necessary laws, not a successful-choice or coverage theorem.
They add no colouring tables and remove no catalogue dependencies.

The [native union-confinement replay](l0-union-confinement-replay.json)
shows why the nested-region proof cannot simply use the union of two shores.
An actual closed cross-pair switch is supported in that union and preserves
all edges outside it. Its new marked component nevertheless leaves the union
along a five-edge active path. `L0UnionConfinementObstruction` checks both
actual component operations, complete source/exterior agreement and literal
ports. Native rotation replay gives areas `8, 9, 15 → 20`. A different
two-component history in the same union reaches marked area 2. This rejects
confinement for the selected exchange, not existence of a useful exchange,
whole-class minimality or unrestricted L0. Geometry and the alternative
history are program checked; the component escape is kernel proved. No new
graph or initial colouring data are added. Replay:
`python3 tools/fourcolor/classical/check_l0_union_confinement.py --check`.

The [seven-hexagon replay](hexagonal-patch-boundary-replay.json) rejects
boundary-fixed mixing even in a connected bipartite hexagonal plane patch.
Two proper edge colourings agree on all twelve ordered cofacial ports,
but every bichromatic component of the initial colouring reaches a port.
Any Kempe history keeping all port colours fixed at every step is therefore
stationary. `HexagonalPatchBoundaryObstruction` proves this for arbitrary
history length. `HexagonalPatchBoundaryGeometry` checks the same incidence,
connected spherical rotation, seven simple hexagonal inner faces,
bipartition and actual outer port order. This synthetic open patch is not
a native L0 exterior. The result rejects a relative-mixing proof bridge,
not unrestricted exterior repair or the classwise minimum argument. Replay
uses no solver or history search:
`python3 tools/fourcolor/classical/check_hexagonal_patch_boundary_obstruction.py --check`.

`FacialMatchingPreparation.even_region_exterior_matching_flip` proves a
uniform preparation and face exchange on an explicit even-faced region.
Its boundary is a whole component of two colours, and three alternating
edges of the selected hexagon have the third colour. Spherical geometry
supplies the compatible shared component choices. The resulting actual
exterior history fixes every edge outside the region and retains the same
complete source witnesses. This holds without a region-size or chain-length
bound. In a fullerene, the region must contain only hexagons; zero final
discharging charge does not establish that premise. Occurrence supply,
strict marked-side progress and L0 selection remain open.

The [facial matching replay](facial-matching-preparation-replay.json) uses
the existing 58-vertex source to show why the odd-face alternative matters.
A single facial matching flip remains a perfect matching, but its complement
has circuits of lengths 25, 9 and 24. `FacialMatchingOddCycleObstruction`
kernel-checks one matching edge per source vertex and proves that no proper
source field realizes it. The solver-free replay also extracts an odd
support cycle with a connected three-face shore containing one pentagon.
The native rotations and facial geometry are program checked. This
obstructs that matching change, not unrestricted exterior L0 repair.
Both odd circuits lie wholly in the exterior.
`FacialMatchingExteriorObstruction` proves that no proper exterior field
realizes the isolated flip, without requiring a smaller-path completion.
Performing the face change requires passive-colour additions on both
disjoint circuits. The three component lists in the
[compensating history](facial-matching-compensation-history.json) give an
actual exterior control making those additional changes. Its endpoint is
outside both the path relation and Ready. The history is program replayed,
not kernel certified; the two universal endpoint obstructions are kernel
proved. No new native graph input or colouring table is added. Replay:
`python3 tools/fourcolor/classical/check_facial_matching_preparation.py --check`.

The [source-parity return replay](l0-source-parity-return-replay.json)
rejects a proposed invariant for unrestricted excursions. One native
58/62-vertex L0 occurrence has a seven-component exterior history avoiding
Ready at all eight fields. Both endpoints admit the smaller path on the
same literal source incidence, but their three circuit counts are
`(2,1,3)` and `(3,2,2)`: totals six and seven. Each whole current component,
the source circuit partitions and shared exterior readings are kernel
checked in `L0SourceParityReturnObstruction`. A separate two-switch history
from that same input reconstructs the literal rim. The independent replay
checks the native rotations and ordered six-sector attachment; that geometry
is program evidence, not part of the kernel-certified fixture. No colouring
or history search is needed for replay. This rejects endpoint-only source
parity control; it does not refute a permanently blocked class or L0.
Replay: `python3 tools/fourcolor/classical/check_l0_source_parity_return.py --check`.

The [native L0 shore geometry](l0-native-shore-geometry-measurements.json)
now derives two previously explicit guards: the exterior is connected and
its six ordered ports have reversed cyclic first return. The kernel proof
uses actual source vertex deletion, spherical sewing and literal face
perimeters. A disconnected shore would increase one old face by two,
contradicting native pentagonal/hexagonal endpoints. The existing strict
geometric reduction consumes the result. Successful Kempe-class selection
remains open; no catalogue reduction is credited. The source replay reuses
the preserved 40/44 occurrence, without additional graph or colouring data:
`python3 tools/fourcolor/classical/check_l0_native_shore_geometry.py --check`.

The [two-phase selection replay](l0-two-phase-selection-measurements.json)
rejects a bounded native selector. One proper path input misses the exact
87-word finishing domain after all 352 choices of two successive colour-pair
phases. Each phase admits every subset of the actual current components,
including closed ones. Within a fixed pair the component partition is
unchanged, so the check also covers repeated switches in each of two pair
blocks. Intermediate fields may leave the smaller-path relation.

Another complete field on the same native 40/44 exterior has exactly the
same six-port word and a literal two-component repair. At its second step,
selecting one component of a face-region boundary succeeds, while switching
the whole region boundary misses the finishing domain. Complete intermediate
fields and joint component choices are essential. The replay verifies both
smaller-map colourings and the literal larger colouring without enumerating
the complete exterior colouring space. These are program results, not an arbitrary-
length obstruction or a new kernel theorem. The unrestricted contract remains
open. Replay: `python3 tools/fourcolor/classical/check_l0_two_phase_selection.py --check`.

The [sector interpretation receipt](l0-sector-source-measurements.json)
records exact symbolic face-colour semantics for both literal L0 pieces.
Every proper smaller path supplies the same ordered six-sector potential.
Each face colour occurs at most twice. On such a path input, literal rim
extension is exactly `b0 = b4`, `b1 = b3`, `b2 != b5` jointly. The kernel
constructs the corresponding edge colourings; no boundary-word table is used.

The independent replay checks the marked dual disc of the preserved native
40/44 source. Its boundary degrees differ from the pole-deleted two-ring disc
in [Florek's Theorem 3.1](https://arxiv.org/abs/2511.00485v1). It also retains
an induced subgraph of minimum degree four and a branched current face-colour
component. Three equal boundary corners, required by Lemma 3.1(2), cannot
occur on any path input. These facts exclude a direct literature transfer;
they do not exclude generalized full-chain arguments or unrestricted repair.
The geometry is program checked; classwise successful-choice supply is open.
Replay: `python3 tools/fourcolor/classical/check_l0_sector_source.py --check`.

The [facial-history receipt](l0-facial-history-obstruction-measurements.json)
records a literal native path input with no nontrivial current component
contained in any single cut-open face, including the hole. Lean excludes
facial histories of every finite length and verifies two unrestricted
component switches through one shared field and literal rim colours.
The independent source replay checks all face boundaries, endpoint rotations,
full colourings and palette variants. Those geometry checks remain program
evidence. This rejects facial-only selection, not unrestricted L0 repair.
Replay: `python3 tools/fourcolor/classical/check_l0_facial_history_obstruction.py --check`.

The [rim co-closure receipt](l0-rim-coclosure-measurements.json) records
physical finishing from two additional ordered six-port patterns. Five
noncrossing mates give explicit component unions and literal rim colours.
Spherical shore geometry derives the actual matching; an arbitrary earlier
history composes through the same complete intermediate field. The kernel
proves this reconstruction and that the added patterns cannot extend through
the old path. The independent replay identifies the finishing domain with
the 87-word rim co-closure: 75 direct words and 12 additional pattern words.
Supplying that domain in every admitted path class remains open. Replay:
`python3 tools/fourcolor/classical/check_l0_rim_coclosure.py --check`.

The [passive-cut receipt](kempe-passive-cut-measurements.json) records a
uniform geometric phase law and a literal hexagonal preparation. If every
edge carrying either active colour stays on one side of a vertex region,
transposing those colours inside the region is proper and has a physical
component history. Protected edges outside the region are fixed throughout
that history. Ordered cubic orientations reverse exactly inside the region,
so the defect change is `cut size - 2 * old cut defects`. A strict defect
majority therefore contradicts absolute class minimality.

The actual first hexagon supplies this passive geometry for every proper
field alternating around that face. For one proper path input, its closed
hexagon switch and a subsequent actual open component reconstruct the rim,
with costs `22 → 24 → 27`. The kernel proves both switches, the uniform phase
interpretation and compatible reconstruction. The source replay separately
checks native endpoint geometry and that this input is a global minimum.
Successful region selection in every admitted exterior remains open;
no catalogue dependency or kernel saving is credited. Replay:
`python3 tools/fourcolor/classical/check_l0_facial_preparation.py --check`.

The [defect-monotone obstruction](l0-monotone-trap-replay.json) separates
local score improvement from eventual L0 repair. Three complete fields and
their palette permutations form an eighteen-field invariant. None admits the
rim; every current component-union phase that does not increase total
defects stays in the invariant. The shore tie-break is unrestricted.
The replay checks all 624 phases, including closed components, and both
literal three-connected fullerene endpoints. It uses no complete colouring
enumeration.

`L0DefectMonotoneTrap.no_total_nonincreasing_history_repair` proves the corresponding
incidence obstruction for physical component histories of arbitrary length.
The same supplied path field has a kernel-checked unrestricted two-switch
history and literal rim completion, with defect counts `23 → 26 → 28`.
The kernel checks the complete chains, incidence fields and invariant;
endpoint planarity and fullerene admissibility are program checked.
This refutes that monotone repair policy, not global L0 repair or a selector
using absolute class minima. No catalogue dependency is removed. Replay:
`python3 tools/fourcolor/classical/check_l0_monotone_trap.py --check`.

The [joint facial-balance receipt](kempe-defect-face-balance-measurements.json)
records a small uniform Lean counting law. A properly coloured pentagonal
face has three non-singular edges; a hexagonal face has zero, two, four or
six. Exact face-incidence counting retains every dual edge identity.
The literal consumer proves, for every proper field on the existing
six-port exterior, that its ten bounded pentagons force at least five
more defect edges than active bounded faces, or four more than all active
faces. These counts violate the edge budget of a nonempty joint forest.
The complete facial cycles and their cyclic star positions are checked;
the seventeen-root dependency audit uses only standard axioms.
This formalizes small-face instances of
[Fisk's facial parity lemma, recalled by Ozeki, §6.1](https://tgt.ynu.ac.jp/ozeki/2019Ozeki.pdf).
It supplies a necessary geometric constraint, with no colouring table,
successful repair selector or catalogue reduction. Replay:
`python3 tools/fourcolor/classical/check_kempe_defect_face_balance.py --check`.

The [neutral minimum-exchange replay](l0-neutral-minimum-replay.json)
distinguishes the joint cycle count from the three separate colour networks.
On another native 40-to-44 attachment, all twelve globally minimum fields
have three monochromatic defect forests. Six have joint cycle rank seven
and six have rank eight. Selecting the smaller rank picks only blocked
fields: each complete closed-switch orbit has fifty-one fields, and all
1,508 current component-union phases miss the rim co-closure.
A neutral open switch increases the joint cycle rank from seven to eight
while keeping twenty-one defects; a second switch reconstructs the larger
map. This refutes that minimum-rank selector with independent finite
program evidence. It does not refute eventual classwise L0 repair or prove
that preferring the opposite rank always works. Replay:
`python3 tools/fourcolor/classical/check_l0_neutral_minimum.py --check`.

The [complete defect-observation receipt](kempe-defect-observation-measurements.json)
records a uniform Lean reconstruction theorem. On a connected retained
vertex graph, the complete uncoloured non-singular-edge set and one ordered
root star determine every edge colour. Equal observations propagate star
orientation; one shared edge then fixes the next proper cubic star.
The literal six-port consumer proves injectivity for all proper fields on
the existing thirty-six-vertex exterior, including its six port colours.
It reuses the complete incidence and introduces no colouring table.
Internal edge identities and cyclic stars remain part of the representation;
the observation grows with the exterior. This supplies faithful colouring
information for geometric arguments, not bounded width, a successful
class selector or a catalogue reduction.

The [Hamiltonian selector replay](l0-hamiltonian-replay.json) gives a native
46-to-50 fullerene pair whose smaller colouring has three Hamiltonian
colour-pair factors. The cut-open input has no closed Kempe component;
all twelve current component-union phases miss the 87-word rim co-closure.
Its six palette variants are closed under phases whose output still extends
the smaller path, and none admits a final rim phase. Thus keeping that path
colourable until the final repair is insufficient even with arbitrarily
many such phases. A two-switch repair changes ports `3,5`, then `0,2`,
passing through a field extending neither patch. Complete rotations,
fullerene guards and both literal colourings are checked without enumerating
the exterior colouring space. This is program evidence, not a Lean theorem.
The input has a defect-decreasing switch, so it does not refute the candidate
about some globally minimum orbit. Eventual L0 repair remains open; no
catalogue dependency is removed. Replay:
`python3 tools/fourcolor/classical/check_l0_hamiltonian.py --check`.

The [Kempe defect cut-law receipt](kempe-defect-cut-law-measurements.json)
records a uniform Lean identity for actual current component switches:
the change in non-singular internal edges equals the touched-vertex cut size
minus twice the defects already on that cut. Ordered cubic stars and the
complete colouring determine these quantities. A literal native incidence
consumer retains an open switch followed by a closed switch, with costs
`27 → 28 → 26`; both steps use the same uniform law. The source replay checks
every incidence, cyclic star and the proper smaller-map input against the
existing 40-to-44 fullerene fixture. Geometry is program checked; the kernel
theorems assert the incidence history and its cut accounting. This reuses the
local accounting behind Fisk's circuit argument, described in
[Ozeki, §6.1](https://tgt.ynu.ac.jp/ozeki/2019Ozeki.pdf).
It supplies no favourable cut or successful general L0 selection, and removes
no catalogue dependency. Replay:
`python3 tools/fourcolor/classical/check_kempe_defect_cut_law.py --check`.

The [minimum-defect replay](l0-defect-selector-replay.json) rejects a proposed
geometric selector on a native 40-to-44-vertex fullerene pair. All six
globally minimum exterior fields admit the smaller path, but all 192 current
colour-pair component-union phases stay outside the rim's abstract co-closure.
Their coloured defect duals are forests and have no crossings inside the
retained hexagons. A literal two-switch repair still reconstructs the larger
map, increasing the non-singular-edge count `22 → 23 → 26`.
Thus this normal form does not supply successful selection. Universal eventual
L0 repair remains open. The experiment is motivated by Fisk's canonical-colouring
argument, presented in [Ozeki, §6.1](https://tgt.ynu.ac.jp/ozeki/2019Ozeki.pdf);
it does not refute that argument or assert its even-map hypotheses here.
The replay enumerates 560 normalized fields and all six palettes, with no
stored colouring table:
`python3 tools/fourcolor/classical/check_l0_defect_selector.py --check`.
This is finite program evidence, not a kernel theorem or a catalogue reduction.
Another input on this same pair rejects unlimited closed-cycle preparation
before a colour-pair escape phase. Its complete boundary-fixed orbit has
sixteen fields and five joint port-connectivity profiles; all 376 current
component-union phases still miss the rim co-closure. A two-switch repair
changes ports `0,1`, then `2,3`. Holding the boundary fixed until a favourable
chain appears is therefore insufficient, even with arbitrary preparation.

The [three-port class transport receipt](three-port-kempe-class-transport-measurements.json)
records a uniform kernel theorem: replacing a vertex by any properly coloured
finite cubic three-port piece preserves the complete reachable exterior
fields. Every core history lifts from the supplied full colouring, coordinating
closed internal components; every inserted history projects to the core.
The literal L0 consumer reconstructs through the same terminal rim witness.
Several inserted physical classes can project to one core class without
changing its boundary choices. This reduces the repair question through
port-free three-port factors. It does not supply successful selection on
arbitrary cores, a planar embedding bridge or fullerene closure. Sixteen
audited roots use only standard axioms and no complete Four Colour endpoint.
No catalogue reduction or kernel saving is credited.

The [residual constructor replay](residual-constructor-descent-replay.json)
now closes one complete finite history on the preserved 228-vertex control:
sixteen literal B_(0,3) replacements and two B_(0,1) replacements descend to
a twenty-vertex base. All eighteen smaller maps remain connected, bridgeless,
spherical and cubic, with only pentagonal and hexagonal faces. Every source
star, port and rim chord is checked. Exterior cyclic orders and exterior edges
survive; inverse expansion recovers each original rotation. A thirty-edge
terminal colouring reconstructs through the
same intermediate fields, with six one-switch and twelve two-switch repairs.
The saved actual components replay without repeating colouring search:
`python3 tools/fourcolor/classical/check_residual_constructor_descent.py --check`.
This is one finite compatible history, not universal repair or unbounded
occurrence supply.

The [B_(0,3) geometry receipt](fullerene-b03-geometry-measurements.json)
records a separate Lean theorem for arbitrary admitted connected exteriors.
Replacing its twenty-four-vertex, five-chord rim by the twelve-vertex path
preserves the bridgeless spherical cubic class and strictly decreases size.
The pieces have equal ordered boundary returns and Euler mass. Precisely two
boundary arcs shorten by one edge; preservation of pentagonal/hexagonal face
lengths requires further guards. The small local kernel checks introduce no
colouring or strategy table. The program templates follow the L/B geometry
of [Brinkmann, Goedgebeur and McKay](https://arxiv.org/html/1207.7010v2),
following Hasheminezhad, Fleischner and McKay. Geometric generation does not
establish a colouring-repair contract. No catalogue reduction is claimed.

The branched [wire-obstruction receipt](branched-wire-obstruction-measurements.json)
records a kernel theorem for every pairing of the literal patch's eight
ports: some nonzero joint word agrees along all replacement wires but has
no extension through the twelve-vertex patch. Thus a different wire pairing
alone cannot provide a universal fixed-port repair law. A particular exterior
can exclude the failed word or permit recolouring; contextual reductions
remain possible. The proof classifies matchings through an eight-cycle of
allowed port pairs, with small shared-seed checks and no colouring table.

The [contextual repair replay](branched-contextual-repair-replay.json) checks
the specified six-vertex path replacement on all 24 recognized occurrences
in the preserved chorded control. All 4,716 labelled smaller-colouring
applications, including six palettes, reconstruct through at most two actual
exterior switches. Twelve smaller maps retain only pentagons and hexagons;
twelve have squares and require the broader induction class. The residual
control contains no occurrence of this patch. An independent noncrossing
game fails to certify 186 of the 192 proper old-path words, while the actual
exterior tests succeed. The game forgets joint correlations and is not a
physical counterexample. Tests of 398 forest and 1,287 single-cycle candidates
find no universal fixed-boundary replacement in those stated syntaxes.
These are finite program checks, not a universal contextual theorem or a
larger coverage branch. Replay with
`python3 tools/fourcolor/classical/check_branched_contextual_repair.py --check`.

The [independent source-topology receipt](refined-source-topology-measurements.json)
records full actual source geometry at every positive triangular refinement
frequency. Original coarse paths lift through the fine cells. Distinct
fine neighbours and short facial walks exclude actual edge bridges.
The sixty retained corner darts form twelve pentagonal facial fibres;
all other faces are hexagonal. Dart counting derives Euler's equation,
and the complete three-side stars give cubicity and cyclic vertex rotations.
Canonical stopped reconstruction and the common-witness two-step consumer
therefore take no source-geometry hypothesis. Nineteen audited roots use
only standard axioms and no complete Four Colour endpoint. The seven new
Lean files total 36,441 bytes; no growing colour or topology table is added.
A fixed original-cell neighbour check is independent of fine frequency.
Recursive enlarged-class recognition, universal branched or chorded repair
and general coverage remain open. No classical dependency saving or
catalogue reduction is claimed.

The [independent source-face receipt](refined-source-face-measurements.json)
records a uniform facial classification for literal triangular refinement.
Original corners retain their entire coarse facial orbit and length.
Noncorner coarse-edge points cross to the adjacent cell in three steps and
return in three more; interior points have six-step cycles. The current
template's five-step coarse periods are checked once on sixty coarse darts.
Every positive fine frequency therefore has five/six faces, without a
supplied short-face guard. Literal belt recognition, native terminal sewing
and stopped reconstruction consume this derived result. The source-topology
consumer above now derives bridgeless spherical source geometry. Contextual
branching and enlarged induction-class closure remain open. No colouring table, classical dependency saving or
catalogue reduction is claimed.

The [actual native-terminal receipt](refined-cap-terminal-measurements.json)
records a uniform joint colouring of both original caps and the literal
phase-shortened belt. Selecting the southern attachment by its original
segment reversal retains both exceptional ports. Equal exceptional colours
cross rows unchanged; unequal ones exchange at each row. The selected cap
seeds share that same row history. Actual closed sewing produces a proper
Tait colouring and reads back every retained exterior dart. The canonical
stop has one or two rows; every proper final input reconstructs the original
source. Two successive reductions share one intermediate colouring and
remove `40k` vertices. Sixteen audited roots use only standard axioms, with
no complete Four Colour endpoint or new colouring table. The subsequent
source-face consumer above supplies its short-face input. The source-topology
consumer above now derives bridgeless spherical source geometry. Branched
constructor closure and enlarged coverage remain open; no classical
dependency or catalogue entry is removed.

The [actual cap-exterior receipt](refined-cap-exterior-measurements.json)
records uniform classification and colouring of the complete belt's retained
exterior. Every original A and B belt vertex is observed by its facial
traversal; their exact count exhausts the tube embedding. Thus precisely the
two original polar caps remain. The southern panel reflection preserves
every internal cap edge. The uniform shell colourings now give an actual
exterior witness, with both ordered words read on the original ports.
The native-terminal result above now chooses their attachments and seeds
jointly to colour the shortened tube. Global source guards and branched
class closure remain open; no classical dependency or catalogue entry is removed.

The [terminal-port receipt](refined-belt-terminal-port-measurements.json)
records a uniform correspondence for the complete original refined belt.
A tube traversal lifts through the actual embedded stars to the same
facial cursor. Both retained interfaces are identified in the source:
the southern port has the derived panel offset and reversed segment.
This supplies the ordering used by the subsequent exact exterior
classification and common native terminal colouring above. Global
short-face geometry remains an input.
No classical dependency or coverage entry is removed.

The [uniform cap-colouring receipt](refined-cap-colouring-measurements.json)
records a structural Lean colouring of the original open refined pentagonal
cap at every positive frequency and every ordered attachment segment.
Each shell carries its two attachment colours together. Every original
internal edge receives the same colour at both ends, and every cubic star
has three distinct nonzero colours. The ordered outer word is red except at
two specified ports. Their relative colour follows shell parity; changing
the seed exchanges both colours together. Eleven audited roots use only
standard axioms. The three new proof and audit sources total 28,406 bytes;
there is no new colouring table. The native-terminal consumer above now
joins both caps to the actual shortened map. Deriving global source guards
and transport through branched constructors remain open. This result
removes no classical dependency.

The [cap-shell receipt](refined-cap-shell-measurements.json) records uniform
Lean geometry for the original refined north cap. Five-panel shells of
lengths `5,15,25,...` cover its `5k²` vertices exactly. Every cyclic edge,
radial edge and outer port is read from the original fine involution.
Two explicit row laws retain a common cyclic colouring: a two-colour word
crosses unchanged, while two differently coloured exceptional ports exchange
colours. Both laws are uniform in the circumference; cyclic attachment
rotation retains the same witness.

The [finite construction replay](refined-cap-shell-path-replay.json), checked
by `python3 tools/fourcolor/classical/check_refined_cap_shell_path.py --check`,
builds a recursive spanning path in each cap and colours its edges alternately.
Two exceptional ports join the cap witnesses to every intervening row.
All edge mates and cubic stars pass in 221 normalized terminal models,
covering 318,410 vertices at frequencies one through sixteen. The construction
uses no colouring search or stored witness table. Another 272 cap controls
match the uniformly proved direct shell formula to the recursive path field.
The uniform recursive-path theorem remains open. The structural shell
colouring now joins the actual Lean `phaseClosed` terminal through the
native-terminal consumer above. Global source guards and branched transport
remain open. This milestone earns no catalogue, classical dependency or
checking-time saving.

The [refined-cap palette receipt](refined-cap-palette-measurements.json)
records a uniform native colouring law and a terminal-policy obstruction.
Every coarse side palette lifts to actual fine edges and ordered boundary
segments; a fixed twenty-vertex witness colours the entire literal source
at every positive frequency. The one-row joint-support theorem rules out
joining unchanged coarse cap palettes at every phase `0 < p`, `p+1 < k`.
Changing the coarse colouring does not remove that obstruction. It does
not refute unrestricted cap repair or terminal colourability. The
[finite replay](refined-cap-palette-policy-replay.json) checks 12,240 native
fine darts and 21 restricted terminal policies, retaining joint histories.
Ten audited roots use only standard axioms. The later fine-scale joint
construction above supplies native phase-shortened terminals without the
unchanged coarse-palette policy. Source-program transport, global geometric
guards and branched preservation remain open. No classical dependency or
checking-time saving is credited.

The [refined-belt continuation receipt](refined-belt-continuation-measurements.json)
records a uniform original-dart cursor, independent literal tube supply
and reconstruction through any permitted number of shortenings. Global
source geometry remains an explicit hypothesis. The two-step consumer
derives both smaller class inputs and shares one intermediate colouring;
it removes `40k` vertices without a new colouring table. The later
native-terminal consumer above supplies the growing-cap stopping base;
branched transport remains open. The separate
[finite successor replay](refined-belt-successor-replay.json) checks 25
fine-dart deletions at frequencies two through ten. Its cap/height/phase
model has not been identified with the Lean north-row wiring operation.

The [cut-open repair receipt](branched-cut-open-repair-measurements.json)
records a kernel-checked obstruction and its compatible reconstruction.
For the twelve-vertex `B_(0,0)` patch, consider the proposed replacement by
two stars and one joined port pair. One literal twenty-eight-vertex smaller
map has a proper Tait colouring in which every colour pair forms a single
spanning cycle. Every finite adaptive whole-map Kempe history merely
permutes the palette. Its observed joint eight-port word never extends
through the patch. This refutes whole-map Kempe-only repair for this
specified replacement; it does not refute the published construction,
colourability or compositional reconstruction.

Removing the two stars and cutting the joined edge exposes the same
twenty-six-vertex exterior. Two actual exterior component switches retain
properness and share the same intermediate field. Their final joint word
extends through the twelve-vertex rim, including both original chords,
to the genuine thirty-eight-vertex target colouring. Exact dart readings
retain every exterior star, intact edge and cyclic order. Both whole maps
have proved connected, bridgeless spherical cubic geometry; the proposed
inverse removes ten vertices. The smaller map has squares and an octagon,
so induction cannot be restricted to fullerenes for this replacement.

The 30-root audit found only the three standard axioms, with no complete
Four Colour endpoint or unrelated source repair certificate. Cubic
conservation reduces the nonextension argument to three shared edge
choices. Short face walks and a generic orbit-count theorem establish the
geometry. The complete consumer checked in 54 seconds and its audit in
5.7 seconds, with dependencies available. Explicit small geometry and
colouring witnesses remain; there is no stored repair strategy table.
Universal contextual repair, meaningful family variation and independent
geometric supply remain open. No catalogue, certificate-dependency or
checking-time saving is credited.

The [branched-construction replay](branched-constructor-repair-replay.json)
checks five overlapping `B_(0,0)` fullerene constructions, with vertex
counts `20 → 26 → 32 → 38 → 44 → 50`. The starting rotation is explicit.
Each subsequent occurrence meets the preceding inserted patch. Complete
rotations, ordered ports and the two new internal chords determine the
literal operation. Each inverse removes six vertices; all six maps remain
connected, bridgeless, spherical and cubic, with twelve pentagons.

Exhaustive enumeration covers every proper smaller-map Tait colouring
for these five operations: 357 classes modulo global colour permutation,
or 2,142 inputs including all six palettes. Actual exterior component
switches lead each input to a proper reconstructed colouring. Closed
components are included; palette normalization only changes the search
representation and is explicitly lifted back to the physical field.
A separate five-step history uses the same actual intermediate maps and
colourings. The repairs in these five cases use at most two component
switches, without asserting that bound in other contexts.

These are independent finite program checks, with no Lean repair
certificate or unbounded family theorem. Geometric supply outside these
five maps, universal contextual repair and an integrated coverage branch
remain open. No catalogue, certificate-dependency or checking-time saving
is credited.

```sh
python3 tools/fourcolor/classical/check_branched_constructor_repair.py --check
```

The [residual joint-repair receipt](residual-joint-repair-measurements.json)
closes the native terminal obligation of the joint stopping law. Six
saturated-region switches and one whole-right-cap palette swap act on the
same original edge field, preserving properness at every retained star.
All eighteen ordered seam equalities then hold together, colouring the
literal 192-vertex terminal. Every proper terminal colouring reconstructs
the 264-vertex stopping map through the existing universal law; two
successive reductions pass through 336, 264 and 192 vertices.

This base closes the independently recognized aligned odd-height residual
corridors: `StoppedResidualCorridor.map phase (1 + 2r)` has `264 + 72r`
vertices and is colourable whenever `phase + r = 0` in `Fin 18`. Recognition,
class preservation and the shared intermediate colouring are proved. The
caps retain their original chords and complete stars, but their interiors
are fixed. General cap variation and geometric coverage remain open.

The 17-root audit excludes complete Four Colour endpoints and the earlier
supplied repair histories. The base reuses one existing 342-value source
witness and stores seven command masks, with 232 edge identifiers and 169
vertex identifiers; no new colouring word is stored. Its fresh Lean check
took 222 seconds. Later applications reuse the theorem without repeating
discovery search. The independent program replay recomputes the six actual
components after each switch; Lean proves saturated-region admissibility
and compatible reconstruction. No catalogue, certificate-dependency or
checking-time saving is credited.

```sh
python3 tools/fourcolor/classical/check_residual_joint_repair.py --check
```

The [annular layer receipt](annular-layer-reconstruction-measurements.json)
records a structural colouring law for every width at least three and any
retained graph with an injective cyclic boundary. Remove the added layer
and introduce a chord between boundary positions zero and two. Every proper
smaller colouring reconstructs the layer while fixing every retained value,
including all original chords and attachments in the retained graph. The
output satisfies the corresponding outer chord. Two applications share
the same actual intermediate colouring, and induction extends a supplied
terminal witness through arbitrarily many layers. Each descent removes
exactly the boundary width. No colouring table or Four Colour theorem is
used; the nine-root audit found only the standard three axioms.

The added vertices must have precisely the four specified neighbours. The
law does not permit additional attachments to that layer. A separate exact
program replay checks both the chorded and residual cap controls through
four growths, all boundary phases, and 99 genuine interior edge-flip variants.
Two further variants fail the sufficient terminal-order test; this does not
refute colouring or reconstruction. In the complete dual map, every tested
layer vertex has two extra exterior neighbours: its degree is six rather
than the cap degree of four. Direct application to the whole map therefore
fails the complete-star guard. A joint seam repair or a different literal
replacement is needed. Its faithful source bridge, planar class preservation,
native terminal supply and named geometric coverage branch remain open. No
catalogue, certificate-dependency or checking-time saving is credited.

```sh
python3 tools/fourcolor/classical/check_annular_layer_reduction.py --check
```

The [grown-cap repair receipt](grown-cap-repair-measurements.json) certifies
a new all-input result on the first grown cap's 76-vertex, 207-edge face
graph. Every pair of proper four-colourings is joined by a finite history
of actual components of that graph. A spherical collar selects one of four
useful identifications after at most one switch. Five identification frames
are joined by four shared witnesses, constructed from checked elimination
orders. Exact original edge witnesses lift quotient histories back to the
same cap. No input colour pattern, successful repair history, stored colour
word or complete Four Colour theorem is assumed. The 17-root dependency
audit found only the standard three axioms.

This is an isolated-cap theorem. Faithful face readings from the grown
primal source and compatible reconstruction with arbitrary exterior
attachments remain open. The identification quotients are auxiliary
graphs; they are not asserted planar replacement maps. A full history has
finite existence, without a one-switch or uniform runtime bound. The
geometry charts contain 14,670 bytes and took 237 and 372 seconds to check;
the symbolic repair consumer took two seconds with dependencies available.
No catalogue, certificate-dependency or checking-time saving is credited.
The active reduction goal still requires a literal smaller planar
replacement, genuinely varying cap geometry, independent occurrence supply
and subsequent progress or a native base.

```sh
python3 tools/fourcolor/classical/generate_annular_fold_geometry.py --check
```

The [residual whole-ring receipt](stopped-residual-corridor-measurements.json)
connects the actual 228-vertex stopping map to an unbounded width-eighteen
corridor family. Exact dart and port charts identify its original ring and
two retained 96-vertex caps. A generic sewing theorem derives occurrences
from those cap shores, without a colouring premise. For every height and
phase, two-row deletion retains original surviving stars and intact edges,
preserves the connected bridgeless spherical cubic class, and reconstructs
every proper smaller-map colouring while fixing the cap observations. Each
step removes 72 vertices; two successive applications share the actual
intermediate map and colouring.

The phase-aligned branch has `228 + 72r` vertices and shortens to the
phase-zero 228-vertex base. Only that base uses the existing checked
342-byte source colouring. The generic reduction also applies to other
cap contexts with suitable sewn-base geometry. The 22-root audit excludes
complete Four Colour endpoints and stored input repairs. New charts contain
900 geometry bytes and no colouring table.

This family varies corridor interiors while keeping its terminal caps
fixed. Other terminal phases, odd additional heights, formal short-face
classification for the entire family and general stopping-cap supply remain
open. A finite independent check covers 108 residual sewings and 36 chorded
controls. It also exposes the limit of the earlier face-elimination argument:
absorbing one ring gives a 76-vertex cap face graph of minimum degree four,
so no three-neighbour elimination order can start. This refutes that sufficient
condition, not compatible repair or the compositional programme. No catalogue,
certificate or checking-time saving is credited.

```sh
python3 tools/fourcolor/classical/generate_stopped_residual_ring.py --check
python3 tools/fourcolor/classical/check_stopped_residual_corridor.py \
  --output stopped-residual-corridor-geometry-replay.json
```

The [structural stopping-repair receipt](stopped-cap-universal-measurements.json)
now certifies reconstruction for every proper colouring of the actual
192-vertex replacement. Each exposed cap has 58 original face vertices and
153 retained dual edges, including its ports. A checked order leaves at most
three later neighbours per vertex. The standard low-degree Kempe lifting
argument therefore connects any two proper four-colour witnesses. Exact
face readings translate those histories into physical shared edge commands
on the original source, retaining the same intermediate field at both ends
of each edge. The literal 228-to-192 deletion keeps its established induction
class and strict decrease.

The fixed consumer uses one existing checked source colouring as its terminal
target; it introduces no new colouring table and assumes no successful repair
for the arbitrary smaller input. The generic consumer repairs toward any
supplied genuine source witness. The 17-root audit excludes complete Four
Colour endpoints and the earlier supplied repair histories. Geometry charts
contain 1,736 bytes. Their kernel check took 327 seconds, and the symbolic
universal consumer took 3.1 seconds with dependencies available. No runtime
bound, catalogue saving or checking-cost saving is claimed. Internal family
variation, independent occurrence on a larger unbounded class and continued
progress or a native terminal base remain open.

The original cap incidences, elimination order and smaller-face correspondence
can be independently replayed with:

```sh
python3 tools/fourcolor/classical/generate_stopped_cap_duals.py --check
```

The [command-composition and observer receipt](joint-web-observer-measurements.json)
separates a uniform Lean law from an independently replayed finite obstruction.
`RotationPatchCommandComposition` merges consecutive commands using the same
colour pair by exclusive-or of their shared vertex selections. Every finite
history has a normalized history with adjacent pairs distinct, no greater
length and the identical actual final edge field. Properness, saturated-region
interpretation and any reconstruction predicate on that final field are
preserved. This justifies omitting adjacent equal-pair stages in repair search;
it does not supply a successful history. The eight-root audit excludes complete
Four Colour endpoints and stored repair data.

The finite observer replay uses the existing 228-to-192 input. Two reachable
proper retained colourings have the same ordered boundary word and all three
bichromatic endpoint matchings, and the same immediate boundary effects. They
differ by a closed ten-edge component. Switching the same blue-purple path
between ports 4 and 20, with identical edge support, leaves their boundary words
equal but produces different matchings. A red-blue path between ports 0 and 2
then exists in only one state. These observations cannot determine labelled
repair updates without additional information about the actual colouring.
The replay is an independent program check, not a Lean counterexample or an
obstruction to every possible repair. The 1,937-byte command input reuses the
existing source and smaller colouring; no new colouring table is added.

```sh
python3 tools/fourcolor/classical/check_joint_web_observer.py \
  --output tools/fourcolor/classical/joint-web-observer-replay.json
```

The structural law above establishes universal reconstruction for this fixed
larger replacement. Independent occurrence supply and wider geometric
coverage remain open. No catalogue entry,
certificate dependency or checking-time saving is credited.

The [large stopping-map geometry receipt](stopped-row-residual-geometry-measurements.json)
certifies the literal 228-to-192 deletion independently of its supplied
colouring history. Both actual cyclic orders give connected, bridgeless,
spherical cubic maps with only five-or-six facial boundaries. The source
has 116 faces and the replacement 98; both retain twelve pentagons. Uniform
face-label and decreasing-parent arguments consume 2,528 geometry bytes
and no new colouring table. The eleven-root audit excludes complete Four
Colour endpoints and supplied-colouring repair consumers. The finite
geometry module took 267 seconds with dependencies available; no checking
cost saving or uniform family geometry is claimed. Its universal reconstruction
consumer is given above; independent wider-family occurrence remains open.

The exact cyclic orders, facial charts and parent edges can be replayed with:

```sh
python3 tools/fourcolor/classical/generate_stopped_row_geometry.py --check
```

The [six-port corridor receipt](stopped-six-port-measurements.json) connects
the actual stopping map to an unbounded constructor branch. The twelve
source vertices form an exact open ring, with all darts, rotations and ordered
ports retained. Its literal caps supply connected, bridgeless, spherical
cubic geometry and a rotation-preserving corridor occurrence at every height
and attachment phase. Two-row deletion removes 24 original vertices and
lifts every smaller colouring; successive lifts share one actual intermediate
colouring. For height `n = 2r` and phase `p + r = 0` modulo six, repeated
shortening reaches the natively coloured phase-zero base. Other terminal
phases and general residual-map coverage remain open. The 18-root audit
excludes complete Four Colour endpoints and supplied-colouring repair
consumers. The new geometry charts contain 150 bytes; no new colouring table
is added. No catalogue or checking-time saving is claimed.

The original cyclic adjacency and finite cap sewings can be replayed with:

```sh
python3 tools/fourcolor/classical/check_stopped_six_port_geometry.py \
  --output stopped-six-port-geometry-replay.json
```

The [universal stopping-map receipt](stopped-row-c32-universal-measurements.json)
now quantifies over every proper colouring of the actual twenty-vertex
replacement. A proved ten-input classification and colour-name transport
supply three compatible physical region stages and a full proper colouring
of the original thirty-two-vertex map. The literal deletion retains original
cyclic slots and intact edges, including chords, and removes twelve vertices.
The eleven-root audit excludes complete Four Colour endpoints, the earlier
supplied-colouring repair consumers and finite tube stabilization. The
classification uses 300 data bytes and the move selector 178 bytes; intermediate
and final colourings are computed. The selector replay took 53 seconds with
imports available, and the universal consumer 3.6 seconds. Its actual source
now supplies the corridor geometry and occurrence above. The remaining
terminal attachment phases and larger residual supply are still open. No
catalogue or kernel-saving credit is claimed.

The component interpretation and reconstruction can be independently replayed:

```sh
python3 tools/fourcolor/classical/check_stopped_row_c32_selector.py \
  --output stopped-row-c32-selector-replay.json
```

The [shared repair receipt](stopped-row-command-measurements.json) records
two kernel-checked consumers of the one-row operation: 32 vertices become
20, and 228 become 192. Each proof checks the literal deleted ring, every
retained cyclic slot, all intact original edges and the new one-port
partners. A specified proper smaller-map colouring supplies the retained
input. Three actual region stages in the first consumer and two in the
second use shared intermediate edge fields; full reconstruction preserves
the final repaired exterior. The eight-root audit excludes complete Four
Colour endpoints, imported source-colouring proofs and finite tube
stabilization. These are two supplied histories, not universal repair or
unbounded geometric supply. The larger finite replay took 293 seconds
with imports available; validity and literal-deletion checks dominate the
diagnostic, so further fixture expansion is deferred in favour of shared
geometry and repair arguments. No catalogue or kernel-saving credit is
claimed.

The untrusted inputs can be independently replayed and the two Lean modules
regenerated with:

```sh
python3 tools/fourcolor/classical/generate_stopped_row_commands.py \
  --output-directory stopped-row-replay
```

The [one-port lifting receipt](stopped-row-rewiring-measurements.json)
records an exact uniform criterion for the proposed one-row deletion. The
new wire joins incoming position `i` to outgoing position `i+1`, so unchanged
wire colours require output `y(i) = x(i-1)`. Lean proves that the actual ring
extends this boundary exactly when `x` is constant or every pair of cyclic
neighbours has different colours. `ZigzagRowRewiring.lean` interprets both
directions on an actual embedded shore and retains its specified colouring.
The seven-root audit excludes complete Four Colour endpoints and finite
tube stabilization. Universal exterior repair remains open; after cutting
the new wires open, repair may change both words and release their equality.

The [component replay](stopped-row-repair-probe.json) gives precise limits
on proposed short repairs. A 28-vertex input has no repair in two component
switches and has a three-switch repair. A 32-vertex input without collar
chords has no repair in three switches and has a four-switch repair. Every
current component, including closed components, is inspected. A scalar
prefix deficit also need not decrease in one switch, or in two switches at
a reachable intermediate state. Longer compatible histories repair those
inputs. These are independent finite program checks, not kernel-certified
source occurrences, an unbounded lower bound or a failure of all
compositional repair. The controls do not satisfy minimal-counterexample
hypotheses.

Replay the retained inputs with:

```sh
python3 tools/fourcolor/classical/stopped_row_repair_probe.py \
  --output stopped-row-repair-probe.json
```

The [pentagonal-stop receipt](pentagonal-stop-measurements.json) identifies
the exact failure of equal-width collar continuation. A pentagonal output
face forces the next incoming candidate and the preceding middle candidate
to be the same original vertex, in a proved rotation slot. The fourteen-root
audit checks this closing equation, its proper-colouring constraint and an
actual reduction-or-stop branch. The hexagonal outcome retains the existing
strict reduction and lifts every smaller colouring; the pentagonal outcome
retains the exact fresh vertex quotient. Five/six facial closure excludes
every nonadjacent candidate collision and every return into the old shore.
The pentagonal outcome is still an unresolved reduction obligation. An
[independent replay](pentagonal-stop-probe.json) tests 708 stopped-row
observations in 44 controls. Removing consecutive candidate repetitions
gives the expected unequal interfaces in all those observations. In the
228-vertex residual, the resulting 34-cycle has 18 incoming and 16 outgoing
ports. These controls did not test the induced-polygon claim fully. An
[expanded replay](pentagonal-collar-boundary-probe.json) checks 1,204
observations in 181 maps and finds 146 collars with original internal chords.
The retained 26-vertex example has a fresh eight-cycle with one chord, so
unconditional chord exclusion is false.

`PentagonalCollarPorts.lean` now proves the revised boundary law at every
width: retain the original chord pairs, all original incoming ports and
exactly the unpaired hexagonal output candidates. Both interfaces have
explicit indexing equivalences. The chord relation is symmetric, has no
self-pairs and gives each output at most one partner; an actual colouring
uses the same colour at both ends of each chord. The actual-cut consumer
derives this interface from facial observations. The 24-root audit passes
with no new finite certificate. Compatible strict reduction at the stop and
independent supply remain open.

The [cursor-depth receipt](capped-corridor-cursor-depth-measurements.json)
closes the whole-tube facial guard for the literal capped family. An actual
dart traversal reaches every row output; all internal outputs have six-dart
faces and the final right output has a five-dart cap face. Whole-tube
recognition, both smaller class inputs and compatible two-step reconstruction
now consume only constructor-derived observations. The 18-root audit also
checks the literal local deletion and well-founded family descent. The native
base closes every even additional height. No new certificate table is used;
general constructor supply and catalogue compression remain open.

The [complete face-classification receipt](capped-corridor-face-classification-measurements.json)
records a structural proof at every height and attachment phase. Every
open-tube dart lies on a three-step boundary arc or an internal hexagon;
cap sewing closes the arcs into pentagons and retains the two pentagonal
cap cycles. Hence every actual face has length five or six. The complete
cut and these derived guards feed the actual row recognizer, including fresh
rows in both smaller maps after literal deletion. Its 23-root audit excludes
complete colouring endpoints and finite stabilization tables. The current
cursor consumer above supplies internal depth; wider supply remains open.

The [seam-face receipt](capped-corridor-seam-face-measurements.json) records
a uniform geometric law: sewing two three-step boundary arcs creates an
internal six-dart face. Distinctness and exact orbit length are proved;
attachment phase changes and cap sewing preserve its actual facial steps.
Every appended ring supplies a hexagonal face in the literal capped family.
A 12-root audit excludes complete colouring endpoints and finite tube
stabilization. Complete classification and cursor tracing extend this seam law.

The [raw-cut receipt](capped-corridor-raw-cut-measurements.json)
records structural three-step boundary arcs at every literal height and
attachment phase. The left cap independently supplies a complete simple
ordered cut with the actual facial return; both smaller maps have fresh cuts.
The ambient cubic rotation guard is derived. A 13-root audit excludes complete
colouring endpoints and finite stabilization. The current face-classification
consumer supplies the short-face guard, and cursor tracing supplies depth.

The [literal two-row deletion receipt](capped-corridor-local-deletion-measurements.json)
identifies the corridor shortening with its original surviving vertices,
complete stars, rotations and retained edge pairings. Only the last two rows
are deleted and the exposed right seam changes mates. The actual capped
family consumer uses these same maps for class preservation, strict descent
and universal reconstruction. Two local readings compose through the same
intermediate map as the colouring witnesses. The 20-root audit excludes
complete Four Colour endpoints and finite stabilization certificates.
Wider constructor supply remains open;
no classical coverage entry or certificate dependency is removed.

The [closed capped-corridor receipt](capped-corridor-measurements.json)
records a twenty-vertex native base and an unbounded spherical cubic family.
The constructor independently supplies each complete corridor occurrence;
successive replacements preserve the geometric class, strictly decrease
vertices and reconstruct through a common colouring witness. The 30-root
audit excludes complete Four Colour endpoints and finite tube stabilization.
This is a family theorem; it removes no classical coverage entry or
configuration-certificate dependency.

The [actual-occurrence receipt](two-diamond-occurrence-measurements.json)
connects the shared-tip reduction to a supplied exact vertex shore of an
actual source graph. It proves a twelve-vertex decrease, preservation of
the required map class and reconstruction back to the source. The generic
reassembly adapter retains every vertex, edge pair and rotation; the same
adapter transports supplied colourings pointwise. The twelve-root audit
permits only configuration 6's retained base in repair and excludes complete
colouring endpoints. An exact occurrence excludes a vertex-minimal
counterexample, but the theorem does not yet derive that occurrence from a
face pattern or supply coverage. Counts remain 633 coverage entries and
629 original configuration certificates.

The [boundary-hub reconstruction receipt](two-diamond-hub-measurements.json)
records the exact removal of the shared-tip disk's exterior-closure hypothesis.
The actual twenty-vertex disk is replaced by its eight-cycle, losing twelve
vertices and preserving the spherical cubic connected bridgeless class.
A supplied smaller colouring lifts to an ordered hub; reference Kempe repair
selects compatible choices; exact readback produces a genuine exterior
colouring. The exterior may be disconnected and may change colour.
The generic closed-observation gluing law is consumed by this reconstruction.
Geometry and transport exclude all configuration certificates; repair retains
configuration 6's base. No further original certificate or coverage entry is
removed. Earlier receipts below record the hypotheses at their checkpoints.

Replay the local kernel audit with
`lake build MettapediaFourColor.TwoDiamondHubAudit` in the integration package.
Because the generalized `SourceTait` helpers also serve the complete assembly,
the checkpoint additionally replays `kernelAdapters` and `kernelComplete`.

The latest [shared-tip double-diamond receipt](two-diamond-measurements.json)
records exact kernel semantics for configurations 3 and 6 and the repair
transfer from 6 to 3. The complete audit now retains 629 original certificates
and all 633 coverage configurations. No new rank table is added.

`python3 tools/fourcolor/classical/two_diamond_shared_tip_probe.py --check`
replays the original construction programs, whole-graph colourings, joint tip
choices and normalized Kempe closure. Dropping shared-tip agreement falsely
accepts 246 and 672 boundary assignments in the two members. This replay is
program evidence; the complete graph/ring correspondence, witness reconstruction,
one proper rejected boundary, and actual certificate replacement have separate
kernel proofs. Historical receipts retain their checkpoint counts.

The [shared-tip disk-to-cycle receipt](two-diamond-cycle-measurements.json)
records a further geometric step: replace the actual twenty-vertex cubic
disk by an eight-cycle with equal ordered boundary returns and Euler mass.
Kernel proofs preserve the spherical cubic connected bridgeless map class
in every fixed exterior and count all twelve removed vertices. The same joint
witness supplies the GSLT construction and physical disk colouring.
Colouring reconstruction still requires exterior Kempe closure; the audit
requires the retained configuration 6 base in repair and excludes every
colour certificate from pure geometry and joint construction.

```sh
python3 tools/fourcolor/classical/two_diamond_cycle_probe.py --check
```

This independent replay checks 48 seam cases, including 24 spherical cases
and 16 spherical cases with disconnected exteriors. For the literal
eight-cycle exterior, all 258 proper colourings repair in at most two physical
component switches: 114 extend directly, 126 need one switch and 18 need two.
This is program evidence for that example, not a kernel theorem about repair
depth or closure of arbitrary exteriors. Actual occurrence recognition and
geometric coverage remain open. This step removes no further certificate
dependency or coverage entry; the complete assembly remains at 629 and 633.

The same replay now checks 128 orientation/seam choices for an exterior made
of two disjoint two-vertex trees. Two choices give simple spherical cubic
bridgeless 24-vertex maps of girth five, with twelve pentagons and two hexagons.
Thus exterior connectivity does not follow from these ambient hypotheses.
For the first example, all 8,388,607 vertex bipartitions are also checked:
there is no cyclic cut below five, and each of the twelve cyclic five-cuts
has a five-vertex shore. These are the cut conditions used by
`CubicDualInternallySixConnected`; the result remains independent program
evidence, with no claimed kernel theorem or decoder bridge.
All 144 proper colourings of this exterior also pass the proposed capping
test: a degree-eight boundary vertex conserves the joint edge field, and
face-potential integration recovers every edge colour and the positively
ordered mirrored-reference ring trace. This is a bounded test of the next
closure adapter, not a proof of that adapter at arbitrary size.

`MettapediaFourColor.SourceTaitInverseAudit` separately checks exact transport
from conserved edge fields to reference face colourings, uniqueness up to a
common shift, and the edge-preserving round trip on the smaller diamond map.
The latter retains its exterior, cycle and joint seam witnesses. All these
roots exclude configuration colour certificates and complete Four Colour
endpoints. Exterior closure, new occurrence recognition and catalogue coverage
remain outside this representation result.
The [transport measurements](source-tait-inverse-measurements.json) record
the nine-root, 20,634-declaration audit, both build gates and the extended
program replay. The older disk-replacement receipt retains its historical
probe hashes and now names their source revision explicitly.

The [proof-plan guide](../../../papers/benxiv/fourcolor-compositional/README.md)
connects these source and measurement records to the compositional argument
and its current research questions.

The classical baseline is the 633 configurations and discharging argument of
Neil Robertson, Daniel Sanders, Paul Seymour and Robin Thomas, *The four-colour
theorem*, Journal of Combinatorial Theory B 70 (1997), 2–44. Georges Gonthier and
Benjamin Werner's Coq/Rocq development is the formal reference.

The source survey found existing Lean ports. This integration reuses Emery's
port, replays its complete reference theorem, and checks a separate
compositional assembly with shared discharging proofs. The complete endpoints
and their measurement scope are described below.

| Source | Pinned revision | Declared licence | Role |
| --- | --- | --- | --- |
| [Rocq fourcolor](https://github.com/rocq-community/fourcolor) | `c1d6b1cd5288bea4b067aac13cdde3c18dffe018` | CeCILL-B | Reference construction programs and complete proof |
| [Chris Emery's Lean port](https://github.com/corun1024/4ct) | `3db71e0a786a1f19be04c5266fe3d06fed216885` | MIT, including the attribution notice in LICENSE | Pinned dependency of the integration package; Lean 4.34.0-rc2 |
| [Robert D. Barish's Lean port](https://github.com/RBarish-UTokyo/FourColorTheorem-Lean4) | `20fa34599f5189dd569d96dd22f306c94ab1c446` | Apache-2.0 with NOTICE and upstream CeCILL-B text | Independent comparison; Lean 4.35.0-rc2 |

Both Lean repositories claim complete proofs with only `propext`,
`Classical.choice` and `Quot.sound`. Emery's pinned reference has been replayed
and independently audited here; Barish's port was a source comparison.
The original pilot, complete reference replay and compositional adapter gates
are recorded separately. The ports' existing uniform certificate techniques
are part of the baseline, not new compression attributable to this development.

Other surveyed projects include
[tangentproofs/fourcolor-lean](https://github.com/tangentproofs/fourcolor-lean)
(`b2bcd36c7e50848f000af423f23151309c075638`, archived with open proofs),
[WaterKing201030/FourColorTheoremLean](https://github.com/WaterKing201030/FourColorTheoremLean)
(`c36f6d8120024ddf91e4ea4033bfa2842bcecbb8`, an unfinished top-level theorem), and
[TonalidadeHidrica/FourColorTheorem](https://github.com/TonalidadeHidrica/FourColorTheorem)
(`1c0cb61da4f953b29097b12ed1737b09890c7080`, preliminary structures).

The [padded-cap receipt](padded-cap-measurements.json) records a uniform strict
reduction for every even `m ≥ 2`: the `8m`-vertex cap is replaced by a
`2m`-cycle, preserving the map class and reconstructing every smaller
colouring with the exterior fixed. The geometric replacement is proved
at odd widths too; their colouring lift still has a nonconstant guard.
GSLT and exact graph-representation consumers are audited. The
[colour replay](padded-cap-probe.json) checks 87,348 nonconstant colourings
and 24 constant even-width colourings. The
[geometry replay](padded-cap-geometry-probe.json) checks widths 2 through 20
and an all-five/six 96→60 reconstruction. GP(2,0)'s guarded 80→50 example
remains available. The later odd-width repair and face-derived recognition
are recorded below; broader geometric coverage remains open.

The subsequent [all-width physical repair](padded-cap-physical-measurements.json)
handles constant boundary words by a joint exterior/cycle switch. Actual
[face-trace recognition](padded-cap-recognition-measurements.json) constructs
the cap shore from its faces, an injective vertex trace and short seam faces.
The [exterior-connectivity receipt](padded-cap-exterior-measurements.json) now
removes the separate connected-exterior hypothesis from that face-derived
strict reduction. One or two actual exterior edges join consecutive ports;
boundary completeness and ambient connectivity exclude other components.
The [independent replay](padded-cap-exterior-probe.json) checks 956 such arcs,
including both five- and six-sided seam faces. The
[pentagonal recognition receipt](pentagonal-padded-cap-measurements.json)
now removes the separate vertex-injection condition at sector count five.
Actual face operations realize the forty-vertex partial diagram, and a
compact joint-route certificate proves distinctness from ambient girth.
Normal form supplies girth. The actual face-pattern consumer then replaces
the cap by a ten-cycle and reconstructs all smaller colourings, with thirty
fewer vertices in the whole map. It supplies neither local injectivity nor
exterior connectivity as hypotheses. The certificate checks geometry;
the shared all-width colouring law is reused. Separation at other widths
and global coverage remain open, and the complete assembly still retains 633
configurations and 629 original certificate dependencies.

```sh
python3 tools/fourcolor/classical/pentagonal_padded_cap_probe.py
```

This independent replay checks the decoded internal reversals and ports,
cyclic translation and every translated collision/phase route. It checks
936 normalized cases and 4,680 translated cases, with at most twelve
simultaneous operations. The flat route data comprises eight blocks and
960 four-byte records, including 24 unused equal-vertex rows. No new
colouring certificate or coverage reduction is credited.

The [combined occurrence replay](residual-coverage-probe.json) inspects the
four Goldberg controls and their explicit dual-and-truncate maps. Seven
contain one of the current diamond, padded-cap or three-row tube patterns.
The 240-vertex residual has none, although all forty alternating dart-phase
orbits are simple. Their widths are eighteen, and their strips have one or
two rows. The replay checks a shifted free-wire replacement giving a
168-vertex connected bridgeless spherical cubic map, a proper colouring of
its 252 edges, and reconstruction of all 360 original edges with every
exterior dart colour retained. It also inspects all 1,332 simple dual
circuits of lengths three through five: the twelve cyclic circuits have
five edges and a five-vertex shore. These finite diagnostics are not kernel
certificates of the universal cut or minimality hypotheses.

The [two-row colouring receipt](two-row-wiring-measurements.json) records
the independent Lean component: at every width `k ≥ 3`, two rings accept
every nonzero word and its one-port shift, and compatible exterior witnesses
glue into an actual closed colouring. The
[new geometry receipt](two-row-free-wire-measurements.json) records the
strict reduction at every width `k ≥ 3`: two internally connected exterior
shores and an opposite boundary first return suffice to remove both rows,
with exactly `4k` fewer vertices and no new exterior vertices. The actual
replacement stays connected, bridgeless, spherical and cubic. Every smaller
colouring reconstructs with all exterior dart colours retained. The
embedded-slab consumer excludes these rows in a minimal counterexample.
The audit checks eleven roots independently of complete Four Colour
endpoints and finite tube stabilization.

The [domain replay](two-row-free-wire-domain.json) verifies these precise
conditions against the stored 240-vertex residual: all 216 row-rotation
steps, two 84-vertex shores and all 36 first returns. It reuses the saved
colourings and occurrence record; it does not repeat the census. The
[short-face recognition receipt](two-row-recognition-measurements.json)
records the next kernel-checked bridge: an actual two-row slab with five-
or six-dart end faces derives the two connected shores and opposite
boundary return. The strict reduction and minimality consumers retain
neither of those as separate hypotheses.

The [short-face replay](two-row-short-faces.json) checks the implication
at all twenty two-row starts in the stored residual: 720 end-face paths,
no earlier boundary hit. Broader geometric supply and global coverage
remain open. No additional catalogue or certificate dependency is removed.

The [constructed-growth receipt](two-row-growth-measurements.json) records
the next consumer: one recognized row with a hexagonal seam constructs its
actual successor and the literal two-row slab, with identity seam matching.
In the all-five/six-face class, at every width `k ≥ 3`, its short end faces
derive both exterior conditions and supply the strict reduction. Exactly
`4k` vertices are removed, with all exterior dart colours retained in
reconstruction. A minimal counterexample therefore meets a pentagonal
seam at every recognized starting row: zero extensions, and recognized
chains have length at most one. The raw alternating-cycle recognizer
locates an actual outgoing cycle dart on that pentagon. The ten-root
audit excludes complete classical endpoints and finite tube stabilization.
The [alignment replay](two-row-growth.json) checks 2,160 collar-star dart
positions and 360 identity seam labels at all twenty saved starts. It is
independent program evidence, not a kernel occurrence certificate.
Initial cycle supply, nonsimple closing lobes and pentagonal-stop reduction
remain open; the complete assembly still retains 633 configurations and
629 original configuration certificates.

```sh
python3 tools/fourcolor/classical/residual_coverage_probe.py
python3 tools/fourcolor/classical/two_row_free_wire_domain.py
python3 tools/fourcolor/classical/two_row_short_faces.py
python3 tools/fourcolor/classical/two_row_growth.py
```

The [enlarged supply replay](family-supply-probe.json) tests the current
diamond, face-derived padded-cap and hexagonal-seam simple-cycle union on
44 explicit rotations. The [new fixtures](family-supply-fixtures.json)
retain eighteen isolated-pentagon rotations generated at orders 60–80,
the generator source hash and command. Each is also dual-and-truncated;
the eight larger saved controls are included. All local roots and all
dart/phase orbits are inspected, without a cycle-length cutoff.

Thirty-nine maps have a qualifying occurrence. Five transformed maps of
orders 222–240 do not: four have no simple complete alternating orbit,
and one has six simple rows all stopping at pentagons. Explicit proper
colourings show that these are colourable residuals. The replay checks
6,396 simple dual circuits of lengths three through five and finds only
the sixty trivial pentagonal cyclic circuits. Shortest extracted lobes
have lengths 31, 33 or 35 and split the twelve pentagons as five and seven.
This is independent finite evidence against unconditional supply by this
union, not a kernel normal-form or minimal-counterexample certificate.
The [receipt](family-supply-measurements.json) records the exact scope.

```sh
python3 tools/fourcolor/classical/family_supply_probe.py
```

The [dual-and-truncate replay](dual-truncate-colouring.json) checks one
vertex-to-edge colouring law on all five residuals above. A proper
three-vertex source colouring gives expanded star colours `a+b, b, a`.
The [uniform Lean theorem](../../../lean/mettapedia/Mettapedia/GraphTheory/FourColor/DualTruncateColoring.lean)
constructs the actual rotation and target edge colouring; its
[GSLT consumer](../../../lean/mettapedia/Mettapedia/GraphTheory/FourColor/DualTruncateConstructionGSLT.lean)
supplies compatible witnesses on every complete sweep and through exact
representation adapters. The
[source words](dual-truncate-colouring-fixtures.json) and concrete adapters
are independently replayed. The
[compact input certificates](../../../lean/mettapedia/Mettapedia/GraphTheory/FourColor/DualTruncateResidualCertificates.lean)
now check all five saved source/target rotations, proper source words and
exact representation adapters in the kernel. One shared decoder verifies
edge fibres and the supplied neighbour order. All target colourings and
GSLT route witnesses come through the uniform law, without a stored target
colouring. The
[input receipt](dual-truncate-input-measurements.json) records this audit,
source identities and kernel costs separately from the
[uniform-law receipt](dual-truncate-colouring-measurements.json). The source
colouring hypothesis remains explicit for the general family, and no
coverage entry is removed.

```sh
python3 tools/fourcolor/classical/dual_truncate_colouring.py
python3 tools/fourcolor/classical/generate_dual_truncate_certificates.py --check
```

The emitter is untrusted. Little-endian data pages preserve the original
cyclic neighbour rows, source colour words, vertex inverses and cyclic
offsets. The Lean declarations validate every mathematical condition used
by the reconstruction. Their decoder and consumer audit uses only the
standard axioms. Input hashes bind the replay to its saved rotations; the
JSON parser and emitter are not proof-trust assumptions.

## Target-only inverse recognition

The [inverse recognition receipt](dual-truncate-inverse-measurements.json)
records the uniform Lean recovery from marked target facial corners. The
actual target frame recovers a source edge involution and face permutation;
source vertices are rotation orbits. Literal reconstruction preserves target
alpha, rho and vertex identity. Unmarked hexagons give source cubicity;
spherical Euler, connectivity and a threefold vertex decrease are derived.
The cube consumer uses the inverse in genuine colouring reconstruction and
every complete GSLT sweep. The 24-root audit excludes old target-colouring
shortcuts, source colour words and complete classical endpoints.

```sh
python3 tools/fourcolor/classical/dual_truncate_inverse_probe.py
```

The [program replay](dual-truncate-inverse-probe.json) recognizes five saved
residual targets without reading their saved sources, then replays every dart
of each reconstructed target. Cube fixture generation is separate from the
target-only recognizer. All six examples replay 3,528 darts. The recovered
source rotations and marked face indices are retained for subsequent source-domain
checks. The dodecahedron diagnostic is rejected: its mandatory nonhexagonal
faces overlap. The replay is independent evidence, not a kernel certificate
for the five larger source cut domains.

This face-cover mechanism follows classical leapfrog recognition;
[Fowler and Pisanski](https://doi.org/10.1039/FT9949002865) give its Clar-type
interpretation. The general source-colouring bridge below derives its domain
from target connectivity and size. Occurrence coverage remains open. No
additional catalogue saving or unconditional Tait-to-Tait reduction is claimed.

## Recovered source cut domain

The [source-domain receipt](dual-truncate-source-domain-measurements.json)
records an actual 18-vertex target whose nonhexagonal faces determine a cover
and recover the triangular prism. Its connected spherical cubic source has a
cyclic three-edge cut. Exact graph-isomorphism transport makes this an
obstruction on the recovered graph, rather than just its original labels.
The existing connected-pair argument nevertheless supplies source choices,
actual target colours and every complete GSLT sweep. The 14-root audit
excludes source colour words, the cyclic-four supplier and classical
Four Colour endpoints.

```sh
python3 tools/fourcolor/classical/dual_truncate_source_domain_probe.py --check
```

The replay constructs a fixture separately, then gives the recognizer only
the actual target rotation. It verifies the recovered cyclic-three cut and
finds twelve suitable coupled pair/root choices. Source vertex-connectivity
three is independently checked. The source colouring itself is supplied by
the Lean structural proof. The target has two triangles, three squares and
six hexagons; this is not a pentagonal/hexagonal normal-form obstruction.
The broad inverse domain does not force cyclic-four source connectivity.
The broader source supplier below discharges the colouring bridge on the
stated larger target domain; occurrence coverage remains open. No additional
catalogue saving is claimed.

## Uniform subcubic source bridge

The [uniform source receipt](subcubic-source-measurements.json) records the
completed subcubic three-vertex-colouring bridge. Its kernel theorem covers
every finite simple graph of degree at most three with no four-clique, using
low-degree insertion and two coupled path-closing laws. The relative law
copies one exterior colour to an internally supported seed and preserves
all exterior values. Actual path selection and insertion orders are proved;
no table of source colour words is consumed.

`DualTruncateBrooksSource` derives the recovered source domain from target
connectivity and size greater than twelve, then reconstructs target Tait
colours and every complete GSLT sweep. `DualTruncateBrooksExample` consumes
this same law on the prism and cube expansions. The 24-root audit checks
12,375 declarations and excludes their earlier source-specific suppliers,
colour-word tables and complete classical endpoints. The four-clique
exception is separately kernel-checked.

```sh
python3 tools/fourcolor/classical/subcubic_source_probe.py
```

This independent constructive replay examines all 33,868 labelled simple
graphs through six vertices: 12,912 are subcubic, 36 contain a four-clique,
and the remaining 12,876 receive proper colourings. Larger prism families
and a disconnected regular example exercise both coupled branches and
separate-region composition. The output contains no source colouring table.
The general kernel theorem is stronger than this finite diagnostic.

Face-cover occurrence, the small exceptional target domain, and a strict
Tait-to-Tait reduction remain separate. No coverage configuration or original
configuration certificate is removed; counts remain 633 and 629.

## Exact open-patch corner elimination

The [patch receipt](dual-truncate-open-patch-measurements.json) records an
exact colouring-witness equivalence for dual-and-truncate patches at every
size. Keep the polygon-corner colours and reconstruct each cross-edge
colour from its two adjacent polygon colours. The shared balance equation
retains agreement at both cross endpoints. No source vertex-colouring
supplier is needed by this general reconstruction.

The selected region is closed under source edge reversal. The
[actual edge observer](../../../lean/mettapedia/Mettapedia/GraphTheory/FourColor/DualTruncateOpenPatch.lean)
proves exactly which polygon colours an exterior sees. Compatible summaries
reconstruct genuine Tait colourings with every exterior edge fixed,
including cut edges. Both inverse laws and the equality of colouring counts
are proved. The reconstructed colouring supplies every complete faithful
GSLT construction sweep.

The [cube patch](../../../lean/mettapedia/Mettapedia/GraphTheory/FourColor/DualTruncateOpenPatchExample.lean)
has fourteen selected target vertices and ten exterior vertices. Its summary
carries ten internal polygon-colour variables, restoring seven forced cross
variables among the original seventeen interior edges. A small diagnostic
corner word supplies a genuine exterior-preserving witness with a nonzero
cyclic difference. The general law uses no such word. The
[collapse theorem](../../../lean/mettapedia/Mettapedia/GraphTheory/FourColor/DualTruncateCornerCoherence.lean)
says precisely when a retained witness can be represented by source vertex
colours: all corners at each source vertex must agree. Genuine cyclic vertex
rotations make the zero-difference criterion equivalent.

```sh
python3 tools/fourcolor/classical/dual_truncate_open_patch_probe.py --check
```

The [independent replay](dual-truncate-open-patch-probe.json) exhausts all
336 source vertex subsets of the cube, triangular prism and four-clique.
It projects and reconstructs 353,283 local witnesses and 38,790 completions
of fixed exteriors. All retained corner states match the actual witnesses.
On the cube's three-cell patch, paired boundary profiles admit 192 actual
witnesses but only 144 source-compatible witnesses; their tested supports
are equal. A particular fixed exterior admits seven witnesses, two with
varying corners. The four-clique expansion separately has six Tait
colourings and no three-vertex source colouring. This latter observation
is a program diagnostic, not a kernel-certified target obstruction.

This compresses colouring variables while retaining exact reconstruction.
It proves neither a smaller embedded graph replacement nor a coverage
theorem, and removes no classical configuration or certificate. The next
structural task is to prove when actual geometry forces or permits repair
of the cyclic differences while preserving the required visible choices.

## Exact separated-forest source choices

The [forest receipt](dual-truncate-forest-measurements.json) records a
uniform geometric answer to that collapse question. In a simple cubic
source with cyclic vertex rotations, select an induced forest such that
each exterior source vertex has at most one selected neighbour. The
supplied exterior is locally Tait and its visible polygon corners agree
with one source value at each exterior source vertex. Selected source
values are not prescribed. Every genuine extension then has coherent
corners and corresponds to exactly one proper source assignment fixing
those exterior values. The inverse map reconstructs the same target
colouring, so support, witnesses and counts are all preserved.

The proof uses a general finite-forest lemma. Nonzero cyclic differences
agree across source edges and sum to zero at each vertex, preventing a
leaf in their support. Separation exposes every exterior source corner,
so the paired observations force differences there to zero. The remaining
support lies in the selected forest and must be empty. No bound on forest
size and no complete source-colouring supplier enter the family proof.

The kernel consumer has ten selected target vertices, fourteen exterior
vertices and eleven internal edge variables: six polygon variables and
five forced cross variables. Only two source variables are retained,
with exactly three compatible assignments. Selected input values are zero;
the actual exterior alone is supplied. The inverse maps and every complete
GSLT construction sweep are audited together with the uniform law.

```sh
python3 tools/fourcolor/classical/dual_truncate_forest_probe.py --check
```

The [independent replay](dual-truncate-forest-probe.json) checks 56 qualifying
patches and all 352 extensions of their supplied exteriors. It includes
every qualifying source subset of the cube and triangular prism, longer
paths in four circular prisms, and five patches in the sixty-vertex
dodecahedral expansion. The largest tested path retains ten source
variables for a forty-two-vertex target patch. Larger fixtures remain
program checks, separate from the kernel-certified two-cell consumer.
The earlier three-cell cube example is excluded: an exterior source vertex
has two selected neighbours, and the broader corner relation is necessary
to retain all its witnesses.

This proves exact compression of the colouring constraints on the stated
family. It does not yet construct a smaller embedded replacement or show
that every target contains such a patch. No configuration or original
certificate is removed from the complete classical assembly.

## Two-cell joint seam obstruction

The follow-up [two-cell receipt](two-cell-replacement-measurements.json)
records the uniform joint-choice condition and a kernel-checked actual
sixty-vertex exterior which violates it. The ten-vertex patch has eight
ordered cut ports; the literal eight-cycle accepts its supplied word.
The original map is spherical, cubic, connected and bridgeless, with only
pentagonal and hexagonal faces. No extension of this fixed exterior exists.

```sh
python3 tools/fourcolor/classical/two_cell_replacement_probe.py --check
```

This [independent replay](two-cell-replacement-probe.json) closes the cycle
replacement into a fifty-eight-vertex map and checks its geometry and
actual colouring. Those closed replacement claims are program checks,
distinct from the kernel's original-map and literal-cycle claims. It also
enumerates one eight-cycle, 132 rooted plane cubic trees and fourteen
noncrossing wire pairings; none has its entire boundary support contained
in the original patch's support. This is a bounded list, not all smaller
pieces. Under paired observations some candidates have empty support, so
their vacuous inclusion is not a successful reduction.

The replay retains 213 abstract bad colour orbits consistent with the
tested parity, relabelling and noncrossing component-union conditions.
No physical exterior realizing that complete model is supplied. Bare
matching closure therefore does not provide a universal repair argument;
actual geometric input, a different operation or exterior recolouring is
still needed. No catalogue or certificate saving is credited.

## Successful physical two-cell repair

The [repair receipt](two-cell-physical-repair-measurements.json) records a
successful actual history for the same sixty-vertex example. Lean certifies
the saturated seventeen-edge red-purple region and its preservation of the
fifty-vertex exterior, changes the joint cut word to `BBRRBBPP`, and derives
the two compatible interior choices. Reconstruction supplies an original-map
Tait colouring and compatible witnesses for every complete GSLT sweep.
The audit checks 28 roots and excludes both the classical endpoint and a
complete source-colouring certificate. Its three uniform laws contain no
finite graph data.

```sh
python3 tools/fourcolor/classical/two_cell_physical_repair_probe.py --check
```

The [independent component replay](two-cell-physical-repair-probe.json)
checks all eight port-touching one-component swaps; four reconstruct through
the patch. It also certifies the selected region's sixteen exterior vertices
and seventeen-edge path. Lean checks saturation and exact reconstruction;
component connectivity and the complete eight-swap census are program
checks. This is an actual successful choice after a fixed-exterior failure,
not a guarantee for every exterior or Kempe class. It introduces no smaller
embedded operation and removes no catalogue entry or certificate dependency.

## Uniform source transport and coupled reconstruction

The [family receipt](two-cell-source-repair-measurements.json) records exact
partial-source-to-physical-edge transport and a shared two-insertion
constructor. The constructor uses actual incidences, a proper partial
exterior and a separated source pin. It supplies the two coupled choices;
a complete source colouring is not an input. The physical mask is derived
uniformly from the source region, and successive steps retain the preceding
field's exterior observations.

Three kernel consumers reconstruct targets with 18, 60 and 60 vertices.
The last uses two successive switches, with the second region checked in
the first step's state. The audit checks 28 roots and excludes complete
colour-word suppliers and classical endpoints; uniform laws contain no
finite graph data. The prism consumer is outside the pentagonal/hexagonal
subclass. The [independent replay](two-cell-source-repair-probe.json) checks
the physical edge effects and actual component connectivity separately.

```sh
python3 tools/fourcolor/classical/two_cell_source_repair_probe.py --check
```

The replay also checks 1,298 canonical blocked partial source exteriors on
five small embedded cubic sources, using up to the first three source edges
with distinct exterior pins. Perimeter order is read from the actual patch.
All 302 alternating-perimeter cases have a separating third-colour source
component. Of 996 adjacent-perimeter cases, 354 fail that separation test
and 78 admit no single source-component repair. One such case has the
recorded two-step repair. These finite counts do not establish universal
availability or exclude other physical target-edge operations. No strict
smaller embedded operation or coverage saving is claimed; the catalogue
and original-certificate counts remain 633 and 629.

## Geometric availability at alternating source pins

The [uniform theorem](../../../lean/mettapedia/Mettapedia/GraphTheory/FourColor/SourceAlternatingBoundaryRepair.lean)
derives a separating third-colour source component from actual spherical
cubic geometry and four alternating observations in retained facial
first-return order. The deleted shore and the full face dual are connected,
and opposite darts have distinct faces. Properly coloured paths using the
two different third-colour pairs are edge-disjoint; the spherical boundary
separation theorem prevents both crossing connections. The constructed
component is a saturated source region, and its switch is consumed by the
joint insertion constructor, exact physical edge transport and GSLT sweep
semantics. Neither a successful component nor a full source colouring is
supplied as an input.

```sh
python3 tools/fourcolor/classical/source_alternating_boundary_probe.py --check
```

The [receipt](source-alternating-boundary-measurements.json) separates the
kernel implication from the [finite replay](source-alternating-boundary-probe.json).
The replay computes capped retained facial steps and their first return,
compares that order with the actual expanded patch perimeter, and checks
geometry and reconstruction for all 302 alternating partial exteriors on
five small sources. Both repair branches occur: 251 first-pin and 51
second-pin repairs. Geometry of these finite instances remains program
evidence; no kernel fixture adapter is asserted here.

This advances availability on the alternating domain. The 996 adjacent
controls remain outside its hypotheses. A strictly smaller embedded
operation and occurrence coverage are still needed for a catalogue saving.
The catalogue and original-certificate counts remain 633 and 629.

## Adjacent source pairs with a derived order

The [geometric adapter](../../../lean/mettapedia/Mettapedia/GraphTheory/FourColor/AdjacentSourceBoundaryRepair.lean)
derives the alternating repair's actual port order from local cubic
rotations and connected planar complementary shores. Four distinct
exterior pins exhaust the boundary. The retained first-return order is
the inverse of the deleted one; a shared reflection preserves the two
insertion pairs. The full facial dual and deleted-pair connectedness are
also derived. Whole source and target reconstruction, exact physical
exterior agreement and faithful GSLT witnesses consume this adapter.

```sh
python3 tools/fourcolor/classical/adjacent_source_boundary_probe.py --check
```

The [receipt](adjacent-source-boundary-measurements.json) records thirteen
audited roots using only the standard three axioms, with complete-colouring
suppliers, classical endpoints and finite fixtures excluded. The
[independent replay](adjacent-source-boundary-probe.json) checks both shore
connections and both actual first-return permutations on thirteen pairs
from five sources. These concrete geometric instances remain program
checks; the uniform geometric adapter and its consumers are kernel-checked.
Colouring existence, counts and execution histories are not identified.
Strict reduction and occurrence coverage remain separate. This tranche
removes no catalogue entries or original configuration certificates.

## Actual 03|12 source splice and joint reconstruction

`AdjacentSourceSplice` deletes two adjacent source vertices and pairs their
exposed half-darts across the two omitted vertices. The literal splice
retains parallel edges, preserves spherical cubic geometry and gives a
bridgeless spherical cubic expanded target with exactly six fewer vertices.
A supplied proper smaller source three-colouring restricts to a proper old
exterior. Its new seam inequalities force either direct coupled insertion
or the alternating pattern handled by embedded separation. Whole original
source and target witnesses, exact physical exterior agreement and every
complete faithful GSLT sweep reconstruct from that input.

```sh
python3 tools/fourcolor/classical/adjacent_source_splice_probe.py --check
```

The [receipt](adjacent-source-splice-measurements.json) records seventeen
kernel-audited roots and their exact dependency requirements. Classical
endpoints, whole-colouring suppliers and finite graph fixtures are excluded.
The [independent replay](adjacent-source-splice-probe.json) checks literal
smaller source and target face cycles, parallel seams and exact cardinalities
on thirteen interfaces from five sources. It reconstructs all 2,680 smaller
source witnesses normalized at the first pin: 2,076 direct insertions,
502 first-pin repairs and 102 second-pin repairs. Finite geometric instances
remain program checks. The uniform theorem accepts an explicit smaller
source witness; it does not establish that every smaller target Tait
colouring has such a preimage. Counts, all recolouring histories, recursive
domain closure and global coverage remain separate. No further catalogue
entry or original configuration certificate is removed.

## Arbitrary target witnesses on a spanning-face domain

`DualTruncateSpanningFace` turns every target Tait witness into a genuine
source three-colouring when the connected spherical source has two-sided
faces, cyclic cubic rotations and one face touching every vertex. Its
cross-edge field telescopes on each face. `RotationClosedEdgePotential`
uses the existing spherical cycle-space theorem to recover every literal
edge difference, including parallel edges. The spanning face fixes one
joint phase, so the reconstructed source values are all nonzero.
Re-expansion preserves all cross-edge observations; polygon colours may
change. This calibration theorem alone supplies no physical history.

`AdjacentSourceSpanningFaceReduction` consumes this witness in the actual
six-vertex splice reduction, whole-map reconstruction and faithful GSLT
sweeps. `DualTruncateSpanningFaceExample` separately recognizes the actual
theta multigraph domain and calibrates every target input. The generic law
does not depend on that example. The [receipt](adjacent-source-spanning-face-measurements.json)
records twenty-one audited roots, excludes complete classical endpoints,
Brooks suppliers and source colour words, and checks fixture independence.

```sh
cd lean/mettapedia
lake build Mettapedia.GraphTheory.FourColor.DualTruncateSpanningFaceAudit
```

From the repository root:

```sh
python3 tools/fourcolor/classical/adjacent_source_spanning_face_probe.py --check
```

The independent replay recognizes six spanning-face interfaces among the
ten previous smaller prism outputs and calibrates all 1,488 normalized
target witnesses there. It verifies actual incidence, complete source
properness, cross-edge equality and the induced coherent target witness.
The four interfaces without such a face are outside this mechanism.
The finite splice recognitions remain program evidence; the kernel theta
fixture checks the geometric domain and calibration rather than a splice.
The ladder and prism-rung consumers below now establish one unbounded
geometric family and recursive ladder closure. Broader occurrence coverage
remains open. Catalogue and original-certificate counts remain 633 and 629.

## Physical face-phase normalization and strict reconstruction

`DualTruncateFacePhaseKempe` proves that an actual target Tait witness and
a proper source choice with the same literal cross field differ by a
constant phase on each face. A nonzero phase selects a saturated polygon
region for its colour pair. Three region stages clear all phases, preserving
every cross edge and actual intermediate Tait properness. Each stage can
contain several connected Kempe components; no constant bound on the number
of individual component swaps is asserted.

`DualTruncateFacePhaseGSLT` retains the common source choice, pair labels,
intermediate fields and exact physical update. Cross-field conservation
composes along every authored route. `AdjacentSourceFacePhaseReduction`
uses spanning-face calibration to initialize that history from an arbitrary
smaller target input, extracts the repaired terminal source witness, and
consumes it in actual coupled splice reconstruction and construction sweeps.
Its operational theorem includes the legal history, target map class,
six-vertex decrease and full original Tait witness.

The [receipt](adjacent-source-face-phase-measurements.json) records thirty-two
audited roots and one nontrivial theta repair with all parallel edge identities
retained. The uniform proof has no dependency on that finite fixture, complete
classical endpoints, source colour tables or generic Brooks suppliers.

```sh
cd lean/mettapedia
lake build Mettapedia.GraphTheory.FourColor.DualTruncateFacePhaseAudit
```

From the repository root:

```sh
python3 tools/fourcolor/classical/adjacent_source_face_phase_probe.py --check
```

Independent replay checks all 1,488 inputs on the six recognized spanning-face
splice outputs, including 1,350 nontrivial repairs. All intermediate fields
are proper; all original cross colours survive; the final field equals the
shared source image. The region masks are independently decomposed into
actual bichromatic components: up to six occur per history in this census.
The earlier finite splice geometries remain program evidence. The all-width
prism-rung consumer below supplies one kernel-certified geometric family;
broader coverage remains open.
No further configuration or certificate dependency is removed.

## A complete recursive ladder family

`CappedLadderRotation` computes the actual faces at every width `m ≥ 1`,
including the distinct parallel end edges, and proves the spherical class,
connectedness, two-sidedness and a spanning face. `CappedLadderEndReduction`
deletes an end vertex pair and sews exactly its exposed rail darts. The
retained-dart equivalence identifies this operation with the preceding ladder;
intact edges and rotations stay fixed. The expanded graph loses six vertices.

Every arbitrary smaller target Tait witness first undergoes the physical
face-phase repair. All initial cross colours survive; polygon colours can
change. Reconstruction uses the actual terminal source witness and preserves
its whole retained-star view. `CappedLadderFamilyGSLT` recursively constructs
all widths from the two-vertex, three-edge base, with compatible witnesses
at every step. The reverse paths terminate by their decreasing width rank.
The reverse witness paths concern these constructed compatible states;
the theorem does not fix an arbitrary larger colouring along every reduction.

The [receipt](capped-ladder-measurements.json) records forty-seven audited
roots and 20,288 dependency declarations. Only the standard axioms occur;
complete colouring endpoints, generic Brooks suppliers and saved source colour
words are absent. The small base is excluded from the structural and
arbitrary-input reconstruction roots.

```sh
cd lean/mettapedia
lake build Mettapedia.GraphTheory.FourColor.CappedLadderAudit
```

From the repository root:

```sh
python3 tools/fourcolor/classical/capped_ladder_probe.py --check
```

Independent replay checks twelve geometric widths and 468 retained-dart
sewings. Exhaustive normalized inputs at four small widths give 340 target
colourings, including 300 nontrivial physical repairs. These checks are
separate from the all-width kernel proof. Broader occurrence remains open.
This family is not yet a dependency replacement in the completed classical
assembly: 633 coverage configurations and 629 original certificate
dependencies remain.

## Actual prism-rung recognition at every width

`PrismRungCoordinates` constructs the actual simple spherical prism with two
oppositely ordered rims and literal rung edges. `PrismRungGeometry` classifies
its actual faces at every rim width `n ≥ 3`, proving connectedness, the
spherical equation and two-sided edges. `PrismRungSplice` identifies the
canonical rung deletion and four-dart sewing with the capped ladder of width
`n-1`. Its exact dart and vertex equivalences commute with incidence, edge
flips and vertex rotations. Parallel edges remain distinct throughout.

`PrismRungReduction` consumes the transported smaller geometry and connected
original exterior in the existing arbitrary-input phase repair and coupled
reconstruction. Every smaller target Tait input admits three region stages;
exactly six expanded vertices disappear. The cross field stays fixed during
normalization. Coupled insertion may switch a component in the original
exterior before restoring the two removed vertices. Complete faithful
construction sweeps receive the reconstructed colouring witnesses.

The [receipt](prism-rung-measurements.json) records thirty-four audited roots
and 24,016 dependency declarations. Complete classical endpoints, generic
Brooks suppliers, saved source colour words and finite family bases are
absent from these roots.

```sh
cd lean/mettapedia
lake build Mettapedia.GraphTheory.FourColor.PrismRungAudit
```

From the repository root:

```sh
python3 tools/fourcolor/classical/prism_rung_probe.py --check
```

Independent replay checks 1,650 retained darts at twenty-two rim widths and
336 normalized target inputs at three small widths. There are 297 nontrivial
physical repairs and 88 original-exterior component repairs. The all-width
theorem is separate from this finite census. It supplies an exact transfer
of a shared structural argument to one actual embedded family, with no new
colour table. Broader occurrence, coverage and complete-assembly integration
remain open; no further configuration or certificate dependency is removed.

## Target colouring choices on parallel seams

The [target diagnostic](adjacent-source-target-kempe-probe.json) exhausts
2,920 target edge-colourings modulo global colour permutation on ten
triangular-prism, cube, pentagonal-prism and hexagonal-prism splice outputs.
Actual parallel edge identities are retained. The exact corner round trip
is checked for every witness, and the 284 coherent states equal the
independently enumerated source-colouring image. Every computed Kempe class
contains such an image. Saved paths lift the normalized search to literal
physical component switches, without applying global colour renamings.

```sh
python3 tools/fourcolor/classical/adjacent_source_target_kempe_probe.py --check
```

This also tests a proposed progress measure: count source vertices whose
three corner observations disagree. Six normalized states, on the two
hexagonal-prism side splices, admit no single Kempe move which strictly
decreases that count. Their saved repair paths still reach coherence.
The test therefore rejects that strict one-step measure in this domain,
while supporting investigation of joint choices and multistep repair.
These are finite program checks. No general Kempe-repair theorem, recursive
domain closure, kernel-certified fixture or catalogue reduction is claimed.

## Complete endpoints

`FourColor.CompositionalComplete.colorable_of_planeDrawing` proves
`SimpleGraph.Colorable 4` for every finite simple graph with an actual
noncrossing path drawing in the plane. The drawing supplies distinct vertex
positions and noncrossing injective edge paths; it contains no colouring or
coverage assumption. Empty and disconnected graphs and isolated vertices
are included.

For the original bridgeless spherical cubic source class,
`CompositionalComplete.supported_source_construction` supplies an exact
construction trace and compatible GSLT colouring witnesses. The companion
`supported_source_sweep` covers any complete valid vertex order. Witnesses
retain literal source vertices, edges and cyclic order. These conclusions
assert successful choices along the whole route.

The complete assembly consumes every catalogue certificate and all seven
arity proofs. Shared semantic charge laws replace 619 independent recursive
computations, including the degree-seven region and degree-eleven transfer
cap. Its audit checks each endpoint's dependencies and rejects the original
unconditional theorem and 511 superseded arity-nine through eleven declarations.
The reference theorem is audited separately. Only `propext`, `Classical.choice`
and `Quot.sound` occur in the audited declarations.

The [dependency receipt replays](dependency-artifact-measurements.json) record
source and compiled-artifact hashes for the adapters and arity-ten presentation.
Those replays reproduce the same proof artifacts; they add no compression credit.

Build instructions are in the
[integration package](../../../lean/fourcolor-classical/README.md).
`complete-assembly-measurements.json` records the source and artifact hashes,
reference replay scope, final gate times and audit results. All 633 configurations
remain. Runtime and artifact-size savings remain unclaimed.

## Data inventory

The [original source guide](https://thomas.math.gatech.edu/FC/ftpinfo.html)
documents the configuration format. Original C programs grant permission for
scholarly-research use; the downloaded configuration and rule files contain no
separate redistribution licence. This directory contains metadata and checks,
not redistributed original source files. The Rocq and Lean snapshots have the
licence notices listed above, which must accompany any reused source.

`inventory.json` records hashes and the reproducible results of
`../classical_source_inventory.py`:

* 633 connected triangulated free completions with an ordered outer ring.
* Ring sizes 6 through 14, with 137 configurations at size 14.
* 249 zero-residual headers and 384 nonzero-residual headers in the original
  data. These are header values, not independently recomputed reducibility.
* 32 published rule labels, expanded to 67 directed machine entries, including
  32 inverse entries.
* Exact agreement of all 633 construction programs, symmetry flags and
  contraction references between the pinned Rocq and Emery sources.
* Agreement of ring sizes between those programs and the original data.

The geometry checks traverse the supplied rotation systems: symmetric simple
adjacency, connectivity, an outer ring, triangular inner faces and Euler
characteristic two. These initial inventory checks do not prove reducibility,
validate discharging, or establish an isomorphism between an original free
completion and its construction program. The separate map comparison below
checks the latter correspondence at the program level.

Given the four pinned source files, reproduce the inventory with:

```sh
python3 tools/fourcolor/classical_source_inventory.py \
  --configurations unavoidable.conf --rules rules \
  --rocq-programs configurations.v --lean-programs Configurations.lean \
  --output inventory.json
```

`configuration_map_isomorphism.py` compares all 633 original free completions
with a finite-array mirror of the pinned Lean decoder. Each saved dart
bijection preserves edge reversal and cyclic order, allowing a global reversal
of orientation. The specified outer ring is preserved up to rotation and
reversal. A second verifier checks cyclic adjacency on the face quotient.
All 384 nonzero-residual contraction edge sets also match under such a
bijection. The 249 zero-residual original records supply no contraction to
compare with the reference's chosen contract.

`configuration-map-isomorphism.json` records the successful comparison of
59,664 darts, the input and decoder hashes, and the saved-witness hash. Negative
controls reject swapped dart images, reversed orientation with an unchanged
mapping, duplicate vertex images, and missing contraction edges. Every saved
witness is read back and checked again. The original data and generated
witness file are supplied separately:

```sh
python3 tools/fourcolor/classical/configuration_map_isomorphism.py \
  --configurations unavoidable.conf \
  --lean-programs lean/externals/fourcolor/FourColor/Configurations.lean \
  --lean-geometry lean/externals/fourcolor/FourColor/CfMap.lean \
  --lean-contract lean/externals/fourcolor/FourColor/CfContract.lean \
  --witnesses configuration-map-witnesses.json \
  --output configuration-map-results.json
```

This is source-fidelity evidence. Equivalence of the finite-array mirror with
the noncomputable Lean decoder is not proved by this program. The comparison
does not establish reducibility, validate discharging or remove a configuration.

## Internal templates and boundary transport

`classify_internal_templates.py` groups the original free completions by the
embedded graph induced by their internal vertices. It retains cyclic order
and permits a single global orientation reversal. The 633 configurations
have 140 internal templates, of which 90 occur more than once. Each saved
witness separately records the boundary contacts, full vertex degrees and
original contraction edges. Those data are not identified by template equality.

The classifier checks its dart bijections after writing and reading them back.
Five corruptions of each witness are rejected. `verify_internal_templates.py`
independently enumerates vertex graph isomorphisms with NetworkX, then checks
the cyclic neighbour orders. Its 633 within-class and 9,730 between-class
comparisons reproduce the partition without reading the saved dart witnesses.

The smallest repeated template is the four-vertex diamond. Its members are
configurations 1, 2 and 4, with ring sizes 6, 7 and 8. A bounded transport test
replaces a boundary colour `c` by adjacent distinct colours `a, b` satisfying
`a XOR b = c`. This is the local Tait relation at a cubic star. For each of
the pairs 1 to 2 and 2 to 4, the test tries every source port and every cyclic
rotation and reflection of the target support.

None of the 196 star images is contained in the target support. Even the closest
images contain 60 and 222 colourings absent from the target, respectively.
A separate backtracking search on the original free completions reconstructs all three boundary
supports, using four vertex colours and their nonzero XOR differences around
the ring. These agree with the stored supports, up to boundary orientation.
The three support sizes are 96, 234 and 486.

The weaker, existential transport condition does succeed: each pair has four
fixed attachment alignments where every source word admits at least one
target-supported branch. `diamond_subdivision_geometry.py` explains this
through actual graph operations. Subdividing the edge of a boundary triangle
and joining the new vertex to its opposite vertex produces configuration 2
from 1, and configuration 4 from 2. Saved isomorphisms preserve cyclic order
and the outer ring; corrupted mappings, orientations and boundary images are
rejected. These catalogue identifications are program checks.

The general colouring result is kernel-checked in
[`BoundaryTriangleSubdivision.lean`](../../../lean/mettapedia/Mettapedia/GraphTheory/FourColor/BoundaryTriangleSubdivision.lean).
Every old colouring extends, preserving all retained vertices. When the three
chosen vertices form a triangle, the new vertex has exactly one available
colour. This gives a bijection onto the target colourings which still
distinguish the deleted edge's endpoints, and an exact counting consequence.
Its GSLT step presentation carries no assumed colouring; the route semantics
constructs compatible witnesses from an explicit starting colouring.

The graph theorem assumes no embedding. Using it as a planar boundary
operation additionally needs the specified boundary face. It does not show
that an arbitrary exterior supplies compatible new boundary colours or Kempe
choices. Consequently it does not replace the family's reducibility checks.

`internal-template-probe.json` records the source and program hashes, timings,
controls and scope of the finite probes. `triangle-subdivision-measurements.json`
records the separate Lean gate and axiom audit. The template
count does not count reducibility proofs, and the failed star inclusion does
not refute a uniform diamond-family theorem or other ways of choosing compatible
colourings. This experiment removes no configuration or independent proof check.

The later [boundary-split result](../../../papers/benxiv/fourcolor-compositional/diamond-example/README.md)
uses a different direction. Splitting a Kempe-closed exterior relation remains
Kempe-closed, and repair descends when successful graph colourings reconstruct
after collapse. Configuration 2's retained rank certificate now supplies both
its own repair and configuration 1's through that law. Together with the
separate configuration-4 joint repair, this leaves 631 reference certificate
dependencies in the complete proof. All 633 catalogue entries remain.
`diamond-split-measurements.json` records the source hashes, gates, dependency
audit and costs; a common core repair rule covering all three diamonds remains open.

`audit_diamond_ear_family.py` checks a different operation: attach a fresh
vertex to the ends of a retained boundary edge. It independently checks 4,652
chromogram merges and enumerates complete colourings for the first three ears
on each diamond core. `diamond-ear-probe.json` records these nine graph cases.
The general Lean result covers arbitrary finite repetitions at the first
boundary edge, retaining the joint relation and reconstructing actual GSLT
colouring histories. `diamond-ear-measurements.json` records its twelve-root
audit and kernel costs. This is a contextual family theorem; it introduces no
new core repair, removes no further certificate and proves no coverage claim.

```sh
python3 tools/fourcolor/classical/audit_diamond_ear_family.py \
  --output diamond-ear-probe.json
```

With the original configuration file and the pinned reference's generated
`cpc.py` inputs, reproduce the results with Python 3.9 or newer. The independent
template verifier also requires NetworkX (the recorded run used version 2.4).

```sh
python3 tools/fourcolor/classical/classify_internal_templates.py \
  --configurations unavoidable.conf --output internal-templates.json
python3 tools/fourcolor/classical/verify_internal_templates.py \
  --configurations unavoidable.conf --classification internal-templates.json \
  --output internal-templates-check.json
python3 tools/fourcolor/classical/probe_diamond_star.py \
  --configurations unavoidable.conf --inputs generated-inputs \
  --output diamond-star-results.json
python3 tools/fourcolor/classical/diamond_subdivision_geometry.py \
  --configurations unavoidable.conf --output diamond-subdivision-results.json
```

The Lean audit checks five roots, their named mathematical dependencies and
their axiom sets. From `lean/mettapedia`, reproduce it with:

```sh
lake build Mettapedia.GraphTheory.FourColor.BoundaryTriangleSubdivisionAudit
```

The omitted target colourings matter for reducibility. The exact finite
Kempe-closure test in `probe_diamond_kempe.py` considers every balanced
chromogram, all six colour permutations and all proper zero-sum traces at
rings 6–8. Restricting the seven-port target to the 132 words generated from
the preceding support leaves 132 contract traces in a disjoint Kempe-closed
set. Continuing only that branch to ring 8 leaves all 108 contract traces
uncovered. Saved closed-set witnesses are checked again after serialization;
nine deliberately corrupted witnesses are rejected. These are abstract closed
predicates, not claimed to be realizable planar exteriors. The Kempe coclosures
of the full original supports cover all contract traces in these three examples.

[`BoundaryTriangleAlternatives.lean`](../../../lean/mettapedia/Mettapedia/GraphTheory/FourColor/BoundaryTriangleAlternatives.lean)
provides the complete colouring decomposition. A target colouring either
distinguishes the deleted edge's endpoints, or identifies them. In the latter
case it comes from the contracted graph and a fresh colour avoiding the merged
vertex and the opposite triangle vertex. There are exactly two such fresh
colours. Both branches give an explicit disjoint-sum equivalence, preserving
any further constraint on the target colouring. For a finite graph, the target
colouring count is the old count plus twice the contracted count.

The separate program `diamond_coloring_alternatives.py` checks these branches
on the original embedded diamond instances. It independently enumerates the
old, contracted and target graphs, and compares the actual colouring sets.
With one vertex fixed to colour zero, the results are:

| Subdivision | Old colourings | Contracted colourings | Target colourings | Boundary supports: distinct / equal endpoints |
| --- | ---: | ---: | ---: | ---: |
| 1 to 2 | 144 | 54 | 252 | 132 / 102 |
| 2 to 4 | 252 | 150 | 552 | 246 / 240 |

The support unions recover all 234 and 486 target words. This identifies the
missing alternative without claiming that either branch alone always succeeds.
The general equivalence and contextual theorem are kernel-checked; the
catalogue instantiations remain program checks. Neither replaces a reducibility
check. `diamond-kempe-probe.json` and `triangle-alternatives-measurements.json`
record the two kinds of evidence separately.

```sh
python3 tools/fourcolor/classical/probe_diamond_kempe.py \
  --inputs generated-inputs --output diamond-kempe-results.json \
  --witnesses diamond-kempe-witnesses.json
python3 tools/fourcolor/classical/diamond_coloring_alternatives.py \
  --configurations unavoidable.conf --geometry diamond-subdivision-results.json \
  --inputs generated-inputs --output diamond-alternatives-results.json
```

From `lean/mettapedia`, the audit checks four roots and their dependencies:

```sh
lake build Mettapedia.GraphTheory.FourColor.BoundaryTriangleAlternativesAudit
```

## What the compositional bridge must preserve

Configuration programs already exist in the reference proof. Encoding their
syntax as graph operations is only the beginning. The useful adapters must
preserve actual darts, cyclic order, boundary traces, planarity hypotheses and
colouring witnesses. C-reducibility permits recolouring the exterior; keeping
every exterior colouring fixed would strengthen the required theorem beyond
what the classical proof supplies.

## Kernel pilot

The pinned Emery source passed the following fresh certificate checks on Lean
4.34.0-rc2 with Mathlib `85e3a25e006c35636f0e53b0e9296caca2685bc0`.
`pilot-measurements.json` records generated-source hashes, exact theorem names,
compiler options, artifact sizes and measurement scope.

| Configuration (one-based) | Ring | Checker | Frontend seconds | Peak RSS (GiB) |
| --- | --- | --- | ---: | ---: |
| 1, Birkhoff diamond | 6 | Bulk | 2.85 | 2.35 |
| 4 | 8 | Bulk with contraction | 3.19 | 2.35 |
| 9 | 10 | Bulk with contraction | 3.36 | 2.37 |
| 20 | 12 | Bulk with contraction | 7.40 | 2.53 |
| 110 | 14 | Bulk with contraction | 22.49 | 4.01 |
| 34 | 10 | Bulk plus residual certificate | 6.22 | 2.39 |

The reference expresses every result as C-reducibility. For configurations
that are already D-reducible it supplies an arbitrary valid contraction; the
bulk/residual checker distinction is therefore different from D/C-reducibility.

These times include elaboration, kernel checking and proof serialization, with
dependencies already built. They exclude native C output. A normal Lake build
of the ring-14 sample took 527.6 seconds including C generation; a replay
without `-c` took 22.5 seconds. C emission is unnecessary for these certificate
theorems. The reference project's build pool likewise omits it.

All six reducibility roots use only `propext`, `Classical.choice` and
`Quot.sound`. An audit of 8,284 imported public `FourColor` declarations found
no other axioms. The conditional real-plane theorem and the bulk and residual
checker soundness theorems also passed. This pilot does not reproduce all 633
configurations, the discharging presentations or the unconditional theorem.
The largest residual checks are outside this initial ladder; extrapolating from
the diamond alone would understate their cost. The subsequent reconstruction
pilot below adds a large residual configuration and a discharging sample.

The generators used were the reference's `tools/cpc.py`, `tools/planes.c`,
`tools/residual.c`, `scripts/gen_bulk_jobs.py`, `scripts/gen_maskc_jobs.py` and
`scripts/gen_hybt_jobs.py`. Their output is untrusted input to the Lean
checkers. The generated modules use the reference's packed natural-number
encoding and `decide +kernel`. Compilation required one compatibility edit:
`Mathlib.Basic.Denumerable` becomes `Mathlib.Logic.Denumerable` in
`FourColor/Finitize.lean`. No proof body changed.

Full replay instructions are provided by the pinned reference's `build.sh`
and `scripts/build_pool.py`; the generated certificate files are deliberately
absent from its Git repository. Retain its licence and attribution notices
when reusing source. The dependency revision and compatibility edit above
must be recorded when comparing these measurements with upstream results.

The checked audit sources are retained in `audit/`. In a prepared reference
checkout, `PilotAudit.lean` belongs at `FourColor/PilotAudit.lean` and
`CompleteAudit.lean` at `FourColor/Pilot/CompleteAudit.lean`. The latter imports
the five separately generated bulk modules at `FourColor/Pilot/CfgNNN.lean`
and the residual module at `FourColor/Bulk/Cfg/Hyb033.lean`. Module indices are
zero-based, as in the measured theorem names. These audit files belong to the
reference checkout's dependency environment, not the main library's import
graph.

## Compositional integration

The adapter sources now live in the
[`lean/fourcolor-classical`](../../../lean/fourcolor-classical/README.md)
integration package, which depends on the pinned reference and the existing
Mettapedia library. Its default target checks the adapters without generating
native C code for certificate proofs. The package's LICENSE retains the
reference's MIT notice and Gonthier/Werner attribution.

| Module | Checked obligation |
| --- | --- |
| `CompatibleTraces` | A supplied contract colouring gives matching traces on a configuration and its actual exterior |
| `PatchWitness` | An explicit glued colour function reads back the two supplied assignments, after a constant colour shift on the disk |
| `EmbeddedReconstruction` | The matching assignments remain data at the middle interface of a GSLT reconstruction route |
| `Config4Reconstruction` | The route consumes configuration 4's actual ring-eight certificate and proved decoded-map geometry |
| `ClassicalAssembly` | The conditional real-plane theorem consumes witness reconstruction for every fitted catalogue entry, with the reference's discharging obligations retained |
| `HypermapDictionary` | The two hypermap presentations agree on permutations, components and planarity on the same finite dart type |
| `HypermapTransport` | Exact relabelling preserves the hypermap and its colourings, allowing finite dart carriers in any universe |
| `SourceTait` | Classical face colours descend to literal Tait edge colours and supply compatible witnesses along exact source construction traces |
| `PairChargeTransport` | Paired semantic bounds survive reflection and exchange of endpoints, with the part and offset transported together |
| `GraphColoringBridge` | Colours on actual graph darts descend to Mathlib vertex colourings, using vertexwise cyclicity and preserving every supplied dart colour |
| `HubcapOrbit` | Equal rotated boundary inputs and equal bounds share a checker certificate |
| `PeriodicHubcap` | Two representative checks close the same ten-position discharging case as the reference's `f10_128` |
| `HalfTurnHubcap` | Five representatives close `f10_242` by the same orbit lemma, using its period-five boundary |
| `ChargeBound` | Checker results become semantic charge bounds, transport through reflection, and compose around a hub |
| `ReflectedHubcap` | Three representatives close the same `f10_242` part, combining rotation and semantic reflection |
| `HubcapCharges` | Arbitrary integer charges obey the weighted-cover inequality; semantic single-edge and paired-edge bounds assemble a successful hubcap |
| `NearestRegions` | Compact sites with connected exclusive cores have connected strict nearest regions in any real normed space |
| `CompactPlaneMap` | A two-site contact is non-corner map adjacency, and map colours transfer to graph colours |
| `PlaneDrawing` | Actual noncrossing injective paths construct all the compact-site hypotheses, including isolated vertices |
| `OrbitAssembly` | The complete arity-ten presentation supplies a coverage input to the reconstruction-based assembly, using the shared periodic certificate |
| `Orbit11Assembly` | The shared arity-eleven presentation composes with the arity-ten proof, leaving five arities and reducibility explicit in both colouring endpoints |
| `Orbit9Assembly` | The shared arity-nine presentation joins the other two, leaving arities five through eight and reducibility explicit in both colouring endpoints |
| `BridgeAudit` | The imported reference and GSLT declarations use only the three permitted axioms |

The operational sequence is:

```text
supplied contract colouring
    -> selected disk and exterior assignments with matching traces
    -> explicit colouring of the ambient map
```

The middle state contains both colour functions, their colouring proofs, and
their boundary compatibility. Gluing preserves the selected exterior exactly;
the disk is shifted by a constant colour to align the boundary. The selected
exterior can differ from the original contract assignment. Selection uses
classical choice and the reference's Kempe-closure existence argument. This
does not extract an executable sequence of Kempe moves.

The reconstruction consumes the reference's embeddability, embedding, planarity,
plainness, bridgelessness, connectivity, cubicity, Birkhoff-ring and pentagonal
hypotheses. It does not assume a minimal counterexample or invoke the final
Four Colour theorem. The configuration consumer supplies its own checked
reducibility and embeddability; the surrounding map and contract colouring
remain inputs. Unavoidability and strict reduction supply are separate.

`ClassicalAssembly.fourColorTheorem_of_checks` connects the reconstruction to
the main argument. Minimality supplies a contract colouring; the explicit
reconstructed assignment contradicts noncolourability. This replaces the
reference's terminal embedding argument inside the quiz-tree soundness proof.
The resulting real-plane theorem still assumes all 633 reducibility results
and the seven discharging presentation results. It does not invoke the
reference's already assembled conditional or unconditional theorem.

The hypermap dictionary is an equivalence on a fixed finite dart type, not a
bijection between arbitrary hypermaps and labelled rotation systems. Its
planarity proof explicitly handles the differing Euler conventions and the
reference's natural-number genus. The path-drawing endpoint below supplies a
separate connection to the standard finite planar-graph statement.

`HypermapTransport` preserves components, face cycles, planarity and actual
colour assignments under an arbitrary dart equivalence. Relabelling through
`Fin` permits the reference's universe-zero assembly to colour any finite
dart carrier. `SourceTait` then proves the source spherical map's reference
hypotheses and converts its face colouring into a Tait colouring on the
original edge carrier. The exact formula at a dart is the Klein-group sum
of the colours on its two face sides, followed by a fixed palette embedding.
The existing dart-colouring adapter handles parallel edges.

The source construction theorem now has a consumer:
`OrbitAssembly.supported_source_construction_of_checks` supplies an exact
geometric construction trace and compatible GSLT colouring witnesses for
every map in the source class. Every complete valid vertex sweep also has
support. These statements choose compatible assignments; they do not assert
that an arbitrary partial colouring extends. Their remaining inputs are the
same reducibility and six presentation obligations as the other assembly
endpoints. `source-tait-measurements.json` records the bridge and its audits.

`GraphColoringBridge.colorable_of_checks` gives `G.Colorable 4` for a finite
simple graph with the existing graph-backed rotation data, vertexwise cyclicity,
and hypermap planarity, conditional on the same catalogue and presentation
checks. The proof colours the dual hypermap and reads back the node colours.
It uses the original graph's literal darts: edge reversal swaps their endpoints,
and the node orbits are exactly the nonempty fibers over vertices. Merely
preserving a vertex label would be too weak; the single-cycle condition is
proved to supply the missing implication.

The readback keeps the supplied colour at every dart and assigns zero to
isolated vertices. Its generic form admits an empty dart set and requires no
connectedness or cubicity hypothesis. A converse pulls vertex colourings back
to dart colourings. This is a bridge between colouring representations; it
does not yet construct a planar rotation from an arbitrary topological graph
embedding.

`PlaneDrawing.colorable` takes the other route: from actual embedded paths to
compact half-edge sites, then to a simple plane map, and finally back to colours
on the original vertices. It assumes the plane-map Four Colour theorem and
constructs every intermediate geometric object. Its arc conditions express
distinct vertices, injective paths with the specified endpoints, reversal,
and the absence of vertex/interior and different-edge/interior crossings.
`OrbitAssembly.colorable_of_planeDrawing` supplies the plane-map theorem from
the conditional compositional assembly. The map may have additional
adjacencies; the proof establishes preservation of all original graph edges.
`plane-drawing-measurements.json` records the bridge's source hashes, checks,
axioms and remaining assembly hypotheses.

To replay the adapters, prepare the pinned reference with the dependency
revisions above and build Mettapedia's imported GSLT, graph and hypermap modules.
The plane drawing adapter requires `FourColor.RealPlaneMathlib` alongside the
main reference assembly. Include the generated ring-eight group
`FourColor.Bulk.Cfg.Grp08_00`, `FourColor.Bulk.Cfg.Hyb218`, and
`FourColor.Present7Chk85`, together with `FourColor.Present10Defs` for the
periodic discharging consumer.
The following directory names are example input and output locations:

```sh
python3 tools/fourcolor/classical/replay_adapters.py \
  --reference reference-4ct --mettapedia lean/mettapedia \
  --reference-artifacts reference-artifacts --output adapter-build
```

The script checks the reference revision and common toolchain, compiles the
thirty-seven adapter, prerequisite and audit modules plus the package root
without native C emission, and runs
the axiom audit. It records source hashes, exit statuses and wall times. Its
default output is a dedicated directory; the package target instead writes the
proof artifacts to the package's ordinary build directory. It does not generate
or check the whole classical catalogue.

The earlier adapter replay, before the path-drawing bridge, covered 16,409 imported
public declarations and found only `propext`, `Classical.choice` and `Quot.sound`.
`reconstruction-measurements.json` records the exact source hashes and results.
The additional kernel measurements were:

| Check | Frontend seconds | Peak RSS (GiB) |
| --- | ---: | ---: |
| All five ring-eight configurations, reference group | 6.11 | 2.37 |
| Configuration 219, ring 14, all nine certificate modules combined | 1,644.56 | 19.97 maximum across modules |
| Discharging definitions `Present7Defs` | 24.65 | 2.78 |
| Discharging check module `Present7Chk85` | 244.33 | 7.27 |

The configuration theorem is `FourColor.Bulk.Hyb218.reducible`. The discharging
sample checks one module of the arity-seven presentation; it is not the whole
presentation or the unavoidability theorem. The unconditional reference root
has not yet been reproduced by these measurements.

## Compression ledger

The first checked local compression is the periodic case `f10_128`: ten
independent discharging computations become two representative computations,
plus a finite check of their boundary-input equalities. The general orbit
lemma assembles the full hubcap, and `PeriodicHubcap.succeeds` closes the
actual part using discharging soundness. It does not import the reference's
ten check theorems.

The second case, `f10_242`, has period five. `HalfTurnHubcap.succeeds` uses the
same generic theorem to replace its ten checks by five representatives, with
a separate check of the complete rotated inputs. Its measurement record is
`half-turn-hubcap-measurements.json`. This is an intermediate comparison:
`ReflectedHubcap.succeeds` now uses only three representatives. The generic
`ChargeBound.reflect` transports the actual charge inequality through the
reference's mirror map. `ChargeBound.successful_of_bounds` composes the
individual inequalities around the hub. The coverage proof consumes this
semantic certificate directly, without importing `HalfTurnHubcap` or
asserting that the Boolean checker is reflection invariant. The current
measurements are in `reflected-hubcap-measurements.json`.

`HubcapCharges` generalizes the reference's weighted-cover argument to
arbitrary integer charges. Single-edge and paired-edge semantic bounds can
therefore be combined regardless of whether they came directly from the
checker or through transport. The reference's cover data and split trees
remain the same. `semantic_hubcaps.py` applies this theorem to 21 further
arity-ten hubcaps. `PairChargeTransport` additionally transports paired
bounds through reflection and exchange of endpoints. The part and the
relative offset both transform; reflecting only the part would be unsound.
Together the single-edge and paired transports reduce these 188 independent
checks to 121, with a kernel-checked part identity for each of the 67
replacements. The three paired replacements occur in `f10_835`, `f10_951`
and `f10_998`; `paired-charge-measurements.json` records their consumers.

All these replacements are consumed by the complete arity-ten presentation
and the conditional `OrbitAssembly` endpoint. Its 2,580 explicit hubcap checker
obligations become 2,498, with 69 separate finite checks classifying or
identifying boundary inputs. These are counts of independent checker proof obligations, not
all reductions performed by the kernel. All 633 configurations remain.
The complete `CompositionalComplete` endpoints consume this result and the
additional arity-nine and arity-eleven sharing: 506 independent computations
are replaced across those arities, with 187 finite input identities counted
separately. The degree-seven laws add 113 further recursive-check replacements
and retain nine part-inclusion checks.
Fewer separate checks, fewer distinct arguments, and a smaller unavoidable
set are different results. Removing a configuration from the unavoidable set
also requires a new coverage proof.

`periodic-hubcap-measurements.json` compares the original ten-check fragment
with the replacement and records the shared lemma's separate cost. This small
example does not establish a runtime or artifact-size improvement. The new
generic proof has overhead; the measured result is the reduction in independent
discharging computations and its checked local consumer.

`orbit_presentation.py` reconstructs fifteen modules of the arity-ten coverage
proof, checking exact hashes for all input checker sources and definitions.
It changes import names and namespaces, removes the
twenty declarations `c10_128_1` through `c10_128_10` and `c10_242_1` through
`c10_242_10`. It replaces the first combining proof with `PeriodicHubcap.fit`,
removes `f10_242`, and replaces its sole consuming hubcap step with
`ReflectedHubcap.succeeds`. The additional 21 hubcaps retain representative
checks and convert their combining theorems to semantic certificates.
Each consuming step invokes `Hubcap.succeeds` with the original cover.
Unaffected proof bodies are retained. The generated source includes the
reference's licence and attribution. The final audits check the axiom set,
follow proof dependencies through every replacement and the explicit colouring
reconstruction, and reject all 87 superseded check declarations and the original
`exclude10` theorem. `semantic-hubcap-measurements.json` records the weighted-cover
theorem and the earlier single-edge sharing across all 21 consumers;
`paired-charge-measurements.json` records the paired extension, and
`orbit-presentation-measurements.json` records the coverage build.

The audit also follows the finite graph endpoint
`OrbitAssembly.colorable_of_planeDrawing`. Its geometric bridge constructs
compact half-edge sites and connected nearest-site regions from injective
noncrossing paths in the real plane. Thus the colouring conclusion concerns
the original simple graph, with no supplied rotation or colouring hypothesis.
The plane-drawing measurement record documents this bridge separately from
compression; it removes a representation obligation, not a catalogue entry.

After the adapter gate and the arity-ten reference checker modules are built:

```sh
cd lean/fourcolor-classical
lake build kernelOrbitPresentation
```

The generated source and compilation receipts are in `.lake/orbit-audit`.
`orbit-presentation-measurements.json` records the corresponding source hashes,
frontend times and artifact sizes. Compilation uses the ordinary Lean kernel
and emits no native C code. This integration establishes consumption of the
shared certificate; it does not establish a runtime or artifact-size saving.

The arity-eleven target reuses the same semantic reflection theorem in thirteen
hubcaps. Their 140 independent computations become 78, with 62 separately
checked identities of complete boundary inputs. The whole arity-eleven
presentation changes from 571 to 509 independent checks. `Orbit11Assembly`
composes it with the shared arity-ten presentation: together they replace 144
checks, changing 3,151 to 3,007, plus 131 finite identity/classification checks.
The audit follows both the finite graph and exact source-construction endpoints,
requires every selected hubcap, and excludes all replaced check declarations.
The remaining hypotheses are reducibility and arities five through nine.

With `Present11Defs`, the adapters and the shared arity-ten presentation prepared:

```sh
cd lean/fourcolor-classical
lake build kernelOrbit11Presentation
```

`orbit11-presentation-sources.json` pins the nine reference presentation sources
and their part definitions. `orbit11-presentation-measurements.json` records
the checked replacements, generated-source hashes, compiler options, frontend
times and artifacts. The target retains the original covers and split trees.
No configuration is removed, and no runtime or artifact-size saving is credited.

The arity-nine target shares 32 further hubcaps. Their 237 independent checks
become 150: semantic reflection replaces 70 single-charge checks, and reflection
or exchange of endpoints replaces 17 paired-charge checks. Each replacement
checks the complete boundary input and, for a pair, its relative offset.
`Orbit9Assembly` composes all three presentations. Together their 11,363
independent checker obligations become 11,132, with 218 separate finite
identity/classification checks. Reducibility and arities five through eight
remain explicit inputs; all 633 configurations remain.

With the adapters, shared arities ten and eleven, and the reference arity-nine
artifacts prepared:

```sh
cd lean/fourcolor-classical
lake build kernelOrbit9Presentation
```

`shared_presentation.py` rebuilds the dependency cone of the modified checks:
35 presentation modules, followed by the assembly and audit. It imports the
other 57 presentation modules unchanged. The 93 input sources are pinned in
`orbit9-presentation-sources.json`; generated sources and receipts are written
to `.lake/orbit9-audit`. The audit requires both colouring endpoints to consume
every selected hubcap, rejects the original three coverage roots and all 236
superseded checker declarations, and checks the permitted axioms.
`orbit9-presentation-measurements.json` records the successful replay of all
37 modules: 760.098 summed frontend seconds and 4,134 MiB sampled peak
individual Lean RSS. Source and artifact hashes were verified before installing
the checked outputs in the package. No runtime or artifact-size saving is claimed.

`reflection_candidates.py` searches the pinned single-edge queries for pairs
with equal bounds and reflected full input parts. It finds 450 possible
additional identifications beyond exact-input equality. All 70 arity-nine,
66 arity-ten and 62 arity-eleven identifications have checked consumers;
the remaining 252 are candidates.
Only consumed, kernel-checked applications enter the compression ledger.
Dual-edge reflection is outside this search. Replay it with:

```sh
python3 tools/fourcolor/classical/reflection_candidates.py \
  --reference lean/externals/fourcolor --output reflection-results.json
```

`paired_charge_candidates.py` searches paired queries under reflection and
exchange of endpoints. It finds 91 additional matches beyond exact-input
equality, including the three arity-ten replacements consumed above. The
17 arity-nine matches also have checked consumers. The other 71 remain
candidates, including some that cross hubcaps. Equal bounds
and complete part data are required. This inventory is a program search;
each credited application separately checks its identity and semantic proof
in Lean.

```sh
python3 tools/fourcolor/classical/paired_charge_candidates.py \
  --reference lean/externals/fourcolor --output paired-charge-results.json
```

`compression-ledger.json` keeps the baseline and credited changes separate.
The first bounded experiment tested whether two configurations could share a
bulk certificate built from their common colourings. For each pair, the base
was the intersection of their boundary supports, and the demand was the union
of their contraction supports. The second configuration was tested in every
cyclic rotation and reflection, after closing both supports under colour
permutations.

The program checked all 9,964 pair alignments at ring sizes 8, 9 and 10. None
closed under the reference's bulk certificate rule. The smallest remaining
demand was 49 orbits for configurations 19 and 48 (one-based), both at ring 10.
The stronger reference residual search also left contract traces unresolved
for that pair. These results rule out this particular sharing experiment;
they do not prove that the configurations cannot share a different certificate,
or that either configuration is not reducible.

The separate comparison of all 633 stored supports found no same-ring
inclusions in their original boundary order. That comparison did not search
all boundary orientations. The shared-certificate search did search all
orientations, but only at the three ring sizes above.

`common-support-probe.json` records the input manifest hash, controls, trial
counts and scope. The positive control closed the support of configuration 3;
the same demand with an empty base left 101 orbits. A second implementation
reproduced every trial's support sizes and residual count. All of this is
program evidence, not a kernel-checked obstruction theorem. The experiment
earns zero compression credit.

After generating the pinned reference's `cpc.py` inputs and compiling its
`tools/planes.c`, reproduce the pair search with:

```sh
python3 tools/fourcolor/classical/probe_common_support.py \
  --inputs generated-inputs --planes reference-tools/planes \
  --output common-support-results.json
```

The default rings reproduce the measured search. The output includes every
trial and all input hashes; configuration indices in the JSON are zero-based.

## Bounded disk replacement search

The bounded diamond disk-replacement search is reproduced with:

```sh
python3 tools/fourcolor/classical/probe_diamond_disk_replacements.py \
  --output diamond-disk-replacement-results.json
```

`diamond-disk-replacement-probe.json` records 90,651 generated triangulated
disks with the same eight boundary vertices and zero through three interior
vertices. For configuration 4 and the first longer fan, each candidate has an
actual colouring in the target's fixed Kempe-closed obstruction. Every witness
is checked on the candidate graph. The program independently checks disk
incidences, vertex links and closure under flips; twelve negative controls
reject corrupted evidence. Candidate and witness streams have deterministic
digests. The complete flip component of each seed is enumerated, but a theorem
identifying those components with all embedded disks is outside the result.
This is program evidence, earns no compression credit, and leaves boundary
identifications and joint relations between replacement choices untested.

## Reusable semantics audit

`audit/ReusableSemanticsAudit.lean` follows thirteen roots through 11,486
declarations in their combined dependency closure. It checks their axiom sets
and required links to witness composition, literal graph decoding, boundary
colouring transport, counting, and the actual MeTTa premise engine. All roots
use only `propext`, `Classical.choice` and `Quot.sound`.

The counting theorem obtains matrix multiplication from a bijection of
colouring witnesses. The MeTTa consumer preserves possible final bindings
when a repeated freshness condition is removed inside any serial context;
it does not claim preservation of answer order or multiplicity. Graph
representation conversion transports an existing colouring. This is separate
from establishing that every planar graph has a colouring.

After dependency preparation, the audit took 4.726 seconds with a maximum RSS
of 3,551,556 KiB. `reusable-semantics-measurements.json` records the source and
artifact hashes, roots, axiom sets and measurement scope. This audit does not
rebuild every dependency, inspect unrelated imported declarations, or earn
compression credit. Reproduce it from `lean/mettapedia` with:

```sh
lake build \
  Mettapedia.GraphTheory.FourColor.OpenTangleWitnessComposition \
  Mettapedia.GraphTheory.FourColor.SourceConstructionGSLT \
  Mettapedia.GraphTheory.Representation.ColoringTransport \
  Mettapedia.GraphTheory.Representation.MatrixOperationalTranslation \
  Mettapedia.OSLF.MeTTaIL.PremiseRouteSemantics
lake env lean ../../tools/fourcolor/classical/audit/ReusableSemanticsAudit.lean
```

## Shared diamond joint-profile certificate

`generate_diamond_profile_certificate.py` reconstructs the literal configuration
1, 2 and 4 graphs, independently enumerates their ordinary colourings, and
searches for Kempe descent ranked by joint available-colour sets and boundary
length. It generates short flat string records for a separate Lean check:

```sh
python3 tools/fourcolor/classical/generate_diamond_profile_certificate.py \
  --lean-output lean/fourcolor-classical/MettapediaFourColor/DiamondProfileData.lean \
  --report tools/fourcolor/classical/diamond-profile-candidate.json
```

The program report is candidate evidence. The kernel-checked consumer and its
integration receipts are recorded in `diamond-profile-measurements.json`.
There are 92 ranked profile types, 236 trace representatives and 291 answer
references. All 183 proper six-port traces, all 546 proper seven-port traces,
and all 108 inputs of the eight-port joint contract are covered. The eight-port
certificate covers 684 traces in total; it does not claim to cover every
repairable trace.

The generator first tests a uniform single-chord exchange: after choosing the
fixed colour and anchor, every opposite-parity active partner must give a
lower-ranked profile. The Lean theorem `KempeChordExchange.answer_exists`
proves coverage for arbitrary boundary length. It handles 11, 45 and 15
nonterminal representatives in the three cores. The coupled two-ear rule then
handles 4, 7 and 13 more. `KempeChordMasks.recolor_matches` transports any
compatible active mask through the same exterior, reinserting fixed-colour
ports. The separate finite `six_checked` theorem supplies two disjoint cyclic
ears for every balanced six-active-port skeleton. Either ear or both may be
exchanged, so their joint choice is retained. There are nine local ear-pair
classifications per consumer, 216 in total; finite ranks and target references
also remain. Joint anchor projection handles the last five states in
configuration 4. It retains only the complete masks seen at two or three
selected anchors, including shared chords, then permits one mask or the union
of two. Generic `KempeAnchorProjection.labels_paired` and `paired_or` prove
reconstruction through the same exterior at arbitrary boundary length.
The three concrete patterns have 7, 10 and 10 distinct signatures at eight
active ports; their five uses retain 44 local classifications. The classifier
still generates balanced unsigned skeletons and identifies equal projections.
No byte, runtime or net primitive-check reduction is claimed.

The generator independently checks each chosen structural step against every
matching chromogram. The ninth base-36 word-record digit is 1--8 for a chord
anchor plus one, 9 for coupled ears, A--C for joint anchor patterns, or zero for
a terminal. `structural_counts`, `coupled_counts` and `anchor_counts` check the
consumer counts. `zero_terminal` excludes a residual finite-cover branch.
No additional whole configuration certificate or catalogue entry is removed.

The ranked-answer principle is reused from the reference development. The
local proof no longer depends on the original `coversRec` checker or its
soundness theorem; projected classifications, target references and ranks
remain explicit finite data. Actual terminal graph witnesses use the shared diamond
summary. Ordered-ring transport and the reference contract decoder connect
the result to strict reduction in the complete proof. The complete endpoint
audit excludes the original configuration 1, 2, 3 and 4 certificates; 629 original
certificates and all 633 configurations remain. Short records avoid repeatedly
decoding the whole data stream during kernel evaluation. This encoding change
is separate from mathematical compression, and no byte or runtime saving over
the reference is claimed.

## Hexagonal seam recognition

`hexagonal_seam_probe.py` constructs the dart involution and vertex rotation
of two literal zigzag rows, reads their face cycles, and checks every seam
permutation at widths two through seven. The recorded 5,912 cases agree with
the general Lean theorem: all seam faces are hexagons exactly for cyclic
translations. The script also constructs closed five-port examples with
pentagonal caps, verifies simple cubic incidence, connectedness and absence
of bridges, and checks explicit Tait colourings. The shifted example has
30 vertices and Euler characteristic two; the noncyclic control has Euler
characteristic zero and an 18-sided face. The control is not a planar
counterexample. These are finite program checks, not Lean certificates.

```sh
python3 tools/fourcolor/classical/hexagonal_seam_probe.py \
  --output hexagonal-seam-probe.json
```

`hexagonal-seam-measurements.json` records the separate Lean proof and audit.
The general result constructs aligned coordinates along arbitrary chains of
recognized oriented rows from their actual hexagonal seam faces. Exact
side-colouring support composition then supplies the existing strict
shore-splice argument, without an assumed common port labelling. The
five-port bound at that checkpoint was 446,403 rows; that step established
geometric alignment. The physical strip reduction below now improves the
bound to four. The facial adapter
derives rotation compatibility from face incidences and alternating retained
degrees. The complete proof still retains 633 configurations and 629 original
configuration certificates. See the [tube guide](../../../papers/benxiv/fourcolor-compositional/tube-example/README.md#recognizing-compatible-seams-in-actual-graphs)
for the exact hypotheses and remaining recognition/coverage obligations.


## Recognized strips and four-ring physical reduction

`hexagonal_strip_probe.py` checks selected complete capped strips with three,
five and seven rows. Nonzero seam shifts accumulate into a literal dart
relabelling preserving both edge reversal and vertex rotation. Five- and
seven-row examples shorten to four, and a colouring is reconstructed with
all 20 exterior edge colours fixed. The report contains explicit witnesses.

```sh
python3 tools/fourcolor/classical/hexagonal_strip_probe.py \
  --output hexagonal-strip-probe.json
```

These finite program checks are separate from the Lean theorem.
`HexagonalTubeAssembly`, `SlabExterior`, `RotationSystemExactTransport` and
`HexagonalTubeReduction` now connect actual recognized strips to the physical
four-ring normal form. A graph-backed vertex-minimal counterexample has at
most four rows in such a five-port strip; no connected-shore premise is added.
The row supply and width hypotheses remain to be justified more broadly.
`hexagonal-strip-measurements.json` records that checkpoint's audit and costs.
No additional classical configuration certificate or catalogue entry is
removed, and no counting equality or executable Kempe procedure is asserted.

## Whole-collar successor construction

`nextRow` in `HexagonalCollar.lean` constructs the next complete row from actual face
traversal around a recognized row. Hexagonal seam faces, distinct candidate
vertices and short output-port faces suffice. The converse identifies the
candidate vertices in every oriented successor, giving an exact criterion.
The joint colouring relation and its interior witnesses compose through the
constructed row. `stopsWithin_three` in `HexagonalCollarProgress.lean` consumes the
four-ring physical reduction: in the pentagon/hexagon class, a minimal
counterexample meets a pentagonal seam face or an actual vertex collision
within three successful extensions of a supplied five-port row.

```sh
python3 tools/fourcolor/classical/hexagonal_collar_probe.py \
  --output hexagonal-collar-probe.json
```

The independent probe tests all 574 simple ten-cycles in seven explicit maps,
in both orientations. It finds 48 alternating rows, 28 constructed hexagonal
successors and 20 pentagonal stops. No collision appears in this sample.
Two Goldberg examples, of 80 and 180 vertices, have no alternating ten-cycle;
these zero-coverage results are included explicitly. `hexagonal-collar-measurements.json`
records the separate Lean audit, exact hypotheses and remaining obligations.
That checkpoint left collision geometry open. The following theorem now
discharges it for hexagonal collars; initial-row supply, pentagonal stops,
other widths and other face sizes remain coverage tasks.


## Hexagonal collar noncollision and finite growth

`HexagonalCollarNoncollision.lean` derives candidate-vertex injectivity from
the existing oriented row, cubic cyclic stars and actual hexagonal seam
faces. A mixed collision would propagate by reflection of the cyclic indices
until edge reversal had a fixed point. `hexagonalNextRow` consequently needs
only the face conditions, and its support theorem reconstructs genuine
compatible colouring witnesses.

`pentagonWithin_card` proves that growth from a recognized row reaches a
pentagonal seam in every finite cubic map with faces of size five or six.
`pentagonWithin_three` consumes physical four-ring reduction to sharpen this
to three extensions at width five in a minimal counterexample. Neither theorem
supplies a reduction at the terminal pentagon or an initial suitable row.

```sh
python3 tools/fourcolor/classical/hexagonal_collar_growth_probe.py \
  --output hexagonal-collar-growth-probe.json
```

The probe follows all 48 recognized oriented starts in seven explicit maps,
checking actual complete boundaries and fresh vertices throughout. Every
history reaches a pentagon; the longest has six extensions. The sharper
three-extension theorem assumes minimal-counterexample status. Two Goldberg
examples have no starting alternating ten-cycle. The kernel audit, exact
hypotheses and costs are recorded in
`hexagonal-collar-noncollision-measurements.json`. No additional classical
certificate or configuration is removed by this geometric result.

## Simple alternating cycles and complete rows

`CycleFrameWalk.lean` constructs the actual simple closed walk of a cyclic
frame. `AlternatingCycleRecognition.lean` then derives connected facial sides,
alternating retained degrees, chordlessness and complete ordered interfaces
from a simple cycle with alternating local turns. The ambient graph is
bridgeless spherical cubic; width is at least two and unused-port faces have
size five or six. Exact joint colouring support is preserved. The constructed
row feeds pentagonal termination and, at width five in a minimal
counterexample, the physical four-ring reduction.

```sh
python3 tools/fourcolor/classical/alternating_cycle_probe.py \
  --output alternating-cycle-probe.json
```

The independent probe inspects every dart/phase orbit of twelve explicit
rotations. It checks 468 simple oriented rows, 1,082 successful extensions
and 468 pentagonal endpoints, retaining eight nonsimple orbits as controls.
Goldberg `GP(n,0)` for `n = 1,...,8` has `12n` simple oriented rows of width
`5n` in these tests. The width-five zero-start examples thus have broader
rows. This finite pattern neither proves universal simplicity nor supplies
a wider-row reduction. `alternating-cycle-measurements.json` records the
separate Lean audit. No original certificate dependency or configuration is
removed by this recognition step.

## Simple lobes when a full orbit is not simple

`AlternatingWalkLobes.lean` proves that any nonbacktracking infinite dart walk
in a finite simple graph contains a contiguous simple cycle segment of length
three through the ambient vertex count. Applied to alternating trajectories,
it preserves every internal step and supplies exact connected facial shores
in bridgeless spherical cubic graphs. Its closing transition is unrestricted;
no tube contract or reduction for that transition is asserted.

```sh
python3 tools/fourcolor/classical/alternating_lobe_probe.py \
  --output alternating-lobe-probe.json
```

The probe replays 137 explicit rotations from `alternating-lobe-fixtures.json`,
without requiring the generator. It inspects all dart/phase orbits and 31,728
first-return segments. Every segment is checked for simplicity and closure;
the shortest in each map is additionally checked for alternating internal
turns, exact facial separation and its pentagon counts. Thirty maps have no
simple complete orbit. The first displayed witness has 30 vertices and orbit
lengths 68, 22, 68, 22. All 164,220 edge subsets of sizes one through four
are checked for cyclic cuts, finding none. An explicit Tait colouring is
verified and retained. Its eleven-edge lobe separates five from seven
pentagons.

The fixtures were generated with plantri 5.5; the source hash and command
are recorded. Generation completeness, minimality of the witness and the
turn/curvature relation are not Lean-certified. This is finite evidence
against universal simple-orbit supply, not against colourability. The general
Lean extraction and facial-separation results have a separate dependency
audit in `alternating-lobe-measurements.json`. A reducible contract for the
closing transition remains open; no catalogue or original-certificate savings
are credited to this result.

## Cycle contraction with a retained seam colour

`CycleSeamTransfer.lean` proves an exact contraction/reconstruction law for
literal cycle tangles at every length at least three. Merging distinct
adjacent nonzero ports adds their Klein colours. A smaller colouring lifts
exactly when its retained seam colour differs from the first old port.
The proof reconstructs actual tangle witnesses and preserves any additional
predicate on that seam. A kernel-checked four-cycle example shows why the
guard cannot be dropped.

```sh
python3 tools/fourcolor/classical/cycle_seam_probe.py \
  --output cycle-seam-probe.json
```

The independent replay checks 6,534 marked cases of lengths three through
seven, including exact deletion and reinsertion of the internal edge
colours. It also verifies the actual C30 colouring and its eleven-edge lobe,
then checks the five rotations having distinct first port colours. These
are program checks, not a Lean embedding adapter. The two-sided port
placement, an exterior operation and strict map reduction remain separate
obligations. `cycle-seam-measurements.json` records the theorem audit; no
additional classical certificate or catalogue savings are claimed.

## Physical lobe seams and a joint pentagonal patch

The equal-port seam operation deletes two adjacent lobe vertices and joins
the two cycle ends and the two exterior ends in the inherited rotation.
Its reconstruction guard requires different colours on the two new edges.
`lobe_seam_repair_probe.py` checks actual geometry, two independent colouring
enumerators, two physical Kempe-switch implementations, and reconstruction.

```sh
python3 tools/fourcolor/classical/lobe_seam_repair_probe.py \
  --output lobe-seam-repair-probe.json
python3 tools/fourcolor/classical/pentagonal_lobe_patch_probe.py \
  --output pentagonal-lobe-patch-probe.json
```

Of 137 supplied rotations, 103 have an odd shortest lobe. All 103 tested
smoothings preserve spherical connected bridgeless geometry and remove two
vertices. Among 59,376 smaller colourings, 348 are trapped away from the
reconstruction guard: 83 maps admit repair from every smaller colouring,
and 20 do not at the chosen seam. C30-plantri-1 has 228 smaller colourings,
96 immediate reconstructions and one Kempe class, with maximum repair
distance two. The first failure, C36-plantri-35, has 18 trapped colourings;
six of its sixteen distinct odd first-return lobes instead admit full repair.
These are finite program results, not a uniform seam theorem.

The larger pentagon-plus-eleven-cycle patch has sixteen cubic internal
vertices and six ports. The second replay extracts its dual disk, verifies
the primal/dual colouring bijection, and recognizes the same ordered disk
in all 29 sampled eleven-lobe cases. It checks 252 colourings and 132 supported
words among 183 proper zero-sum words. Chromogram closure removes unsupported
words in two rounds, 51 → 6 → 0. All fourteen ordered six-leaf tree
replacements fail direct support inclusion.

`PentagonalLobePatch.lean` proves the literal disk's boundary repair for
every Kempe-closed exterior predicate, with actual colouring witnesses.
It retains 22 terminal representatives and nine finite cover checks.
`PentagonalLobePatchAudit.lean` audits four roots / 3,347 dependencies against
the standard axioms and excludes catalogue certificates and the complete
theorem. `PentagonalLobeTangle.lean` reconstructs actual cubic-tangle colourings,
preserves the entire ordered boundary and glues compatible exterior witnesses.
The program compares the exact Lean adjacency, witness data, all forty-eight
darts and every cyclic order against the extracted patch. The original witness
and tangle receipts remain in `pentagonal-lobe-patch-measurements.json`.

`PhysicalKempeBoundary.lean` now proves exact transport from physical
noncrossing component closure to the reference chromogram language. It
reconstructs every answer using a union of the same original components and
has a consumer on embedded spherical six-port cyclic bond boundaries.
`PentagonalLobePhysicalRepair.lean` uses this transport, cubic cut parity and
exact support correspondence to glue the patch starting from any proper
exterior colouring. The seven-root audit checks 21,333 dependencies, only the
standard axioms, and no catalogue certificate or complete theorem.

```sh
python3 tools/fourcolor/classical/pentagonal_lobe_tree_probe.py
```

The new replay tests all fourteen ordered four-vertex trees on each of the
29 extracted sixteen-vertex patches. All 406 replacements are simple,
connected, bridgeless spherical cubic maps with twelve fewer total vertices.
All 29 exhaustively computed exterior supports are reference Kempe-closed.
For C30, all fourteen smaller maps are colourable and their boundary words
belong to the same literal exterior support. These are independent finite
checks; the receipt is `pentagonal-lobe-physical-measurements.json`.

`PentagonalLobeTreeGeometry.lean` now proves the specified path-shaped tree's
geometry in every connected exterior. It has the same ordered face return
and Euler mass as the literal patch. The actual sewn map loses twelve vertices
and six faces, preserves exterior cofaciality, and remains connected,
bridgeless, spherical and cubic. A general boundary-essential replacement
lemma handles the tree's internal bridges. The theorem permits multigraphs.

`PentagonalLobeTreeReduction.lean` restricts a smaller-map colouring and
consumes the physical repair to reconstruct a source colouring, with physical
noncrossing explicit and cubicity inherited from the source. Its minimality
consumer has no dependency on the complete Four Colour theorem or original
catalogue certificates. The new gate is:

```sh
lake build MettapediaFourColor.PentagonalLobeTreeReductionAudit
```

`pentagonal-lobe-tree-measurements.json` records the geometric and colouring
roots, dependency audit, source hashes and build costs.

`PentagonalLobeEmbeddedReduction.lean` now derives physical noncrossing from
an exact recognition isomorphism and the spherical embedding. The source
has two-sided faces and connected exterior. Patch connectedness, the opposite
exterior boundary order and dual connectedness are proved; exact reassembly
reconstructs the original graph's colouring. The recognition fields are local
incidence and rotation data, without colouring hypotheses. The new gate is:

```sh
lake build MettapediaFourColor.PentagonalLobeEmbeddedReductionAudit
```

`pentagonal-lobe-embedded-measurements.json` records this scoped geometric
consumer. `PentagonalLobeDistinctAttachments.lean` further derives exterior
connectedness from six distinct exterior attachment vertices and the
minimality-derived cyclic four-edge cut bound. The underlying graph theorem
applies to any nonempty side of a cubic graph with fewer than eight ports,
distinct selected-side attachment vertices and that cyclic cut bound.

```sh
lake build MettapediaFourColor.PentagonalLobeDistinctAttachmentsAudit
python3 tools/fourcolor/classical/matching_boundary_connectivity_probe.py --output tools/fourcolor/classical/matching-boundary-connectivity-probe.json
```

The first command runs in `lean/fourcolor-classical`; the second runs from the
repository root. `pentagonal-lobe-attachments-measurements.json` records the
proof and actual reduction consumer. The program checks all 29 extracted
exteriors and two circular-ladder examples showing why the port bound and
distinctness matter for that theorem's general graph class.

`PentagonalLobeMinimalExterior.lean` now derives connectedness without distinct
attachments in the intended minimal source. The patch contains a cycle; a
side with at most six ports and more than two vertices is connected under the
cyclic-four bound. Euler and minimum face size leave at least four exterior
vertices. The strict-reduction consumer and minimal-counterexample exclusion
retain exact local recognition, but require no separately supplied exterior
condition or root.

```sh
lake build MettapediaFourColor.PentagonalLobeMinimalExteriorAudit
```

Run this in `lean/fourcolor-classical`.
`pentagonal-lobe-minimal-exterior-measurements.json` records the eleven-root
audit, source/artifact hashes and exact scope. The later geometric consumer
below constructs recognition for the specified two-cycle family. Broader
supply and coverage remain open. The unchanged
406-case replacement replay remains independent program evidence. No new
catalogue or original-certificate saving is credited.

## Cycle orientation and pentagon spoke order

```sh
python3 tools/fourcolor/classical/lobe_spoke_order_probe.py --output tools/fourcolor/classical/lobe-spoke-order-probe.json
```

This exhaustive local experiment fixes the literal eleven-lobe's outer
incidence and rotations. It varies all 120 pentagon spoke assignments and
32 inner rotation choices. The open face-count histogram is 2,880 cases
with three faces, 950 with five, and ten with seven. The ten cases meeting
the connected spherical-shore Euler count all coincide with the literal
patch after relabelling by their spokes. The script checks every edge
reversal and rotation permutation. It does not certify general lobe supply
or the geometric recognition implication.

The formal result follows a uniform route, at arbitrary cycle length:
`CubicCycleIncidence.Frame.uniform_geometry` reconstructs incidence from
actual graph vertices and neighbours. Spherical geometry and a connected
complement force uniform local rotations and determine the exact port
return with the same global orientation choice. No local rotation or
isomorphism is a field of the graph input. Its attachment order to the
outer lobe is now established by the separate theorem below.

```sh
lake build Mettapedia.GraphTheory.FourColor.CycleBoundaryRecognitionAudit
```

Run this in `lean/mettapedia`. The nine-root audit checks 20,865 dependency
declarations and excludes the complete Four Colour theorem and catalogue
certificates. `cycle-boundary-recognition-measurements.json` records exact
scope, source/artifact fingerprints and unchanged compression counts.

The next formal step, `ElevenLobeSpokeOrder.Incidence.inner_geometry_affine`,
derives that the spoke matching is a shift or reflected shift, with the same
direction as the actual inner rotations. The graph input supplies two disjoint
cycles and an arbitrary bijective matching of the inner spokes to the five
inward outer positions. The outer turns are stated geometrically; no inner
rotation or cyclic matching is assumed. The outer cycle supplies connectedness
of the inner complement. The exact complementary face return takes three
steps across ordinary gaps and four across the closing gap. Opposite
planar-bond orders force the matching formula.

```sh
lake build Mettapedia.GraphTheory.FourColor.ElevenLobeSpokeOrderAudit
```

Run this in `lean/mettapedia`. The eight-root audit checks 21,053 dependency
declarations with only standard axioms and no catalogue or complete-theorem
dependency. `eleven-lobe-spoke-order-measurements.json` records its source and
artifact hashes. This proves the order implication geometrically; it does not
turn the program enumeration into a kernel-certified finite classifier.
The full literal patch isomorphism is now constructed by the geometric
consumer below. Supply/coverage remain open. The old probe inputs are unchanged.

## Complete recognition of the two-cycle lobe family

```sh
lake build MettapediaFourColor.PentagonalLobeRecognitionAudit
```

Run this in `lean/fourcolor-classical`. `PentagonalLobeRecognition` constructs
the literal sixteen-vertex patch from two disjoint cycles, their five-spoke
matching and the stated outer turns in an actual spherical cubic source.
The same orientation witness controls adjacency, rotation and the finite
coordinate codec. Six exposed darts and all internal edges are preserved;
cubicity rules out hidden inner attachments. The actual consumer replaces
the patch by a four-vertex tree, preserving the source class and reconstructing
colourings. Minimum face size five and cyclic edge-connectivity at least
four supply exterior connectedness; minimality supplies both bounds.

The twelve-root audit checks 26,523 dependency declarations and requires the
full geometry-to-reconstruction chain, excluding original catalogue
certificates and the complete theorem. `pentagonal-lobe-recognition-measurements.json`
records the source/artifact pairs, timings and scope. No fresh colouring-case
enumeration is introduced: the new compact tables check a 16-vertex/48-dart
representation codec. Existing lobe witness and answer-cover checks remain.
This closes recognition for one shape in arbitrary qualifying exteriors.
General stopping-lobe supply, broader local families and coverage remain
open. No further original certificate or catalogue entry is removed.

## Facial origin of the pentagonal lobe

From the repository root:

```sh
python3 tools/fourcolor/classical/pentagonal_corona_probe.py
```

The replay examines all 1,644 pentagons in the 137 saved rotations. Exactly
76 have four pentagonal neighbours and one hexagonal neighbour. All 76
face-traced patches have sixteen distinct vertices and an induced outer
eleven-cycle. These occur in the same 29 maps as the previously selected
lobes; all earlier instances are recovered. The report
`pentagonal-corona-probe.json` records source/input hashes and every
occurrence. It is independent program evidence, not a general noncollision
or coverage proof.

From `lean/fourcolor-classical`:

```sh
lake build MettapediaFourColor.PentagonalCoronaFaceReductionAudit
```

The Lean theorem constructs both cycles and all outer turns from actual face
lengths. A generic separation theorem transports equalities by simultaneous
dart rotation and edge reversal. The finite diagram passes every one of the
720 ordered collision/phase checks at depth six; the actual face-derived
darts satisfy the realization laws before global vertex injectivity is known.
Triangle-freeness therefore implies distinctness of the sixteen traced
vertices. The ambient hypotheses, or minimality, supply triangle-freeness.
Outer inducedness also follows: a chord would consume two of
six possible outward darts and create a forbidden cyclic cut of at most four
edges. The general boundary theorem uses cubic forest counting and allows a
disconnected exterior. The joint repair then gives the strict twelve-vertex
ambient reduction with genuine colouring reconstruction. Neither local
geometric premise is now assumed. The twelve-root audit
checks 26,708 dependencies using the standard three axioms and excludes
complete Four Colour endpoints, catalogue certificates and diamond reducibility.
`pentagonal-corona-noncollision-measurements.json` records the scope,
source/artifact pairs and module costs. The 720 geometric separation cases
and the partial flip-involution check are separate from colouring checks.
The earlier `pentagonal-corona-measurements.json` and
`pentagonal-corona-chord-measurements.json` retain their historical scopes.
No additional colouring enumeration or complete-proof certificate saving is claimed.

A separate local count can be replayed from the repository root:

```sh
python3 tools/fourcolor/classical/pentagonal_corona_chord_probe.py
```

The six outward positions have fifteen unordered pairs. One pair is already
a perimeter edge; the other fourteen possible chords each leave four outward
darts. `pentagonal-corona-chord-probe.json` retains this bounded test. It does
not construct an exterior or prove minimality; those are separate Lean arguments.

The separation search is independently replayable:

```sh
python3 tools/fourcolor/classical/pentagonal_corona_separation_probe.py
```

The report `pentagonal-corona-separation-probe.json` records the diagram,
all-case statistics and a digest of deterministic replayed witnesses. Short
terminal paths of lengths at most one, two and three separate respectively
652, 712 and 720 ordered cases. All cases at the final threshold use at most
six shared operations. The Lean `by decide` check independently verifies
the bounded predicate; a proved soundness theorem gives it meaning in every
actual triangle-free realization. The finite check took 25 seconds and the
audit 7 seconds, including elaboration and kernel checking. The source class,
whole-map size and colouring reconstruction are proved separately and consumed
by the face-pattern endpoint. Broader local cores and global coverage remain open.

## Smaller diamond core for the facial family

```sh
cd lean/fourcolor-classical
lake build MettapediaFourColor.PentagonalDiamondFaceReductionAudit
```

The theorem starts with a central pentagon and three consecutive pentagonal
neighbours. It derives twelve distinct vertices, six genuine ports and the
complete tangle isomorphism. The shared diamond profile reconstructs genuine
colouring witnesses. Replacing the core by the four-vertex tree preserves the
ambient map class and decreases the whole vertex count by eight.

`pentagonal-diamond-measurements.json` records the 18-root, 27,171-declaration
audit. It excludes the earlier corona's separate 22 terminal-colouring and
nine answer-cover checks, all original configuration certificates and the
complete Four Colour endpoints. No extra catalogue entry or certificate is
removed from the complete assembly. Incidence/coordinate checks and the
396 collision cases are geometric checks, counted separately from colouring.

Replay the independent bounded experiments from the repository root:

```sh
python3 tools/fourcolor/classical/pentagonal_diamond_probe.py
```

The script reconstructs the literal core, checks its ordered dual graph and
Lean codecs, replays all separation cases and recognizes 458 rooted patterns
across 75 of the existing 137 maps. It also checks full boundary repair for
six-, seven- and eight-port coronas. The eight-port test leaves an abstract
600-word closed obstruction, while five of 132 tree contracts avoid it.
The report retains every obstruction word and its chromogram witness.
This finite evidence is separate from the kernel theorem and does not assert
that an actual exterior realizes that obstruction or that all source maps
contain the smaller core.

## Mixed diamond: exact recognition at seven ports

```sh
cd lean/fourcolor-classical
lake build MettapediaFourColor.MixedDiamondFaceRecognitionAudit
```

A central pentagon with consecutive neighbour lengths five, six, five gives
the thirteen-vertex dual of configuration 2. The other two neighbour lengths
are unrestricted. The actual occurrence and ordered colouring observation
are proved; `DiamondProfileReducibility.repair002` supplies the shared repair.
The original recognition checkpoint left physical Kempe closure explicit.
The uniform boundary theorem below now discharges that geometric premise.
At that recognition checkpoint, an initial exterior colouring and a valid
strict replacement remained separate obligations. The strict replacement
below now supplies both.

`mixed-diamond-measurements.json` records 21 audit roots and 27,512 dependency
declarations. The audit excludes the complete Four Colour endpoints, original
catalogue certificates and older independent colouring checks. The existing
six-port diamond and corona audits also pass after the generic dart-transport
extension. Global totals remain 633 configurations and 629 original certificate
dependencies; this recognition introduces no colour certificate.

```sh
python3 tools/fourcolor/classical/mixed_diamond_probe.py
```

Run the independent replay from the repository root. It reconstructs the
literal diagram, all nine codec tables and its ordered dual correspondence,
then replays 468 collision/phase cases. Four cases need four-cycle exclusion;
the others already separate under triangle-freeness. In the same 137 fixtures,
the face scan finds 1,059 rooted occurrences, 792 central faces and 130 maps
with the pattern. All scanned occurrences have seven actual ports. The scan
does not certify each fixture's internal-six normal form or universal coverage.


## Uniform matching codec and actual exterior closure

```sh
cd lean/fourcolor-classical
lake build MettapediaFourColor.MixedDiamondExteriorClosureAudit
```

The matching-to-chromogram theorem is now uniform in boundary width. Its
stack induction preserves the original paired endpoint choices and
reconstructs every accepted answer by whole-component switches. It replaces
the previous six-port enumeration. Uniform cyclic arithmetic also replaces
the five-port arc classification; the planar separator supplies physical
noncrossing in either boundary orientation.

The actual seven-port mixed diamond consumes these results. Normal form
supplies a connected exterior with no distinct-attachment assumption. Its
proved boundary order discharges reference Kempe closure, so one genuine
exterior colouring suffices for full reconstruction. The strict replacement
supplying that initial colouring is proved in the following section.

`uniform-kempe-measurements.json` records twenty audited roots, exact artifact
hashes and separately measured classification and catalogue changes. The
complete proof still retains 633 configurations and 629 original certificates.
The audit excludes complete Four Colour endpoints, original certificates and
the removed finite matching/arc translations from the new theorem chains.

```sh
python3 tools/fourcolor/classical/uniform_matching_probe.py
```

The independent replay checks all noncrossing involutions through width eight
and all their chromograms' complete answer sets. It additionally checks 6,188
ordered cyclic quadruples through width sixteen and the mixed diamond's
literal connectedness, seven first-return arcs and Euler mass. These are
bounded program checks; arbitrary-width correctness comes from the Lean
induction. Neither the replay nor exterior closure implies global coverage.


## Mixed-diamond strict replacement

```sh
cd lean/fourcolor-classical
lake build MettapediaFourColor.MixedDiamondFaceReductionAudit
```

The actual thirteen-vertex mixed diamond now has a five-vertex tree
replacement. One general map-preservation theorem supplies the topology
for both this seven-port reduction and the earlier six-port reductions.
Restricting a colouring of the smaller map supplies an exterior witness;
physical Kempe closure and the existing shared repair reconstruct the
original colouring. The whole-map vertex decrease is eight. Minimality
therefore excludes the actual face pattern under its derived normal form.

`mixed-diamond-reduction-measurements.json` records fourteen audited roots,
28,102 dependency declarations, artifact hashes, module timings and the
regression gates. No complete Four Colour endpoint or original catalogue
certificate occurs in these theorem chains. The 633 retained configurations
and 629 original certificate dependencies are unchanged.

```sh
python3 tools/fourcolor/classical/mixed_diamond_reduction_probe.py
```

The replay reads both literal interiors from Lean, checks their cubic
rotations, ordered first returns and Euler mass, then checks all fourteen
dihedral sewings to a fixed five-vertex exterior with repeated attachment
vertices. Seven seams are spherical and seven are nonplanar orientation
controls. Every sewing preserves Euler characteristic, connectedness and
bridge-freedom and removes eight vertices. Named edges are deleted
separately during bridge checks. This is bounded geometric evidence;
arbitrary-context reconstruction and strict reduction come from Lean.

## Coupled eight-port wiring

```sh
cd lean/fourcolor-classical
lake build MettapediaFourColor.DiamondCoupledWiringAudit
```

The two-vertex wiring, including its two free boundary wires, realizes the
joint contract required by configuration 4. The actual graph construction
has exact witness restriction and reconstruction in every exterior with
distinct endpoints for each free wire. Against a Kempe-closed exterior,
the existing shared repair reconstructs the original fourteen-vertex piece.
The vertex-count difference is twelve. This construction theorem alone does
not assert ambient class preservation. The occurrence and strict-reduction
theorems below derive it under the source normal form.

`coupled-wiring-measurements.json` records the fifteen audit roots and their
dependencies. No new colouring certificate, complete-theorem dependency,
or additional catalogue compression is claimed.

```sh
python3 tools/fourcolor/classical/coupled_wiring_probe.py
```

The replay extracts the reference four-edge contract and checks the exact
108-word boundary support of both its six-vertex network and the two-vertex
wiring. Forgetting the common central edge admits 216 spurious words.
Thirty-two geometric samples test both orientations and connected or
disconnected exteriors. Eight connected planar samples preserve the sphere
and bridge-freedom. Four planar disconnected-exterior samples introduce a
bridge; all four original maps have triangular faces. These are bounded
controls for the next geometric theorem, not a refutation of the intended
normal-form domain or a coverage theorem.

## Actual joint-diamond occurrences

```sh
cd lean/fourcolor-classical
lake build MettapediaFourColor.JointDiamondOccurrenceAudit
```

An exact fourteen-vertex occurrence supplies an actual internal hexagon.
Euler counting, the eight-port cut argument and spherical boundary order
derive exterior connectivity and physical Kempe closure. Triangle exclusion
separates the free wire endpoints. The actual smaller wiring and its whole-map
colouring reconstruction therefore no longer assume these exterior conditions.
The count decreases by twelve. The occurrence is still an input; recognition
from face lengths remains open. The strict reduction below now proves
smaller-map class preservation.

`joint-diamond-occurrence-measurements.json` records twenty audit roots,
23,910 dependency declarations, artifact hashes and the regression gates.
Standard axioms only; no new colouring certificate or catalogue saving.

```sh
python3 tools/fourcolor/classical/joint_diamond_occurrence_probe.py
```

The replay propagates the literal dart generators from every root in the
137 saved fullerene rotations. It checks all rotations, internal reversals,
fourteen distinct vertices and eight genuine outgoing ports. Across 15,864
roots it finds 1,424 occurrences on 712 vertex subsets in 126 maps. Every
exterior is connected. Every wired graph is connected, bridgeless, loop-free
and spherical, with twelve fewer vertices. Internal-six connectivity of
the fixture collection is not certified by this census. The report retains
per-map counts, representative witnesses and an ordered census digest.

## Strict coupled-wiring reduction

```sh
cd lean/fourcolor-classical
lake build MettapediaFourColor.JointDiamondReductionAudit
```

In `JointDiamondOccurrenceReduction`, `strict_reduction_of_occurrence` proves
the entire reduction from a supplied exact occurrence under normal form. The
actual replacement remains connected, bridgeless, spherical and cubic. It has
twelve fewer vertices, including both new vertices. Smaller-map minimality
supplies a colouring, and the shared joint repair reconstructs the original.

`JointDiamondCutLifting` extends hypothetical exterior cuts through the old
core. The coupled four-port case needs two extensions, with four and ten old
vertices respectively. Internal-six connectivity applied to both cuts rules
out the new bridge. `OpenTanglePortFaceCount` and `DiamondCoupledWiringFaces`
account for both free wires through exact ordered returns. The decreases are
twelve vertices, eighteen edges and six faces, preserving Euler characteristic.

`joint-diamond-reduction-measurements.json` records 28 audited roots and
28,002 dependency declarations, standard axioms only. The complete Four Colour
endpoints, original configuration certificates and superseded independent
diamond repairs are excluded from the new theorem dependencies.
The complete baseline still retains 633 configurations and 629 original
configuration certificates. Recognition from a face pattern and broader
coverage remain separate obligations.

```sh
python3 tools/fourcolor/classical/joint_diamond_class_probe.py
```

This independent replay reads the literal source and wiring incidence tables.
It checks all 1,024 binary seam assignments, their eight zero-cut assignments,
the four old-core extensions and the complete face corrections. The receipt
keeps these finite geometric checks separate from the Lean theorem for
arbitrary qualifying exteriors. No new colouring certificate is introduced.

## Structural source choices for dual-and-truncate maps

```sh
cd lean/mettapedia
lake build Mettapedia.GraphTheory.FourColor.DualTruncateStructuralAudit
```

`CoupledThreeColouring` proves a finite Brooks argument: in a graph of maximum
degree at most three, two nonadjacent neighbours of a closing vertex may share
a colour when their deletion leaves a connected graph. Connectivity supplies
a reverse-distance order, including a later neighbour at every earlier
insertion. The closing insertion retains the joint initial choice. A connected
noncomplete graph whose every two-vertex deletion is connected supplies the
pair from an actual shortest path.

`DualTruncateStructuralColoring` translates these source choices to nonzero
Klein colours and consumes them in the literal reconstruction and every
complete GSLT sweep. `DualTruncateCoupledExample` proves actual paths in the
cube's retained graph and reconstructs its 24-vertex target. The audit checks
19 roots, excludes source colour-word certificates and complete Four Colour
endpoints, and uses only the standard axioms.

```sh
python3 tools/fourcolor/classical/coupled_source_colouring_probe.py --check
```

The replay reads no source colour words. It derives fresh shared choices,
checks every target dart through the independent literal adapter, and checks
all 14,564 two-vertex deletions across the five residual sources. Every deletion
is connected. These five structural-domain checks remain program evidence;
the general theorem and cube consumer are kernel checked. The receipt
`coupled-source-colouring-measurements.json` records this scope, fingerprints
and kernel cost. The source-domain bridge for recognized inverse targets
and occurrence coverage remain open; the forward spherical geometry is
established below. No additional catalogue entry or original configuration
certificate is removed.

## Source connectivity from cyclic cuts

```sh
cd lean/mettapedia
lake build Mettapedia.GraphTheory.FourColor.DualTruncateCyclicSourceAudit
```

`CubicPairDeletionConnectivity` derives connected deletion of every pair of
distinct vertices from simple cubic degree and cyclic edge-connectivity at
least four. The proof counts the actual outgoing darts of two different
retained components inside the six darts starting at the deleted pair. One
component has at most three crossings; the reused forest-boundary theorem
forces a cyclic cut on that boundary, contradicting the hypothesis.

`DualTruncateCyclicSource` consumes the cut result in actual source colours,
literal target Tait reconstruction and every complete GSLT sweep. A
connected noncomplete source supplies its initial pair; a specified suitable
nonadjacent neighbour pair retains equal colours. No per-deletion
connectivity certificate or source colour word is a theorem input.

`DualTruncateCyclicSourceExample` proves the cube's cut condition with an
exact interpretation of its finite boundary observation. All 256 vertex
sides are covered by that check; the uniform theorem then derives all 28
pair deletions and reconstructs the 24-vertex target. The audit checks 18
roots and excludes source colour-word certificates and complete classical
endpoints.

```sh
python3 tools/fourcolor/classical/cyclic_source_connectivity_probe.py --check
```

The independent replay reads the cube's flat neighbour table, verifies all
cuts and pair deletions, and derives fresh coupled source choices. A
ten-vertex cubic separator diagnostic violates the cut domain and has a
disconnected pair deletion. The measurement receipt records this program
evidence separately from the kernel theorem, source domain and consumers.
Recognized inverse sources and global coverage remain open. Forward spherical
geometry is established below. Catalogue and original-certificate counts
remain 633 and 629.

## Dual-and-truncate face geometry

```sh
cd lean/mettapedia
lake build Mettapedia.GraphTheory.FourColor.DualTruncateGeometryAudit
```

`DualTruncateFaceGeometry` classifies the actual target faces by a complete
joint tag: a source vertex or a source quotient face. Cyclic source vertex
rotations make this classification exact. A cubic source vertex produces a
hexagon, and a source face keeps its length. The face bijection proves Euler
preservation and separates the facial sides of every target edge. Source
pentagonal and hexagonal facial boundaries persist when the source boundary
simplicity hypothesis is supplied.

`DualTruncateMapGeometry` lifts actual source walks and derives target
bridge-freeness from distinct facial sides. It establishes every field of the
existing connected, bridgeless spherical cubic map class from a connected
cubic spherical source with cyclic vertex rotations. Source bridge-freeness
is not required. The colouring consumers combine these results with the
cyclic-cut source supplier and every complete faithful GSLT sweep.

`DualTruncateGeometryExample` derives the cube source geometry and its
24-vertex, 36-edge target with six square faces and eight hexagons. The audit
checks 19 roots and excludes complete classical endpoints and source
colour-word certificates.

From the repository root:

```sh
python3 tools/fourcolor/classical/dual_truncate_geometry_probe.py --check
```

The replay checks actual face identities and lengths, Euler, connectivity,
bridge-freeness and the exact saved target adapters for five residual pairs,
in addition to the kernel cube. It reads no source colour words. A diagnostic
with split source vertex rotations refutes the face-count formula when the
cyclicity condition is dropped. `dual-truncate-geometry-measurements.json`
records fingerprints, kernel costs and the distinction between the uniform
theorem, the kernel cube and the larger program checks. The five larger
source geometry and cut domains are not yet kernel-certified.

The forward geometric theorem is proved. Inverse recognition and occurrence
coverage remain open. This changes source vertex colouring to target edge
colouring; it does not establish an unconditional Tait-to-Tait reduction.
Catalogue and original-certificate counts remain 633 and 629.

## Joint repair of the two port-six boundary forms

```sh
cd lean/fourcolor-classical
lake build kernelStripSixJointRepair
```

`StripSixJointRepair` repairs both boundary forms in
`StripSixConnection.input`. Sixteen local stages use the same
`KempeRetainedMatching.two_anchor_coclosure` theorem. Each of the 82 selected
continuations either enters an earlier stage or reconstructs the complete
D0099 core through the existing symbolic ear relations. Paired choices keep
one actual exterior matching. No table of complete colouring witnesses is
introduced, and later theorem applications require no strategy synthesis.

`StripSixJointRepair.classified_repair`, in `StripSixJointReconstruction`,
consumes an actual zero/one component containing port six and excluding
port eight, together with the existing boundary-list hypotheses. It needs no further zero/two separation
guard. `disk_compatible` derives the exterior closure from a planar rotation
with one ordered facial boundary and triangular remaining faces, using the
Gonthier/Emery Kempe theorem. `disk_whole_repair` also consumes complete
source-core stars and exact exterior coverage, reconstructs an ambient
colouring, and proves that the exterior has strictly fewer vertices.

The initial colouring must lie in the stated two-form domain. This is not
an unconditional reduction for every smaller colouring, nor a theorem that
every planar graph supplies this patch. No physical switch-count bound,
near-linear runtime, catalogue deletion or complete-assembly dependency
saving is claimed. The audit excludes complete Four Colour endpoints,
original bulk certificates and the large wheel/exceptional repair tables.
Measurements are recorded in `strip-six-joint-repair-measurements.json`.

## Cyclic core coverage with shared boundary vertices

```sh
cd lean/fourcolor-classical
lake build kernelCyclicCore
```

`CyclicCoreStars.covers` proves a common geometric law: a nonempty source
neighbourhood closed under the actual cyclic vertex rotation covers every
ambient neighbour. It needs no injectivity or degree equality. The existing
D0092 star theorem and `StripCyclicReading.Reading.core_stars` for D0099
both consume it. The source-specific checks only verify that the decoded
rows have the required predecessors.

`StripSixJointRepair.whole_repair_of_core_injective` weakens the former
global injectivity hypothesis: core vertices remain distinct and boundary
vertices stay outside the core, but boundary vertices may coincide.
Agreement with the same actual exterior colouring retains the resulting
equal-colour constraints. The original globally injective theorem is a
specialization. `StripCyclicReading.Reading.whole_repair` derives the core
star premise from the cyclic reading and reconstructs the whole colouring,
with a strictly smaller exterior.

Exterior Kempe closure, exact exterior coverage and the initial two-form
boundary domain remain hypotheses of this earlier consumer. The common
deletion law below now supplies the first two from actual geometry.
Universal occurrence supply is still open. This is a shared
geometric argument and a strengthened repair consumer; no catalogue entry,
original configuration certificate or complete-assembly check is removed.
Replay measurements are in `cyclic-core-measurements.json`.

## Common core deletion with identified boundary vertices

```sh
cd lean/fourcolor-classical
lake build kernelPatchDisk
```

`PatchDisk.Source` describes a finite source through its core rotations,
short boundary fans, adjacent triangle tips and exact core-incident dart
count. D0092 and D0099 satisfy this same contract. A reading preserves
these turns in the ambient graph, keeps core vertices distinct, prevents
boundary vertices from entering the core, and is injective on each core
neighbourhood. Exact prescribed core degrees supply the last condition
from cyclic star coverage. Boundary vertices need not all be distinct.

`PatchDisk.Reading.outside_planar` derives the actual exterior geometry
from a connected spherical triangulation and such a reading. Deleting the
core retains a connected graph with the ordered facial boundary and
triangular remaining faces. The proof identifies every removed dart and
vertex, then transfers Euler balance. It is uniform in core size, boundary
length and ambient size under the stated source contract.

`PatchDiskRepair.d0099_repair` consumes this geometry in the existing
two-form joint repair. It requires no separate exterior-planarity or
Kempe-closure premise: an initial exterior colouring in the specified
domain reconstructs a whole colouring agreeing with the repaired exterior,
and the exterior is strictly smaller. The existing D0092 planar-exterior
theorem now applies the same deletion law.

`PatchDiskFoldedExample` checks an actual 19-vertex spherical triangulation
where source ports zero and two coincide. The eight core vertices remain
distinct. Deletion leaves eleven vertices and an eleven-dart facial
boundary whose vertex list has a repeated entry. This is a geometric
example, not a claim about minimal counterexamples or supply of a repair
colouring.

The sixteen-root audit checks the common geometry, both source adapters,
actual reconstruction and the folded example. It excludes complete Four
Colour endpoints, original bulk certificates and the large repair tables.
The new finite checks concern small source rows and this example; no table
of colouring witnesses is added. Costs and source hashes are recorded in
`patch-disk-measurements.json`.

Initial boundary-class supply, repair of arbitrary smaller colourings and
universal occurrence coverage remain open. No catalogue entry, original
configuration certificate or complete-assembly check is removed.

## Limits of single-contraction boundary supply

```sh
cd lean/fourcolor-classical
lake build kernelStripContractionSupply
```

The D0099 reconstruction above still needs a suitable starting boundary.
`StripContractionSupply.no_domain_supplier` tests one proposed way to obtain
it: choose an internal edge, contract it, and use a colouring of the smaller
graph. The theorem excludes every one of the thirteen internal edges as
a guarantee that **all** smaller colourings enter the selected repair
domain. That domain is exactly direct source extension or one of the
sixteen `StripSixJointRepair` and eleven `StripChainRepair` stages, allowing
edge-colour permutations with the ordered ports fixed.

Three boundary words suffice for the obstruction. For each contraction,
the proof constructs a proper colouring of the actual eighteen-vertex
`SimpleGraph.map` quotient of the nineteen-vertex source. The quotient
identifies precisely the chosen edge endpoints. Its boundary does not
extend to the source while fixed and does not match any selected stage.
Only ninety-one interior-colour digits are stored. The twelve-root audit
checks the source, quotient, extension semantics and domain exclusion;
it excludes the complete theorem, bulk certificates, large repair tables
and the repair-stage proofs themselves.

An independent replay also enumerates the source boundary modulo vertex
colour renaming, keeping port order. There are 7,381 proper classes:
1,587 extend directly and 5,794 do not. The `StripSingletonRepair.before`
list domain contains seven proper classes, of which five do not extend.
Of all nonextending classes, 5,767 lie outside the selected twenty-seven
stages. These census counts are program checks, separate from the Lean
obstruction. Replay them with:

```sh
python3 tools/fourcolor/near-linear/audit_strip_contraction_supply.py
```

The result does not exclude further Kempe recolouring, another replacement,
or a successful choice of smaller colouring. It does not assert that these
witnesses occur in every admissible ambient geometry. In particular, it
does not refute compositional reducibility or compact coverage. It rules
out a specific unconditional input-supply shortcut. Measurements and
source hashes are in `strip-contraction-supply-measurements.json`; no
compression or catalogue reduction is credited.

## Compatible repairs can defeat greedy flexibility scores

```sh
cd lean/fourcolor-classical
lake build kernelStripFlexibility
```

`StripFlexibilityBarrier` tests a proposed structural progress measure for
the D0099 core: the cardinalities of the six exact elimination relations.
Both inputs of `StripCriticalChain` start with sizes `(3,2,2,2,1,0)` and
already have compatible repair theorems in `StripChainRepair`.

For each input and each of the three nonzero Kempe difference colours,
the new theorem supplies an admissible noncrossing matching. Every subset
of its whole chords preserves the original matching chromogram and weakly
decreases every relation size. The terminal relation stays empty, so none
of these one-round outcomes extends to the source. Only six matchings are
stored; there is no new table of core-colouring witnesses or repair stages.

`no_greedy_score` is uniform over every monotone function from the six
cardinalities to any preordered score space. Such a score cannot guarantee
strict improvement against every admissible matching. This includes
positive weighted sums and monotone lexicographic scores.
`repair_despite_barrier` pairs this obstruction with the existing repair
of both inputs. The audit also checks the existing actual-exterior
consumer, which reconstructs compatible source and exterior colourings.

These are boundary-contract obstructions in the universal matching model.
No simultaneous realization of the three adversarial matchings by one
physical exterior is asserted. Neutral steps, temporary decreases,
nonmonotone scores and more informative summaries remain possible.
The result does not refute compositional repair.

An independent program also tests the complete finite boundary domain:

```sh
python3 tools/fourcolor/near-linear/audit_strip_flexibility.py --full-domain
```

Of 7,381 boundary classes modulo colour renaming, 1,587 extend directly.
Iterating the exact rule “choose a palette, then for every noncrossing
matching choose a batch reaching an earlier layer” repairs the remaining
classes in seven layers, with sizes 1,068, 1,067, 1,192, 1,350, 893, 176 and
48. The program inspects 238,457 matching layouts. Each of six tested
simple scores stalls on some inputs; the full iteration leaves none.
This is finite program evidence, not a Lean certificate for all boundary
classes, a physical-switch bound or geometric coverage in arbitrary maps.

The useful distinction is between a terminating staged repair and a repair
that must increase local flexibility at every stage. The former remains
available for the two certified inputs; the latter fails under the stated
model. Measurements and source hashes are in
`strip-flexibility-measurements.json`. No coverage entry, original
certificate dependency or complete-assembly check is removed.

## A uniform first phase for all D0099 boundary colourings

`StripEndPhase.repair` restores the left core triangle for every proper
boundary assignment. When this triangle cannot be coloured, its two outer
vertices have the same forced colour. The exchange at boundary edge four,
with difference `b(4) + b(6)`, removes that conflict for every possible
partner. A partner before the anchor repeats one attachment colour; the
next partner changes the forced colour; every later partner repeats another
attachment colour. These three cases give one argument over arbitrary
boundary assignments. No complete boundary-word or core-colouring table
is stored.

The proof recovers the matching supplied by the exterior, retains its
chromogram, and reconstructs a genuine colouring of the induced source
containing all eleven ports and core vertices 0, 1 and 3. The source and
exterior witnesses agree at every port. `StripEndPhase.from_reading`
derives exterior closure from an actual source reading in a spherical
triangulation; it requires no selected initial boundary word and allows
boundary identifications. `disk_consumer` applies the same law to the
previously certified physical disk. Five core vertices remain to restore.

```sh
cd lean/fourcolor-classical
lake build kernelStripEndPhase
```

The independent first-phase replay checks all 1,093 initially obstructed
classes among the 7,381 proper boundary classes, including every distinct
anchor partner. The optional continuation experiment asks whether the
remaining repair can keep the left triangle colourable at each stage:

```sh
python3 tools/fourcolor/near-linear/audit_strip_end_phase.py --phase-game
```

All 6,288 left-feasible classes succeed in that finite matching game:
1,587 extend directly, and seven further layers contain 938, 868, 1,003,
1,118, 645, 116 and 13 classes. This is program evidence for a staged
continuation, not a Lean second-phase proof or a bound on physical Kempe
switches. A compact structural explanation of the remaining phases is open.
In particular, colourability of the two end triangles separately does not
assert a compatible colouring of the entire core.

The ten-root audit excludes complete Four Colour endpoints and large
repair certificates. Source and replay measurements are in
`strip-end-phase-measurements.json`. This is partial restoration, not a new
complete source reduction; coverage remains 633 entries with 629 original
configuration certificate dependencies. No compression credit is assigned.


## Composing the triangle phase with an adjacent diamond repair

`StripDiamondPhase.repair` restores core vertices 0, 1, 2 and 3 for every
proper D0099 boundary. It first consumes the end-triangle theorem, then
adds the fourth vertex through a joint repair. The second phase retains
the same exterior predicate and may change the triangle's colours.
`compatible` reconstructs one source colouring agreeing with a genuine
exterior colouring at every ordered port. `from_reading` obtains exterior
closure from the spherical triangulation, including identified ports.

Failure to extend the first triangle has three equality patterns on the
six consecutive ports 3 through 8. Up to colour renaming, these are
`010231`, `010230` and `012020`. If ports 8 and 3 agree, exchange at edge
4 with difference `b(4) + b(6)`; otherwise use edge 3 with difference
`b(3) + b(6)`. Each choice works for every distinct matching partner.
The classification and local release laws use bounded kernel computation
on six boundary observations; they store no complete boundary words, matchings or core
colouring witnesses.

```sh
cd lean/fourcolor-classical
lake build kernelStripDiamondPhase
lake build kernelStripDiamondContinuation
```

The independent replay checks the local predicate against the actual
source adjacency over all 7,381 boundary classes. The 548 inputs with a
colourable triangle but an uncolourable diamond fall into the three
patterns; all 5,480 partner updates pass. Replay it with:

```sh
python3 tools/fourcolor/near-linear/audit_strip_diamond_phase.py
```

This is a two-stage partial repair. Four core vertices remain; a full
repair with a structural progress argument and geometric coverage is open.
The twelve-root audit excludes complete Four Colour endpoints and the
large repair tables. `strip-diamond-phase-measurements.json` records source
hashes, replay costs and the unchanged compression counts. No catalogue
entry or original certificate dependency is removed by this result.

## Triangle support, exact gluing and a repaired obstruction

`StripTriangleConsistency.compose_iff` composes the two D0099 halves on
their common vertices 2 and 4. For every boundary, a shared pair in both
interface relations is equivalent to a complete core colouring.
`source_iff` reconstructs the actual decoded source when its boundary is proper.

The boundary trace `12212233312` distinguishes this joint interface from
iterated triangle support. Every retained colour has a compatible assignment
on every incident triangle, and all eight vertex domains remain nonempty.
Nevertheless the left half permits only the interface pair `(2,1)` while
the right half permits `(3,1)` or `(3,2)`. Lean proves nonextension and the
failure of local triangle support as a sufficient gluing condition.

`StripTriangleConsistencyRepair.compatible_changed` supplies the positive
control: this same boundary has a complete repair in any compatible
Kempe-closed exterior. A half-block matching law selects one of four
successful exchanges: `(6,7)`, `(7,8)`, `(8,10)` or `(7,4)`. The reconstructed
source and exterior colourings agree at every ordered port. The boundary
trace must change.

```sh
cd lean/fourcolor-classical
lake build kernelStripTriangleConsistency
```

The independent program `audit_strip_triangle_consistency.py` compares
triangle filtering with direct source colouring on all 7,381 canonical
proper boundaries. It finds 1,587 direct extensions, 5,793 local rejections
and this one surviving obstruction. That census is program evidence;
Lean proves the specific obstruction, the uniform composition theorem and
its compatible repair. The fifteen-root audit excludes the complete Four
Colour theorem and the large repair tables. Measurements are recorded in
`strip-triangle-consistency-measurements.json`.

This adds a precise limitation and a repaired example. Universal D0099
repair and geometric supply remain open. The coverage and configuration
certificate counts remain 633 and 629; no compression credit is assigned.

## Protecting one repaired end while repairing the other

`StripProtectedEnds.safe_exists` proves that every proper colourable left
end triangle has a nonzero palette preserving its colourability under any
suffix exchange of its five boundary observations. This does not guarantee
that the palette also satisfies the other end's repair conditions.

`StripProtectedEnds.repair` supplies a shared repair for an alternating
right-end family when that intersection condition holds. Its boundary
observations at positions `(9,10,0,1,2,3)` have the form `(x,y,x,y,x,z)`.
The palette satisfies `f != 0`, `f != x+y`, and either `z=y` or `f=x+z`,
with `x != y` and `x != z`. A component exchange anchored at edge 9 restores
the right end for every partner supplied by the exterior matching. The
safe-palette hypothesis retains left-end colourability.

The two end witnesses reconstruct the actual source with only core
vertices 2 and 4 omitted. `compatible` aligns every ordered boundary port
with a colouring of the same exterior; previously chosen interior colours
may change. `from_reading` supplies exterior closure from an actual D0099
reading in a connected spherical triangulation. The repair conditions on
the boundary remain explicit. Two concrete boundary forms consume the
same theorem.

```sh
cd lean/fourcolor-classical
lake build kernelStripProtectedEnds
```

The thirteen-root dependency audit excludes complete Four Colour endpoints
and the large repair tables. `strip-protected-ends-measurements.json` records
17,465 bytes of new Lean source and 25.269 seconds of frontend checking with
prebuilt dependencies. Small finite palette checks remain; no boundary
strategy table or interior colouring table is stored.

The independent `audit_strip_protected_ends.py` census finds 176 canonical
boundary classes satisfying the family and protection conditions. Its
optional `--phase-game` test finds that all 6,288 left-colourable classes
can reach the 4,503 both-end-colourable classes while retaining the left
end, and all 4,503 can reach full extension while retaining both ends.
Those finite matching games are discovery evidence, not Lean termination
theorems. Their invariants hold at batch endpoints; they do not provide a
bound on physical component switches.

The new theorem is a conditional six-vertex restoration. General protected
preparation, restoration of the two bridge vertices, strict reduction and
geometric supply remain open. No coverage configuration or original
certificate dependency is removed; the counts remain 633 and 629.

## Structural preparation from arbitrary exterior colourings

`StripSpinePreparation` proves a relative elimination law for the five
vertices left after omitting D0099 core vertices 0, 2 and 5. Their order is
core 1, 3, 4, 6, 7; each has at most three neighbours remaining, including
its exterior attachments. Complete core stars transport the order to any
finite ambient graph, independently of its exterior size or shape.

Every exterior colouring supplies an initial compatible path colouring.
Every exterior Kempe history lifts through those five vertices and reaches
any compatible proper endpoint witness. Previously chosen hidden colours
can therefore be prepared; they need not be held fixed while the boundary
changes. `LowDegreePalette` and `RelativePaletteElimination` formalize the
standard Las Vergnas–Meyniel low-degree argument for any finite palette,
using cardinality and actual component decomposition. The mathematics is
recalled in [Lemma 1.1 of *Kempe changes in degenerate graphs*](https://arxiv.org/abs/2112.02313).

`StripSpinePreparationExample` supplies a genuine 36-vertex partial-map
colouring for every colouring of the existing 31-vertex exterior. Every
physical exterior history lifts to any compatible partial-map endpoint.
`prepared_cap_repair` consumes the law in the existing geometric cap repair
and reaches the restriction of its reconstructed whole colouring. Isolated
bookkeeping vertices are removed when interpreting the actual history.

```sh
cd lean/fourcolor-classical
lake build MettapediaFourColor.StripSpinePreparationAudit
```

The eleven-root audit checks the structural palette argument, exact source
order, physical lifting and repair consumer. It excludes complete Four
Colour endpoints and large repair tables. No strategy certificate is added.
The cap consumer retains its three initial boundary forms. Useful full
repair for arbitrary exterior inputs, preservation of the induction class,
and independently supplied occurrences remain open. No coverage entry,
original certificate dependency or complete-assembly check is removed.

## A high-port obstruction and a sequential repair

The earlier eight strip fixtures have degree six at boundary port eight.
The existing `StripDiamondAlternative.surviving_degree` excludes that case
in a minimal counterexample. The new `StripHighPortExample` changes three
exterior edges, retaining the complete source stars and facial reading,
and gives that port degree seven. Corners one and four remain relatively
degree-three. Port eight is not freely preparable.

`StripQueryObstruction.no_static_repair` proves that one specified proper
input cannot be repaired by any one-pair union, or by two complementary
unions selected in the same prepared input. Arbitrary compatible changes
of the two corners before and after are included. `ChainReadback` gives
the common swap decision along each connected active chain; at most six
root choices and the interpreted source joins suffice for the negative check.

The revised literal history switches an actual zero/one component,
rereads and switches a new zero/two component, then recolours corner four.
The second support was not an original component; a stale application
makes edge three--two monochromatic. The endpoint reconstructs every
vertex through the common-boundary gluing theorem.

```sh
cd lean/fourcolor-classical
lake build MettapediaFourColor.StripQueryObstructionAudit
```

The [proof receipt](../near-linear/high-port-obstruction-measurements.json)
records the fourteen-root audit, which excludes complete Four Colour endpoints and large
repair tables. The five new Lean modules contain 38,664 bytes. The finite
root-choice module takes about sixty frontend seconds with dependencies
built; later consumers use its checked theorem. This is verification cost,
not a whole-proof saving. Graph, colouring and component observations
remain explicit; no repair strategy table is added.

The independent `audit_high_port_selector.py` verifies the pinned source,
legal flips, exact induced exterior and short-cycle census. Among 49,354
normalized exterior colourings there are 27,982 corner-preparation classes.
One-round repair misses 2,521; a static complementary batch misses 939.
All inputs admit the tested sequential revision, which rereads components
and permits corner preparation between rounds. Literal histories and whole
endpoints for representative failures are independently checked.

This fixture is not a minimal counterexample or a flat-neighbourhood
classification. The obstruction excludes the stated policies over these
weaker geometric guards; stronger independently supplied guards may admit
other arguments or alternative reductions. Uniform useful selection,
induction-class preservation and scoped occurrence supply remain open.
Coverage and original certificate counts remain 633 and 629.


## Exact induction input for the strip path fold

`StripFoldAmbient` folds core path 0--1--4 in any finite surrounding graph
with an injective D0099 reading and complete core stars. It identifies the
three path vertices and removes two ambient vertex identifiers. A colouring
of that quotient reads back to a proper colouring of the whole original
map minus the middle vertex, with the split ends equal. Conversely, every
proper partial colouring with equal split ends descends to the quotient,
and reading it back preserves the entire joint witness.

```text
smaller quotient colouring
          |
whole partial map; equal split ends
          |
preparation using current shared components     [uniform choice open]
          |
spare colour at the omitted middle vertex
          |
whole-map reconstruction
```

`StripFoldInput.restore` supplies the direct finite-source restoration when
boundary port eight repeats a neighbouring core colour. The generic ambient
restoration uses a spare colour at all actual neighbours. Neither law assumes
that every induction input already has such a spare colour.

`StripFoldExample` verifies complete quotient adjacency and the correspondence
to a literal 37-vertex sphere with 210 darts and 70 triangular faces. The
smaller sphere is connected and planar. `StripFoldRepairExample` consumes
this same quotient in two different colouring histories. Every switch is a
complete connected component in its current colouring; the final spare
colour reconstructs the whole 39-vertex graph.

`ObservedPair.palette_remains_observed` is uniform in graph, palette and
observation width. A connected active chain joining observed representatives
of both selected colours keeps both colours represented under any proper
partial transposition. The two consumers use this law to rule out every
one-pair repair, including unions of components, without enumerating those
unions. Three fresh switches succeed for each displayed input.

A further observation test stays within inputs from the same smaller sphere.
Two readbacks have identical colours at all five neighbours of the hole;
one admits no one-pair restoration, while the other admits an actual
one-component repair. The middle physical preparation preserves those five
colours while changing the available next repair. Consequently, those five
colour observations cannot determine next-query repair availability. This
statement does not cover every eleven-port boundary observation or richer
connectivity information.

```sh
cd lean/fourcolor-classical
lake build MettapediaFourColor.StripFoldAudit
```

The [receipt](../near-linear/fold-input-measurements.json) records sixteen
roots, 11,850 dependency declarations and 46,346 bytes of new Lean source.
Only the three standard axioms occur; complete Four Colour endpoints and
large repair tables are excluded. The literal smaller-map check takes about
eight frontend seconds, the repair consumers twelve, and the audit five, with
dependencies built. The independent `audit_fold_input.py` checks the pinned
source, full quotient, twenty-four connected obstruction paths, six fresh
switches and both reconstructed colourings. No strategy table is stored.
These are local verification costs, not whole-proof savings.

The graph-map laws above alone do not supply ambient class preservation.
The contraction geometry below supplies the induction input; uniform useful
preparation and independent occurrence supply remain open. The fixed patch in arbitrary
surroundings is not yet a varying internal construction family. No universal
three-switch bound, coverage gain or certificate replacement is claimed;
the counts remain 633 and 629.

## Planar contraction and the actual induction colouring

`StripFoldSurgery` realizes the same core path fold by two reference edge
contractions. Each removes an edge's two darts and joins its vertex rotations.
The resulting map retains its parallel edges as distinct darts. Complete
source stars show that only the two selected tree edges have equal folded
endpoints, so no loop remains. Planarity is preserved by the Gonthier–Emery
contraction law. Facial cycles only lose darts; the smaller dual is planar,
bridgeless, plain and precubic, with four fewer darts. This is the explicit
induction class used by `colour_of_induction`.

`StripFoldCycles` proves that node cycles are exactly the literal quotient
vertices. `StripFoldColouring` lifts every genuine quotient edge and transports
actual colouring witnesses in both directions. Every surviving dart retains
its colour. In connected surrounding graphs, the entire quotient colouring
is unchanged after the round trip. Isolated vertices in the more general
dart-to-vertex construction receive zero; no counting equivalence for those
unobserved choices is asserted.

```text
supplied injective cyclic source reading
                  |
derive complete source stars
                  |
two planar edge contractions; retain parallel darts
                  |
strictly smaller dual in the induction class
                  |
induction colouring -> exact simple-quotient colouring
                  |
retain the whole exterior; prepare five core vertices
                  |
useful adaptive repair of three holes                 [OPEN]
                  |
whole original colouring
```

`preparation_of_reading` joins that geometry and colouring bridge to the
existing relative degree-three preparation theorem. It derives complete
core stars from the source's preserved cyclic turns and vertexwise cyclicity.
It uses the smaller-map induction hypothesis, and chooses a compatible
five-vertex witness without fixing the old core colours. Finding the reading
in an independently justified coverage branch remains a separate obligation.

The base sphere and the sphere with a degree-seven boundary port consume
the same geometry. Both raw folded maps have 218 darts, compared with 222
originally. These raw maps differ from the previously checked simple
37-vertex quotient with 210 darts: the eight additional darts represent four
parallel edges. Exact colour transport relates the two representations.
A generic triangular rotation on the simple quotient after parallel-edge
cleanup has not been supplied by these theorems.

```sh
cd lean/fourcolor-classical
lake build MettapediaFourColor.StripFoldGeometryAudit
```

The [geometry receipt](../near-linear/fold-geometry-measurements.json) records
24 audited roots, 11,848 dependency declarations and 48,811 bytes of new Lean
source. Only the three standard axioms occur; the audited closures exclude
complete Four Colour endpoints and bulk repair tables. Local checking of
the colouring module took 4.8 seconds, the two geometry consumers 2.0 seconds,
and the audit 8.2 seconds with dependencies built. No whole-proof saving or
colouring-algorithm runtime bound is claimed.

The useful repair, a varying internal construction family and independent
occurrence supply remain open. No coverage entry or original certificate
dependency is removed; the counts remain 633 and 629.

## Neighbour-controlled reconstruction after the path fold

`StripNeighbourRepair` proves one two-switch law over an explicit boundary
colour-list domain. An actual one/zero component contains the three
colour-one neighbours of port two. Its other two exterior neighbours have
colour two. Switching the first component makes port two a singleton
one/three component. The second switch and one common eight-vertex core
formula reconstruct the entire decoded source. Component sizes and exterior
sizes are unrestricted; the component connections remain hypotheses.

`StripNeighbourReconstruction.whole_repair` derives the neighbour-release
conditions from the five named neighbours, then glues the source and
exterior colourings into a genuine ambient colouring. Every old five-vertex
witness agreeing with the exterior can lift to this common endpoint through
the existing relative preparation theorem. The exterior history has two
switches; the lifted joint history need not have length two.

```text
actual smaller-map colouring
              |
proper exterior and a compatible five-vertex witness
              |
one actual component switches all three colour-one neighbours
              |
port two becomes a singleton in the updated colouring
              |
second switch -> common core witness -> whole original colouring
```

`StripFoldRepairInvariant.no_middle_quotient` identifies an unnecessary
restriction on this repair: its proper intermediate exterior cannot extend
to the auxiliary folded map. A short palette argument forces two adjacent
core vertices to the same colour. Compatibility with the quotient supplies
the induction entrance; it is not an invariant of the displayed repair.
Proper exterior colourings and compatible five-vertex witnesses are retained.

`StripNeighbourExample` supplies two different connected planar spheres.
The first flips exterior edge 18--28 to 17--20 in the high-port model; the
second also flips 3--14 to 29--24. Both preserve complete source stars and
minimum degree five, supply genuine quotient colourings, and consume the
same repair and whole-map reconstruction laws. The raw smaller maps have
218 darts, compared with 222 initially. These are two contextual consumers
of a fixed patch, not a varying internal construction family.

```sh
cd lean/fourcolor-classical
lake build MettapediaFourColor.StripNeighbourAudit
```

The [receipt](../near-linear/neighbour-release-measurements.json) records
23 audited roots, 12,083 dependency declarations and 33,922 bytes of new Lean
source. Only the three standard axioms occur; complete Four Colour endpoints
and bulk repair tables are excluded. The local module checks take between
3.2 and 21 seconds with dependencies built. Literal finite sphere and chain
checks remain; no strategy table or whole-proof kernel saving is claimed.
`audit_neighbour_release.py` independently replays both exact rotations,
source stars, quotient inputs, fresh component switches and whole colourings.

Uniform selection from arbitrary induction colourings, a varying internal
parameter and independent occurrence/guard supply remain open. No coverage
entry or original certificate dependency is removed; the counts remain 633
and 629.


## Common obstruction at the final strip triangle

`JointTriangleBlocking` proves a law for an arbitrary palette and any joint
relation supplied by an earlier piece. If no available colour can close the
triangle, every available colour occurs in every retained pair. A nonempty
relation then has either one available colour common to all its pairs, or
two available colours and one rigid unordered pair. Enlarging the joint
relation can only remove common blockers.

`StripTriangleBlocking.prefix_iff` identifies those pairs with actual joint
colouring witnesses for the seven-vertex D0099 piece. Its final closing is
exactly the generic triangle operation. `source_selected` reconstructs all
eight core vertices from an unblocked available colour; `reconstruct` glues
the result to the whole current exterior, preserving it pointwise. In a
counterexample, `counterexample_blockers` derives the common obstruction.

Two proper boundary words exhibit the singleton and rigid-pair cases, each
with a genuine seven-vertex witness and no full source extension. Both
previous neighbour-release spheres consume the new selection and ambient
reconstruction contracts. These are reused contextual consumers of a fixed
patch, not a new varying family or a uniform selector.

The [receipt](../near-linear/triangle-blocking-measurements.json) records
28 audited roots, 12,084 dependency declarations, 24,448 bytes of new proof
source and zero strategy-table bytes. Local frontend checks take 1.9--5.4
seconds with dependencies built. Only the three standard axioms occur;
complete Four Colour endpoints and bulk repair tables are excluded.
`audit_triangle_blocking.py` checks the pinned source independently by
colouring search: among 7,381 normalized proper boundaries, 1,587 extend,
4,626 have an empty earlier relation, 924 have a common closing colour and
244 have a rigid closing pair. This census is a program check, not a repair
policy or geometric supply theorem.

The next geometric obligation is to make a compatible closing choice from
induction, including failures earlier in the strip. Uniform selection,
a meaningful internal family parameter and independent occurrence supply
remain open. Coverage and original certificate counts remain 633 and 629.

## Geometry supplies every fan input's preparation

The [five-hole preparation receipt](../near-linear/hole-preparation-measurements.json)
records a uniform planar law: every proper fan input either closes the hole
or reaches a prepared end in at most two actual component switches. A failed
connection forces complementary separation through two facial sides, so no
component guard or favourable boundary word is assumed. The literal smaller
map consumes this theorem for every one of its colourings and supplies the
shared seven-vertex witness at the same physical endpoint.

Replay `lake build MettapediaFourColor.StripHolePreparationAudit`. Its fifteen
roots exclude the complete theorem and bulk repair tables. Independently,
`python3 tools/fourcolor/near-linear/audit_hole_preparation.py` checks all
100,515 normalized inputs in seven fixed spheres: 81,078 close and 19,437
reach preparation. The prepared-end finishing law, a varying internal family
and independent occurrence coverage remain open. No catalogue entry or
original certificate dependency is removed; counts remain 633 / 629 / 336.

## Joint stopping on the actual retained caps

The [joint stopping receipt](joint-stopping-seam-measurements.json) records
a whole-map consumer of the existing all-width shifted two-row wiring law.
The isolated annular argument's four-neighbour condition is insufficient
in these controls: a whole-map layer vertex has six neighbours. The joint
operation instead removes both original rows, retains every cap vertex and
its complete cyclic star, and wires left port `i` to right port `i-1`.
Every original edge with both ends retained keeps its pairing.

`JointStoppingSeamReduction.reducing_stop` applies at every width at least
three, under explicit original-shore and short-return hypotheses. Source
connectedness and the actual boundary returns derive the connected shores.
The smaller rotation is connected, bridgeless, spherical and cubic, has
exactly `4*k` fewer vertices, and every proper smaller Tait colouring
reconstructs the source while preserving every retained dart colour.
This theorem supplies a shared geometric consumer, not a new proof of the
underlying two-row colouring law.

`OriginalCapShortReturns` transports bounded observations on original
source darts through the exact retained partition. Forty-eight port checks
supply the hypotheses for the decoded chorded and residual controls:
44 vertices reduce to 20, and 264 to 192. Two successive literal reductions
and reconstructions share their actual intermediate map and colouring:
68 to 44 to 20, and 336 to 264 to 192.

The chorded 20-vertex terminal uses the existing 32-vertex source witness
and six checked seam equalities. No new colouring word is stored.
`StoppedJointSeam.Chorded.recognized_odd_branch` then proves occurrence,
class preservation and native colouring at every aligned odd height; its
maps have `44+24*r` vertices. The cap interiors are fixed in this branch.
The residual stopping theorem remains universal over smaller inputs, but
its 192-vertex terminal does not yet have a native witness in this branch.
Neither of the two tested residual witnesses can be made seam-compatible
by a single palette permutation on its right cap. This excludes those
limited choices, not native colourability or a more substantial repair.

Replay `lake build Mettapedia.GraphTheory.FourColor.JointStoppingSeamAudit`
and `python3 tools/fourcolor/classical/check_joint_stopping_seam.py --check`.
The 22-root audit excludes complete Four Colour endpoints and supplied
repair histories. It confines the existing colour witness to native
chorded consumers. The independent program replay checks the exact six
neighbours, short returns, literal retained slots and planar replacements.

Meaningful cap-interior or attachment variation, independent geometric
supply in a wider class, and native residual terminal progress remain
open. These source bridges and the fixed-cap branch remove no classical
catalogue entry or certificate dependency: counts remain 633 / 629 / 336.

## Persistent shared-corner Kempe guard

`SharedCornerKempeGuard.pentagonal_closing_corner` proves that three oriented
rim steps and a five-step facial closing identify the two exterior port ends
as the same vertex. The statement concerns actual rotation-system darts.
The literal B₀,₀ target supplies those readings, and its exact seam decoder
transports the equality to ports one and two of the retained exterior.

For an arbitrary finite cubic port tangle, two distinct ports at one vertex
have different colours in every proper field. If both are active for a colour
pair, `corner_mates` proves that their physical component mates are each other.
`every_field_corner` and `every_field_mates` apply to every proper colouring
of the actual retained exterior, including later recolourings. No successful
repair history or independently chosen matching is assumed.

Replay `lake build Mettapedia.GraphTheory.FourColor.SharedCornerKempeGuardAudit`.
The twelve-root audit verifies the facial-closing and physical-component
dependencies and excludes complete Four Colour endpoints and reference
configuration certificates. No colour table or stored repair history is added.
Universal contextual repair, independent occurrence supply and an integrated
varying-family reduction remain open. No catalogue or certificate dependency
is removed by this guard theorem.

## Branched patch and seven-port diamond

`BranchedCornerDual` retains the twelve-vertex B₀,₀ rim, both chords and its
cyclic stars, then absorbs the shared exterior corner. The resulting patch
has thirteen vertices, sixteen internal edges and seven ordered ports.
Its complete dual graph is the pinned D0001 presentation. The source bridge
checks every adjacency, all thirteen cyclic triangle turns, the four core
degrees (5, 6, 5, 5), and the ordered boundary without a rotation.

`BranchedCornerDiamond.compatible_repair` reuses the existing shared diamond
repair against any supplied Kempe-closed exterior relation. The same dual
colouring supplies the proper cubic patch, the original eight-port
restriction, and the compatible insertion witness. This is terminal witness
transport; it does not provide a physical exterior-switch history.

Replay `BranchedCornerDualAudit` through the main lane. The pinned family
replayer accepts `--modules BranchedCornerDiamond BranchedCornerDiamondAudit`
for the classical source bridge. The shared profile certificate remains;
no original configuration rank certificate or complete Four Colour endpoint
is used. No new colouring table is introduced.

Physical exterior closure and finite input-dependent histories are supplied
by the following consumer. Independently supplying occurrences and integrating
a varying-family reduction remain open. The dual identification reuses an
already-covered diamond, with no additional catalogue or certificate dependency
removed.

## Physical histories and branched-corner reconstruction

`PortTangleKempeHistory` retains a finite sequence of complete exterior
colourings. Every step switches a saturated union of actual bichromatic
components of the current field. Histories compose through the same
intermediate field and preserve properness. A selected union of physical
boundary mates realizes exactly its simultaneous boundary change.

`PhysicalKempeBoundaryGeometry` derives the cyclic arc witnesses by arithmetic
at arbitrary boundary width. On a connected spherical cubic map with the
stated two-sided-face, dual-connectivity, cyclic rotation and connected
complement hypotheses, the separator theorem makes the actual shore mate
noncrossing. The exhaustive cyclic boundary and its facial successor are
explicit geometric data.

`PhysicalKempeHistory.reachable_closed` proves that traces reachable from a
specified proper input are Kempe-closed. Global palette permutations take at
most two saturated-region switches; every chromogram answer uses the actual
components of its realizing field. The result retains a finite physical
history, rather than membership in the unrestricted exterior support.

`BranchedCornerPhysicalRepair.reconstruct_vertexSide` consumes these laws
on a seven-port spherical shore. Every proper input reaches one exterior
field compatible with a complete proper thirteen-vertex branched patch.
Closed sewing yields a genuine Tait edge colouring and reads back that same
final exterior field, including its seam colours. The original rim and both
chords remain, and the original eight-port restriction and compatible diamond
insertion use the same patch witness.

Replay `PhysicalKempeHistoryAudit` through the main lane. The pinned family
replayer accepts `--modules PhysicalKempeHistory BranchedCornerPhysicalRepair
BranchedCornerPhysicalRepairAudit`. The nine native and six classical audit
roots retain only standard axioms. The existing diamond profile certificate
remains; no new bulk colour or strategy data are introduced. This proves
finite repair existence, without an executable scheduling or runtime bound.

The actual enlarged-patch occurrence, its cyclic boundary, a class-preserving
smaller replacement, meaningful internal family variation and continuing
descent remain to be established. In particular, arbitrary exterior size is
not the required internal variation. This repair law removes no catalogue
entry or independent classical certificate dependency.


### Branched corner: reuse of facial recognition and strict reduction

The [recognition receipt](branched-corner-recognition-measurements.json)
records an exact isomorphism between the thirteen-vertex branched patch and
`MixedDiamondPatch.Tangle.piece`. It preserves all internal edge pairs and
cyclic stars; its explicit port correspondence is `[5,4,3,2,1,0,6]`.
`BranchedCornerRecognition.recognized` transports the existing actual-map
facial recognition into the literal branched representation.

The joint consumer `recognized_strict_reduction` retains the recognized
occurrence and reuses the existing five-vertex seven-port path replacement.
Thirteen vertices are removed and five introduced, so the whole map loses
eight vertices. The smaller map remains connected, bridgeless, spherical
and cubic, and its colouring reconstructs an actual source colouring. The
local central pentagon with consecutive neighbouring lengths five, six,
five and the stated ambient normal form remain explicit hypotheses.

The four-root dependency audit found only the standard axioms and excludes
original rank certificates and complete Four Colour endpoints. No new
colouring or strategy table is introduced. This is exact reuse of a checked
reduction, not another catalogue entry removed. Deriving the facial pattern
from a stopped construction, handling other stops, internally varying the
family and supplying successive reductions remain open.


### Original-map branched repair and the continuing-induction gap

The [source-repair receipt](branched-corner-source-repair-measurements.json)
records `BranchedCornerSourceRepair.every_smaller_input`. Every specified
proper colouring of the existing five-vertex replacement supplies its
literal exterior restriction. A finite history of actual saturated Kempe
component switches reaches one complete exterior field, and the compatible
patch reconstructs a proper colouring on the actual original source map.
Every retained exterior dart reads back that same final field.

The boundary cycle is derived from the recognized source and the reflected
port correspondence. Actual spherical geometry supplies noncrossing physical
mates; neither a favourable exterior relation nor an independently selected
matching is assumed. The mixed-diamond face pattern, minimum face length five,
internal-six normal form and two-sided faces remain explicit hypotheses.
The four-root audit excludes original rank certificates, bulk repair data
and complete Four Colour endpoints. No new colour or strategy table is added.

The [geometry replay](branched-corner-supply-replay.json), reproduced by
`python3 tools/fourcolor/classical/check_branched_corner_supply.py --check`,
checks five preserved overlapping B00 constructions. Three pentagonal
closings match the complete thirteen-vertex mixed diamond; two hexagonal
closings match the fourteen-vertex joint diamond. All original chords,
internal incidence, cyclic stars and ordered ports are retained. The tested
pentagonal replacements lose eight vertices and remain connected, bridgeless,
spherical and cubic, but introduce four- and seven-sided faces. Thus they
leave the five-or-six-face constructor class. The hexagonal branch needs
its coupled-wiring induction inputs and separation guards.

These are finite program checks of occurrence geometry, not unbounded Lean
supply or continuing induction. The next obligation is to derive an applicable
branch from the literal construction and prove that its smaller map has a
subsequent reduction or a native terminal base in an explicit induction class.
The source repair reuses an existing reduction and removes no catalogue entry
or original certificate dependency; counts remain 633 / 629 / 336.


### Square continuation with the same intermediate colouring

The [square-continuation receipt](branched-square-continuation-measurements.json)
records a whole-map inverse for either valid planar smoothing of a facial
square. `GoertzelV24FacialSquareReconstruction.every_smaller_input` takes every
specified proper smaller colouring, derives the joint seam-equal boundary word,
uses the existing local square fibre, and reconstructs a proper colouring of
the actual original rotation system. Every retained dart reads back the same
specified smaller colour. The smoothing removes exactly four vertices; it
needs no exterior recolouring or new colouring table.

`BranchedCornerSquareContinuation.every_second_input` applies this inverse to
the five-vertex mixed-diamond replacement, then feeds the resulting single
intermediate colouring to the physical branched repair. It retains the exact
initial restriction, finite proper Kempe history and actual source-map final
readback. The square occurrence, distinct local edges, retained root and
nonlooping seam endpoints remain explicit hypotheses. Spherical and bridgeless
preservation of the second reduction is not asserted by the colour lift.

The [finite geometry replay](branched-square-continuation-replay.json), checked
by `python3 tools/fourcolor/classical/check_branched_square_continuation.py
--check`, finds complete decreasing continuations on the three pentagonal
controls: vertex counts `26 → 18 → 14 → 12 → 8 → 4`,
`38 → 30 → 26 → 22 → 20`, and `44 → 36 → 32 → 30`. Every program-checked
intermediate rotation is simple, cubic, connected, bridgeless and spherical.
The first ends at a tetrahedral map; the others return to the five-or-six-face
class. These are finite geometric tests, not Lean occurrence suppliers or a
general normalization theorem. Triangle reconstruction and independent,
unbounded continuation supply remain to be integrated.

The four-root dependency audit retains only standard axioms. The shared
diamond profile certificate remains in the branched consumer; no original rank
certificate, bulk repair table or complete Four Colour endpoint is used.
No catalogue entry or classical certificate dependency is removed here.

### Triangle continuation and internal branched variation

The [normalization receipt](facial-normalization-measurements.json) records
`FacialTriangleContraction.smaller_class` and `every_smaller_input`. The literal
operation replaces a three-vertex cubic triangle by one vertex, retaining its
three ordered ports. Equal ordered face return and Euler contribution,
together with the connected bridgeless interior replacement theorem, preserve
connected bridgeless spherical cubic maps in any fixed exterior. The exterior
need not itself be connected. Parallel edges remain distinct. The operation
removes exactly two vertices.

Every specified smaller colouring supplies one proper shared port triple.
Each triangle edge receives the opposite port's colour; reconstruction fixes
every exterior dart colour. This is the usual triangle reduction, expressed
on literal open rotations. It does not supply its own occurrence.

`NormalizationNativeBases.cube_colorable` colours the existing literal
eight-vertex cube by alternating two colours along each square rail and using
the third on vertical edges. `tetrahedron_colorable` reuses the endpoint-xor
proof for every simple graph on four vertices. The eleven-root audit checks
9,844 dependency declarations and excludes the classical endpoint and bulk
repair data. Transport from a normalized control to these native bases remains
an explicit obligation.

The [internal-variation replay](branched-internal-variation-replay.json),
reproduced by `python3 tools/fourcolor/classical/check_branched_internal_variation.py
--check`, tests all 264 recognized insertion sites for `B(1,0)` and `B(0,1)` on
the twenty-vertex control and `B(1,1)` on the preserved twenty-six-vertex
control. It checks reconstruction of 19,008 permitted smaller colourings,
including all six palette permutations. These are sites on two finite maps,
not 264 independent graph classes. The respective constructed interiors have
16, 16 and 20 vertices, with 10, 10 and 12 ordered ports and all original chords
retained. The construction geometry follows Brinkmann, Goedgebeur and McKay,
[*The Generation of Fullerenes*](https://arxiv.org/abs/1207.7010v2), Figures 1
and 2.

Every insertion independently supplies a complete mixed-diamond reading that
consumes at least five constructed vertices. The full rotations then admit
strictly decreasing square/triangle continuations to a tetrahedron or cube;
representative counts are `28 → 20 → 16 → 14 → 10 → 6 → 4` and
`36 → 28 → 24 → 20 → 18 → 14 → 12 → 8 → 4`. This is finite program evidence,
separate from the Lean reconstruction contracts. A simple intermediate graph
requirement makes some paths stop at the cube, whose available smoothing would
create parallel edges. The replay stores geometry and counts, not colour or
repair tables.

Constructor recognition and guards, square class preservation, transport of
the controls to the Lean operations and bases, and unbounded internal family
continuation remain open. No catalogue entry, certificate dependency or
measured kernel-time saving is credited by this result.

### A branched construction without a diamond corner

The [supply replay](branched-diamond-supply-replay.json), reproduced by
`python3 tools/fourcolor/classical/check_branched_diamond_supply.py --check`,
tests all sixty admissible `B(1,1)` insertions on the 180-vertex Goldberg
`GP(3,0)` control. Every constructed 190-vertex rotation has no six-, seven-
or eight-port diamond face mask anywhere. The selected source has twelve
pentagons and eighty hexagons; its child has twelve pentagons and eighty-five
hexagons. Every face in both rotations has at most one pentagonal neighbour.
The program checks the complete cyclic orders, connectedness, bridgelessness
and spherical Euler count. These are independent program checks, not a
kernel-certified constructor correspondence or a universal coverage theorem.

This defeats the proposed supply implication from an arbitrary admitted
branched construction to one of the current diamond patterns. The earlier
264 insertion sites were on two small controls and do not establish that
implication. The construction operation follows Brinkmann, Goedgebeur and
McKay, [*The Generation of Fullerenes*](https://arxiv.org/abs/1207.7010v2),
Figures 1 and 2; geometric construction does not itself prove colouring repair.

The same replay retains one complete smaller colouring and checks a physical
two-colour component switch in the actual exterior. That switch changes
ordered ports 5 and 10 and permits a proper colouring of the complete child.
The twenty-vertex constructed interior retains all four original chords and
its twelve ordered ports. Replay verifies the recorded component and the
reconstruction; it does not repeat the search for the source colouring or
the repair history. This is one successful input, not an all-input repair law.

A bounded native geometry replay was stopped for cost; no new Lean theorem
is credited by this experiment. Uniform branched repair, exact recognition,
independently supplied continuing descent and coverage remain open. No
catalogue entry, original certificate dependency or discharging rule is removed.

### Tube decomposition of varying branched controls

The [geometric replay](branched-tube-decomposition-replay.json), reproduced
by `python3 tools/fourcolor/classical/check_branched_tube_decomposition.py
--check`, checks one selected `B(k-2,k-2)` insertion on each Goldberg
`GP(k,0)` for `k = 2,3,4,5,6`. The source constructor has sixty recognized
sites in each control; one resulting map per parameter is replayed here.
The inserted interior and the surrounding map both grow with the parameter.

All five selected controls descend through literal tube shortening,
an exactly identified six- or eight-port diamond, and facial square or
triangle operations. Complete intermediate rotations are checked for
simplicity, cubic degree, connectedness, bridgelessness and spherical Euler
count. The terminal maps are four tetrahedra and one cube.

| Constructor | Vertices through tube steps | Diamond replacement | Terminal |
| --- | --- | --- | --- |
| `B(0,0)` | 86 | 74 | 4 |
| `B(1,1)` | 190 → 130 | 118 | 4 |
| `B(2,2)` | 334 → 254 → 186 → 126 → 78 | 70 | 4 |
| `B(3,3)` | 518 → 418 → 318 → 242 | 230 | 4 |
| `B(4,4)` | 742 → 622 → 502 → 406 → 310 → 214 | 202 | 8 |

Protecting every inserted vertex prevents further tube shortening at the
186-vertex `B(2,2)` stage. Ordinary tube shortening then removes two more
pairs of rows and supplies a six-port diamond. The earlier branch edges
are retained during protected operations; the relaxed operations consume
some of them, whose colouring must be reconstructed by the row law.
The replay checks geometry, not those colouring histories.

This revises the failed immediate-diamond supplier: a preparatory reduction
can expose a usable diamond. It is finite evidence for a decomposition,
not an unbounded occurrence theorem, a Lean fixture bridge, universal
branched repair or a completed induction. No coverage entry is removed.

### Specified-input joint diamond reconstruction with local geometry

The [kernel receipt](joint-diamond-physical-reduction-measurements.json)
records three modules and an eight-root dependency audit.
`JointDiamondPhysicalReconstruction.every_smaller_input` restricts each
specified colouring of the coupled two-vertex replacement to its complete
exterior field. The existing shared profile repairs the reachable relation,
giving a finite history of actual exterior component switches and a proper
colouring of the original fourteen-vertex piece sewn into that exterior.
All eight ports agree with one final exterior witness; exact readback retains
every exterior dart.

`JointDiamondLocalExteriorReduction.strict_reduction` combines this with a
local class-preservation argument. Connectedness and bridgelessness of the
exterior, exact opposite boundary return and wire separation give a
connected bridgeless spherical cubic replacement with twelve fewer
vertices. The proof does not consume the global internal-six cut law.
Physical noncrossing is an explicit hypothesis for reconstruction.

The five geometric replays have the connected bridgeless exterior and
opposite ordered return needed by this local consumer. Their exact
occurrences and physical colouring inputs have not been transported to
Lean. Independent occurrence and guard supply, recursive family closure
and continuing descent remain open. The shared finite diamond profile is
retained; no new colouring table, original certificate replacement or
catalogue compression is claimed.

### Uniform first-row supply in the literal refined source

The [recognition receipt](refined-belt-recognition-measurements.json) records
six Lean modules and a twelve-root dependency audit. The source is built
from twenty coarse triangular cells, subdivided at arbitrary frequency
`k`. Interior edge mates and reversed boundary segments determine every
fine edge. Rectangular coordinates recover all belt vertices and retain
their actual sides and cyclic order.

For every `k ≥ 2`, `RefinedIcosahedralRow.row` constructs the complete
ordered first row directly from that source. `initial_hexagonal` computes
its six-step facial seam and proves its orbit has exactly six darts.
Given the source's bridgeless spherical cubic class and five/six facial
orbit lengths, `initial_reduction` then consumes the existing all-width
two-row law. The whole map loses exactly `20k` vertices. Each specified
proper smaller colouring reconstructs, with exact readback on all retained
exterior darts. No new colour or strategy table is used.

The [source replay](refined-belt-geometry-replay.json), reproduced by
`python3 tools/fourcolor/classical/check_refined_belt_geometry.py --check`,
matches the displayed coordinates to the Goldberg controls at
`k = 1,2,3,4`. It checks complete adjacency and all cyclic stars, retaining
one uniform global reflection. This external representation correspondence
is a finite program check; the row and seam proofs are uniform Lean theorems
for the literal source model.

Global spherical, bridgeless and short-face geometry of that model remains
an explicit input. Transport through branched insertion, the geometry of
the shortened successor, continued occurrence supply and a native recursive
base remain open. This initial recognition result removes no catalogue
entry or original certificate dependency.

### Information loss in an L0 six-port observer

The [kernel receipt](l0-joint-profile-information-loss-measurements.json)
records a fifty-vertex cubic incidence exterior with six pendant ports.
Two proper fields have the same port colours and the same boundary
connectivity for all three Tait colour pairs. Both boundary words admit
the smaller L0 path. A fixed component switch rooted at port zero gives
different successor connectivity; two fixed physical commands give
different colours at port five.

`L0JointProfileInformationLoss.no_deterministic_update` specializes the
earlier generic boundary-observer obstruction to this cubic six-port
setting. Saturated chains certify actual components, with four literal
witness fields rather than a reachability table. The eight-root dependency
audit uses only standard axioms and excludes complete colouring endpoints.

This observer therefore cannot update exactly from its current summary
alone. Concrete histories can retain the lost distinction. The result
does not refute the global L0 repair contract or faithful relational
composition. Planarity, fullerene occurrence supply and a universal
repair theorem are not asserted by these Lean declarations. No catalogue
entry or configuration dependency is removed.

### Uniform physical L0 repair for even-strip exteriors

The [kernel receipt](even-port-strip-kempe-normalization-measurements.json)
records one uniform proof and its twelve-root dependency audit. The exterior
consists of an arbitrary finite cubic four-port piece joined to both ends
of a path. Each end has two joining incidences; each intermediate vertex
has one exposed port. Cubic cut parity forces the path's end edges to have
the same colour.

At every even width, three explicit saturated-region switches normalize
the path. The first two fix all even edges to the end colour; the third
fixes the odd edges to another colour. Saturation is proved for the actual
current bichromatic dart web. The selected regions avoid both joining ends,
so the complete four-port exterior field remains fixed. Every exposed port
then has the third colour.

At width six, that constant word extends through the literal eight-vertex
L0 rim: its edges alternate the first two colours and its chord receives
the third. `EvenPortStripKempeNormalization.l0_from_smaller` removes the
four-vertex old patch from a specified proper smaller colouring, supplies
the physical exterior history and glues the proper larger patch through
the final shared word. Intermediate fields need not extend through the
old patch. No colouring or strategy table is used.

This settles repair for the explicit even-strip subclass. It does not
classify arbitrary six-port exteriors, prove fullerene occurrence supply,
establish recursive class closure or reduce the classical catalogue. The
theorem works on literal incidences without needing planar geometry; a
geometric occurrence bridge for a proposed larger family remains separate.

### Boundary motion and a joint hexagon exchange

The [joint-exchange receipt](l0-hexagon-exchange-measurements.json) records
a uniform boundary obstruction and one literal native repair. For the proper
smaller-path word `3,2,1,2,3,1`, every noncrossing active matching and every
one-pair component-union phase miss `Ready`. Arbitrarily many closed-component
preparations preserve that word and cannot supply a single finishing phase.
This strengthens an earlier finite selector failure; unrestricted repair
remains possible.

The new strand lemma retains all three outside connectors at an alternating
hexagon, including closure of the marked open ends through the removed piece.
When their full matching is noncrossing and connected with the old three
local arcs, it equals the opposite three-arc pairing. Keeping only the two
unmarked connectors loses this implication. This is the combinatorial part
of an exchange law. `SixPortComponentExchange` now retains an arbitrary
whole exterior graph and proves exact terminal connectivity, then strict
inclusion of every terminal's actual component after the exchange. For
finite exteriors its vertex count strictly decreases. Neither strand
length nor exterior size is bounded.

`FacialSixPortPlanarity` supplies the noncrossing condition from actual
spherical cubic rotations and a facial hexagon. If two distinct outside
components joined alternating hexagon vertices, closing one path along a
facial arc would give an exact face cut. The other path would join opposite
labels while avoiding every cut edge, a contradiction. This proof derives
the cut; it assumes no noose or boundary-return witness.

`FacialHexagonColourExchange.physical_exchange` now derives the matching
from a proper edge colouring of the full simple cubic source map. Each
actual two-colour graph is two-regular. Cutting the three selected hexagon
edges gives degree one exactly at its six vertices, and degree two elsewhere.
`DegreeOneBoundaryMatching` extracts the unique other endpoint of each
component, for any finite boundary size. These forced partners give exact
joint connectivity. The proof then constructs one actual maximal-component
hexagon switch and identifies its entire new two-colour graph. If the six
hexagon vertices initially lie in one component of that graph, every marked
vertex component strictly shrinks. No matching, repairable colouring or
progressing exchange is assumed as input.

`FacialHexagonExteriorExchange.exterior_exchange` carries the switch to the
cut-open exterior: original edge identifiers meet only at retained vertices,
so distinct ports do not acquire false adjacency through the deleted piece.
Every edge incident with that piece retains its colour. The marked retained
vertex component through its original root strictly shrinks, uniformly in
graph and strand size. `exists_geometric_minimum` independently supplies a
minimum in the actual boundary-fixed exterior history fibre;
`exists_hexagon_reduced_field` consequently supplies a field without an
absorbed red/purple facial hexagon on the selected red/blue root component.
The rank counts retained
vertices and does not mention successful repair. Histories in this fibre
may leave the smaller-path domain before returning.

`L0BoundaryNormalization.spherical_shore_rim_or_locked` reduces every proper
field on a spherical six-port shore to a literal rim colouring or the
single ordered equality pattern `a,b,c,b,a,c`, with three distinct nonzero
colours. It derives current noncrossing matchings from the spherical cut
geometry. The finite rank uses fifteen nonterminal equality cases, sharing
one colour-renaming argument; each decreasing step uses one current mate
pair. The retained intermediate fields and actual histories compose with
the existing finishing theorem. The unresolved pattern is itself a genuine
smaller-path input. No repair of that remaining pattern is assumed.

`VertexShoreKempeTransport` now transports the actual edge-incidence
histories to port-tangle histories, retaining every original edge colour
and the exact induced primal two-colour graph. `L0ShoreCompletion` supplies
the full source witness and combines normalization with minimization in one
native history. Its guards derive the reversed exterior boundary traversal
without renaming ports. The remaining geometric selection theorem is open;
absence of an absorbed hexagon has not been proved to imply a successful
repair.

On the preserved native input that defeats every two-pair-phase schedule,
one actual closed hexagon switch shortens a marked maximal component from
34 to 16 edges. Two further actual current component switches give a literal
larger-rim colouring. The first boundary-changing field lies outside the
smaller-path relation. The kernel checks complete shared fields, maximal
components, their sizes and reconstruction; the independent source replay
checks the facial hexagon, all three connectors, cyclic stars and the 40/44
fullerene endpoints. It adds no census graph or colouring-class table.

Run `python3 tools/fourcolor/classical/check_l0_hexagon_exchange.py --check`.
`L0HexagonComponentSupply` independently supplies the generic law's exact
exterior relation on this input. It proves literal graph equalities on all
forty vertices, retaining the other current components and the uncoloured
closing path through the removed piece. The source replay checks component
sizes 40 before and 6, 22 or 12 afterwards at the six hexagon vertices.
These augmented geometric components are distinct from the marked physical
edge component with sizes 34 and 16.
Its retained marked component has 33 vertices before and 15 afterwards,
with the same two port endpoints. The replay checks this separately from
the augmented forty-vertex closure.

The source replay also checks the proper full smaller colouring supplied by
the existing path witness and its literal hexagon transposition. Removing
the selected three edges has exactly six degree-one vertices; all other
degrees are two. Its forced matching and actual component sizes agree with
the generic theorem.

The joint-exchange audit admits only standard axioms and excludes complete
Four Colour endpoints. Universal supply of such an exchange, global L0
selection and coverage remain open. No catalogue entry, original certificate
dependency or kernel-time saving is credited.

### A counterexample to the initial hexagon supplier

The [supplier-obstruction receipt](l0-hexagon-supplier-measurements.json)
rejects this proposed implication: failure of every two-pair-phase finish
forces an absorbed alternating facial hexagon on the marked component.
A different native site on the preserved forty-vertex source supplies a
Locked word whose six current bichromatic components all meet the ports.
There is no wholly internal alternating facial cycle. The marked
red/blue component joins ports 2 and 3, at the same end of the removed path.
All 176 two-phase schedules miss `Ready`. The Lean theorem
`L0HexagonSupplierObstruction.no_two_phases` proves the obstruction for
arbitrary finite phase lengths, including switches of closed components.
`initial_transparent` and `no_boundary_avoiding_preparation` prove that no
boundary-avoiding history changes this input.

Three unrestricted actual component switches nevertheless reconstruct a
literal colouring of the larger rim. The complete intermediate fields
are shared, and each port word still extends through the smaller path.
The source replay independently checks both complete native rotations,
their cyclic orders, all retained incidences and the full reconstructed
forty-four-vertex colouring. Run
`python3 tools/fourcolor/classical/check_l0_hexagon_supplier_obstruction.py --check`.
This is a counterexample to the short-phase supplier, not to a claim about
a permanently blocked class or to unrestricted L0. It does not establish
that the displayed field is a global geometric minimum. The proved
hexagon exchange remains valid where its hypotheses apply.

The [geometric-minimum replay](l0-minimum-supplier-measurements.json)
strengthens this counterexample by reversing the same native source path.
The original complete shore field is retained, and the target is the same
oriented graph up to a half-turn of its eight-vertex rim. The marked pair
is now red/purple at the original port zero, which is port three in the
reversed order. Its component has six physical edges and five retained
vertices. `L0MinimumSupplierObstruction.retained_vertex_lower_bound` proves
that every proper field with the complete fixed boundary has at least five
vertices on that component. Twelve local uncoloured paths supply four
internal steps using properness; no complete field is enumerated.
`initial_globally_minimal` consequently proves the absolute minimum, hence
the minimum in the whole physical boundary-return fibre.

The exact half-turn transports Locked, Ready, the arbitrary-length
two-phase obstruction and the literal three-switch rim reconstruction.
Thus the initial-hexagon supplier fails even at a genuine geometric minimum.
The next actual return is nonfacial: a nine-edge cycle bounds one pentagon
and one hexagon. The replay identifies the seven original edges in its
source cut; both sides are connected and have cycle ranks two and thirteen.
This cut does not contradict cyclic five-connectivity. Run
`python3 tools/fourcolor/classical/check_l0_minimum_supplier_obstruction.py --check`.
This sharper witness is still explicitly repairable; no permanently
blocked-class or universal L0 counterexample is claimed.

### From a permanent L0 trap to a pentagon trap

`L0PentagonTrapExtraction.trapped_class_supplies_pentagon_trap` proves a
class-wide extraction theorem. Physical normalization supplies the locked
word. Its marked actual component ends at port two or five, and switching
it constructs a proper colouring of the literal retained three-vertex path
glued to the same complete exterior field. Every auxiliary Kempe history
restricts to an actual exterior history. Closing the exposed pentagon then
reconstructs the literal eight-vertex rim. Hence permanent failure of L0
would supply permanent failure of pentagon extension in that auxiliary.

The [independent replay](l0-pentagon-trap-measurements.json) checks both mate
branches by reversing the same native source path, their complete glued
fields, restrictions of all current components, and literal reconstruction.
Run `python3 tools/fourcolor/classical/check_l0_pentagon_trap_extraction.py --check`.
The universal history theorem is kernel checked; native instance admission
in this replay is program checked. The remaining claim is exclusion of the
extracted pentagon trap using native geometry. No successful pentagon
choice, class exclusion, coverage saving or new reduction is established.

### The current class supplies its shared junction

`PentagonLockedJunction.trapped_class_supplies_junction` applies the existing
five-port support classification to reachable fields in one actual class.
It supplies the canonical boundary by actual histories, including global
palette moves, rather than by selecting from the whole shore's support.
Persistent failure forces both current and updated mates. A destroyed
connection must contain a changed dart; this gives two actual interior
edges, blue and purple, on one old blue/purple component. They meet the
red/blue and red/purple components of the same complete field.

The connectivity core is independent of graph size and planarity. The
class consumer assumes cubicity and noncrossing of actual current mates.
The joint audit checks its canonical-field supply, actual histories and
both coloured meetings. A progressing native exchange and separator supply
remain open; this result excludes no pentagon class.
Replay with `lake build Mettapedia.GraphTheory.FourColor.L0JointExchangeAudit`.

`L0JunctionPlacement.trapped_L0_supplies_exterior_junction` now places the
blue meeting on an original exterior edge. When the supplied meeting lies
on an added path edge, properness forces a shared original seam edge and
actual component paths to it. Both restricted regions are saturated unions
of current exterior components in the same complete field. They need not
be individual components rooted at the original ports. Cubicity and actual
histories are preserved through gluing and ordered-port changes. Its original
five-port noncrossing premise is discharged below; the purple meeting's useful
placement and the progressing exchange remain open. No repair, strict
reduction, coverage or catalogue saving is credited to this bridge.

`L0AuxiliaryPathTransport.boundary_path_iff` proves exact current boundary
connectivity through the retained path. The ten network nodes represent
six original ports, two new ends and two path edges. Each exterior path
between ports is represented by its actual mate. Closed components remain
in the complete field. Auxiliary paths trace into this network, and every
network path lifts back to actual connectivity. Exterior path lengths
remain unrestricted.

`L0AuxiliaryNoncrossing.network_noncrossing` retains a finite diagram
obligation: 51 partial noncrossing six-port mates and eight active path
profiles. A computed label must be constant on every network edge and
separate each possible crossing. These properties are kernel checked;
no colouring table is stored. The resulting five-port noncrossing theorem
is consumed by `L0AuxiliaryPathTransport.trapped_L0_supplies_exterior_junction`,
which requires only the original six-port noncrossing guard. This removes
an auxiliary representation premise, not the successful-choice obligation.
The current-pair network is not asserted to determine future component
changes or a recolouring history. Native unlocking and separator supply
remain open.

### One canonical source field in every hypothetically blocked class

`L0CanonicalSourceField.trapped_class_supplies_source_field` supplies one
complete reached exterior field with word
`[blue,purple,purple,blue,red,red]`. The original smaller path is properly
coloured by the explicit internal values `[purple,blue,red]`. Its actual
mates, all in that same field, are:

| Colour pair | Active port pairs |
| --- | --- |
| red/blue | (0,5), (3,4) |
| red/purple | (1,5), (2,4) |
| blue/purple | (0,1), (2,3) |

Permanent avoidance forces these simultaneous readings. The canonical
auxiliary has three proper path fields; one finishes immediately, and the
other exceptional reading reaches the listed one by actual current
component switches and a global palette switch. Closed components are
included in that palette operation. The earlier path colour is not
assumed on the input.

`rim_or_source_profile` proves that every proper input reaches a genuine
rim witness or the canonical source field. It uses classical case analysis
on class-wide reachability and retains actual histories; it makes no
bounded runtime claim. `first_profile_not_ready` confirms that the source
branch is still a real obstruction to resolve. The apparent split of the
port-pair observations into two triples is not a graph separator. Native
geometric unlocking remains open, with no reduction or coverage credit.

### Marked native pentagons and alternating-region parity

`L0NativeEndFaces.native_end_faces` derives two distinct actual source
pentagons from native endpoint admission, without a supplied face pattern.
Every ordered sector belongs to its own source face. Only sectors two
and five gain one perimeter dart, so the source/target face bounds force
those sectors to change from five to six.

`AlternatingFaceRegionParity.cycle_encloses_another_pentagon` reuses
facial incidence and alternating-cycle parity to construct both connected
facial sides of an actual bichromatic source cycle. The side containing
a marked pentagon has an even pentagon count, hence contains another
pentagon. The proof is uniform in region area and cycle length and adds
no region or colouring table.

These are necessary geometric facts, with no new repair or coverage
credit. The intersection of two alternating pockets need not itself have
bichromatic boundary; no parity or unlocking conclusion is inferred for
that intersection. Joint geometric progress remains open.

### Two marked connections can persist across a pentagon overlap

`L0TwoCurveExchangeObstruction` retains one complete proper canonical
field on the existing native incidence. All three initial matchings have
the forced source pattern. The actual red/blue component at port zero
has eight edges; the blue/purple component at port two has twenty-four.
Switching the first leaves the second's port pair `(2,3)` intact.
Switching the second instead leaves the first's port pair `(0,5)` intact.
Both components are recomputed in their respective intermediate fields.

The solver-free replay checks the same admitted forty-vertex source and
forty-four-vertex target, the ordered ports and complete source colouring.
The marked cycle pockets intersect in exactly one pentagon. Thus the
native geometry and three initial matchings do not force one of these
two selected cross-connections to change. These geometric facts are
program checked; the literal incidence fields, maximal components and
persistent port pairs are kernel checked.

The third colour pair repairs this field: after the red/blue move, an
actual four-edge red/purple component reaches a literal rim colouring.
`physical_repair` and `literal_rim_reconstruction` certify this history
without further search. The example rejects the proposed two-connection
implication, not unrestricted L₀ or a permanently blocked class. It adds
no graph fixture, large colouring table or coverage credit.

```sh
python3 tools/fourcolor/classical/check_l0_two_curve_exchange.py --check
```

`L0CanonicalExchangeLocks.trapped_class_supplies_exchange_locks` supplies
the stronger necessary joint conditions uniformly in exterior size.
Permanent avoidance independently supplies the common canonical source
field and forces all three mates after each of the two marked component
switches. In particular, red/purple must pair `(0,4),(1,2)` after the
red/blue branch and `(1,3),(4,5)` after the blue/purple branch. These
observations concern their complete respective fields and actual histories,
not independent possibilities attached to the ports.

The counterexample's third-pair repair explains why retaining just the
other marked connection was insufficient. The stronger joint conditions
are now proved consequences of permanent failure. A geometric argument
excluding them throughout a native class remains open; no bound on the
number of repair phases or positive family-supply result is inferred.

### Spherical parity supplies a closed exterior component

`L0ClosedComponentSupply.trapped_class_supplies_closed_component` proves
that a permanently avoiding physical class supplies a reachable proper
field with a boundary-free bichromatic component. The hypotheses retain
the endpoint-simple, bridgeless spherical cubic source obtained by sewing
the four-vertex path, two-sided faces and the independently established
six-port noncrossing guard. No favourable initial field or loop is assumed.

Both canonical branch fields complete with the same three internal path
colours. If all exterior components met the ports, the forced matching
packet would give actual source counts `(2,1,2)` before the marked
red/blue switch and `(2,2,2)` afterward. `L0SewnCircuitCount` identifies
these with genuine Kempe components of the sewn source.
`RotationPartialSwapParity.pointwise` uses a finite history of the same
colour pair to compare the two proper completions. Spherical formation
parity forbids the odd total change from five to six.

`L0ClosedCircuitGeometry.trapped_class_supplies_cycle` reflects the source's
endpoint simplicity into the exterior and supplies an actual simple primal
cycle in the boundary-free component. It need not be short or facial,
present initially, or useful for repair. This closes a necessary supply
step; it does not yet supply an unlocking exchange, strict region descent,
universal L0 repair or a coverage replacement. All catalogue counts remain
unchanged. The new proof contains no colouring table.

The loop-bearing field still extends through the smaller path.
`trapped_class_supplies_completed_cycle` retains both the cycle and a
literal full-source colouring agreeing with that same exterior on every
dart; no separate marginal witness is substituted.

### The supplied closed cycle meets the marked component

`L0JointCycleSupply.trapped_class_supplies_joint_cycle` strengthens this
necessary supply. In the canonical field or its actual marked red/blue
branch, a closed red/purple or blue/purple component shares an interior
dart with the current marked red/blue component. The hypotheses are the
same source geometry and permanent avoidance used above. A favourable
loop or junction is not an additional input.

`FourPortHiddenCircuitGluing.component_count` retains every hidden exterior
component in the sewing formula. `ComponentSupportTransport` transports
complete components avoiding a changed region, including their boundary
status. Applied to the actual marked switch, these laws show that if every
closed cross-pair component avoided its vertex support before and after,
all exterior component counts would agree. The full spherical source count
forces the opposite parity. The affected component therefore exists;
proper cubic stars supply its shared actual dart. The result also retains
a simple primal cycle and one complete source colouring reading the same
exterior field on every dart.

`L0JointCycleSwitch.trapped_class_supplies_rerouting` performs the supplied
single-component switch. Every boundary colour stays fixed and the shared
dart leaves the marked red/blue component. Both fields remain reachable
from the initial field and reconstruct with the same internal path colours.
This proves actual component change, not a strict inclusion or decrease in
length: the new marked component can acquire other darts.

Geometric descent, a forbidden source separator, successful unrestricted
L0 selection and native coverage remain open. This necessary supply and
exchange add no colouring table, graph fixture or catalogue reduction.

### Exact face translation of the supplied source exchange

`L0ClosedCycleSourceLift.closed_component_is_single_source_switch` identifies
the supplied exterior flip with one ordinary full-source Kempe switch.
Its two complete readings use the same path witness. Properness forces
every edge of the rooted source component to change, while connectivity
of the original exterior component prevents the changed set from being
several unrelated source components.

`RotationKempeFaceTranslation.source_face_translation` transports the
existing spherical face-potential theorem through faithful graph backing,
including the actual component, edge identifiers and quotient faces.
It fixes the complementary ambiguity by excluding a chosen base face.
`L0JointFaceExchange.trapped_class_supplies_face_exchange` consumes both
this bridge and the independently supplied joint cycle. It returns two
complete source face potentials, related by adding the missing colour
on a nonempty face set whose boundary is precisely the changed component.
The shared actual edge lies on that boundary. Both source witnesses and
the complete physical exterior histories remain retained.

The red/blue support toggles along the entire switched cycle. Other
red/blue circuits can merge into or split from the marked one; a formula
for only that marked region would omit these changes. The exact face-set
interface does not yet assert connected shores, useful descent or a small
primal edge cut. This reuses the existing Tutte--Kauffman mathematics; it
adds no new reduction, colouring table, graph fixture or coverage credit.

### Strict face descent for an actually nested exchange

`NestedKempeRegionExchange.nested_exchange_decreases` proves a uniform
geometric step. Let `A` be an exact facial side bounded by a marked
two-colour component, with connected old exterior. A second actual
component, using one of those colours and the third colour, bounds a face
set `F` contained in `A`. It meets the marked component and avoids the
retained root edge. After its switch, the new marked side `B`, anchored
away from the same outside base face, satisfies `B ⊂ A` and
`B.card < A.card`.

The argument first proves that an old active edge outside the retained
face shore cannot touch that shore. Recolouring inside it therefore keeps
the complete new marked component inside. Connectedness of the old facial
exterior forces that exterior to remain outside the new boundary. The
shared edge is removed from the marked colour pair, exposing a face of
`A` to the exterior and making containment strict. Other interior circuits
may merge or split; none are dropped from the proof. There is no bound on
the exchanged component's length and no colouring table in this theorem.

Nesting is an explicit geometric premise, not an independently proved
consequence of permanent native locking. This is a proved descent branch,
not the universal L0 selection theorem or a solved native subclass. Progress
for escaping exchanges and returns remains open. Catalogue and certificate
counts are unchanged.

The [solver-free replay](check_l0_nested_exchange.py) checks a contained
exchange on the preserved native source: its marked side decreases from
11 faces to 6. It also checks one
[58/62-vertex occurrence](l0-conjugate-exchange-input.json) with both full
canonical packets before and after the marked switch. A prescribed joint
sequence uses components of sizes `34, 8, 38` and misses Ready at every
prefix. Its first move instead admits a finishing component of size 19,
which reconstructs the literal rim. At the prescribed sequence's endpoint
no single component switch reaches Ready. This rejects unconditionally
following that sequence, not selecting an alternative junction, a
whole-class minimum or L0 itself.

These literal geometry and history witnesses are independent program
checks, not kernel-certified fixtures. The
[receipt](l0-nested-exchange-replay.json) keeps that distinction explicit.
Replay with `python3 tools/fourcolor/classical/check_l0_nested_exchange.py --check`.

### A supplied class minimum and its escaping exchange

`KempeFaceRegionConnectivity.exists_component_region` supplies both connected
facial shores of a whole actual Kempe component in the literal spherical
rotation system. The argument uses boundary saturation: a nonempty facial
boundary contained in one component must contain the entire component.
Dual connectivity then identifies each putative shore piece with the whole
shore. It retains the original quotient faces and all component edges.

`L0MinimumMarkedRegion.trapped_class_supplies_minimum` selects a least-area
side over complete source witnesses of all physically reachable canonical
fields. Their histories may use all three pairs and closed components,
leave the smaller-path domain and increase intermediate defects. The
hypothetically blocked class supplies the initial canonical field; neither
a favourable colouring nor a minimum is assumed.

`marked_partner` preserves this same facial side under the marked red/blue
switch. `minimum_rejects_nested_exchange` consumes strict descent: an actual
boundary-neutral cross-pair exchange contained in the side and meeting the
marked component would reconstruct a smaller reached witness. Finally,
`trapped_class_supplies_escaping_exchange` applies the existing parity-based
joint-cycle supplier at that minimum or its equal-area partner. It supplies
an actual closed cross-pair component meeting the marked one, an exact
source switch reading the literal exterior operation, and a nonempty
facial side that is not contained in the minimum.

This isolates the remaining geometry. Escaping the minimum is not a
contradiction, a small primal edge cut, or successful colouring selection.
The pentagonal/hexagonal hypotheses have not yet forced a useful exchange
or resolved its returns. No native subclass, universal L0 repair, coverage
entry or certificate dependency is discharged by this necessary condition.

### Interior pentagons and the scope of mixing theorems

`L0InteriorPentagons.native_not_three_colourable` proves that the literal
retained facial dual of a native L0 exterior has no proper three-colouring.
It keeps the original source faces and precisely those source edges with
an exterior dart, deleting the three internal path edges. Sphere curvature
supplies twelve pentagons. Every face meeting the removed path belongs to
one of the six ordered sectors, so at least six pentagons remain wholly
interior. Each retains the actual neighbouring odd wheel, obstructing a
three-colouring.

Thus [Mohar's Corollary 4.5](https://users.fmf.uni-lj.si/mohar/Reprints/2006/BM06_GTP06_Bondy_KempeEquivalence.pdf),
which gives connectivity of four-colourings for three-colourable planar
graphs, cannot be applied directly to these duals. No mixing theorem is
imported as a Lean axiom. The obstruction does not establish distinct
Kempe classes, failed L0 repair, or a useful joint exchange. It earns no
catalogue, certificate or coverage reduction.

### Nonsingular strands supplied inside the class minimum

`RotationNonsingularStrands` proves the local counting law on actual
source-face rotations: for each edge colour a pentagon has one nonsingular
incident edge and a hexagon has zero or two. `PairedDartStrands` preserves
the original edge involution and face incidences in a graph on selected
darts. `FullereneNonsingularStrands.pentagon_supplies_strand` uses its
degree-one endpoint matching to supply a path from every prescribed
pentagon to a different pentagon, through hexagonal intermediate faces.
Curvature gives twelve endpoint darts for each colour. Parallel dual
edges retain separate darts.

`L0NonsingularStrandSupply.trapped_class_supplies_internal_strand` supplies
one such purple path inside the same reached whole-class minimum used by
the joint-exchange argument. The base face is fixed at ordered sector zero
before minimizing. The opposite root-end pentagon is inside, and a purple
strand cannot cross its red/blue boundary. Every strand edge has a literal
retained exterior dart; the only purple edge of the removed path borders
the fixed outside base face.

The source field has an exact three-colour encoding and decoder. No
colouring is selected for its repair effect. The path length and mutual
strand intersections remain unrestricted, and no bounded-width strip or
compatible strand exchange follows from this supply theorem alone.
Successful selection, descent and unrestricted L0 remain open. Catalogue,
certificate, coverage and kernel-savings credits are unchanged.

### A canonical return can lose an intermediate region decrease

`L0BoundaryRoundTripObstruction` reuses the literal source-parity-return
incidence. Two actual blue/purple boundary components cover every active
edge. Switching both and globally permuting those colours restores the
identical complete field. The component identities, exact port footprints,
absence of a closed blue/purple component and physical palette history are
kernel proved. From the same complete intermediate field a different
red/purple component instead produces a literal larger-rim witness.

The independent native replay has marked areas **13 → 2 → 13**, anchored
at the same original root faces. Both source and replacement are spherical,
three-vertex-connected cubic rotations with twelve pentagons and remaining
faces hexagonal. Geometry and face counts are program checks; they are
kept distinct from the kernel colouring statements. The replay also checks
the complete reconstructed 62-vertex colouring.

Run `python3 tools/fourcolor/classical/check_l0_boundary_round_trip.py --check`.
The input and receipt are `l0-boundary-round-trip-input.json` and
`l0-boundary-round-trip-replay.json`. One initial field, three derived
cached fields and three actual component traces are stored; no colouring
orbit census is added.

The rejected claim is that this canonical normalization preserves a strict
intermediate region decrease. The intermediate E word is outside the
existing C/D minimum domain. The example is not a whole-class minimum or
a permanently blocked class, and does not refute unrestricted L0 repair.
Catalogue, certificate and coverage credits are unchanged.

### A uniform repair for the red closing hexagon

`L0RedClosingNative.marked_pair_rim_repair` handles the first non-shared
corner of an actual marked pair of pentagons. The source field has the
canonical smaller-path readings, and the opposite edge of its forced
closing hexagon is red. The exterior has arbitrary finite size.

Facial periods derive the closing edge. Properness propagates the same
source colours through the thirteen local stars. Girth separates the
eight cap vertices; cubic parity and cyclic five-edge connectivity expose
all six passive slots. This excludes the remaining potential collisions
and supplies the exact original path occurrence and ordered ports.

The actual repair is two component switches: the eight-edge red/blue cap
perimeter, followed by the four-edge red/purple path through the closing
hexagon. `first_component` and `second_component` prove that these are
whole current exterior components. The second uses the complete field
produced by the first. The final word `(purple,red,purple,blue,red,blue)`
has an explicit nine-edge larger-rim witness. All other exterior darts
retain their values. There is no new repair table or complete Four Colour
dependency. The source supplier and consumer have a fifteen-root audit.

Run `python3 tools/fourcolor/classical/check_l0_red_closing.py --check`.
The input and receipt are `l0-red-closing-input.json` and
`l0-red-closing-replay.json`. They reuse one native 40/44 source and two
previously retained fields, checking the exact rotation trace, every
possible source cyclic cut of at most four edges, actual current
components and literal reconstruction. The blue control's analogous
second component has thirteen edges and does not finish. These fixture
checks are independent program evidence; the uniform theorem is Lean
checked. The blue branch, larger marked regions and classwise supply
remain open. Catalogue and certificate counts are unchanged.

### A shared blue-window lens and single-contact growth

`L0BlueClosingLens.locked_readings_supply_lens` uses one actual nine-port
outside field for both local attachments. Four locked connections and
noncrossing force a particular red/purple lens. The transport preserves
exact joint reachability, allows coincident contacts and places no bound
on outside path length.

`L0BlueClosingNative.marked_pair_outside` derives an alternative native
interface: twelve core vertices and eight exposed ports, retaining the
last original path vertex outside the core. Thus extra returns at that
vertex are retained. The marked pentagons, canonical original path colours
and blue closing edge supply all thirteen distinct readings. Cap exposure,
colour and girth exclude every additional core edge. Blue matching edges
stay on their own side; the eight-port cut bound then supplies a connected
complement. The complete dart occurrence derives its literal boundary
return and spherical noncrossing for every proper current outside field.
The same source field restricts to a proper word with four purple and four
red ports. No matching or successful future field is an input.

`SimpleGraph.Coloring.single_contact_cycle_grows` proves a uniform exchange
law. When two actual colour-pair cycles share exactly one edge, the
cross-component switch puts every other marked edge and two new edges
in one strictly larger component. Removing a vertex from the old cycle
supplies connectedness; the local star hypotheses are explicit. There is
no assumed future colouring or progressing component. The theorem does
not supply single contacts after subsequent moves or treat multiple contacts.

`L0SingleContactGrowthExample` applies the law to the retained blue source.
Lean checks the actual eight-edge cycles, their sole contact, the fixed
original path including its ports, and exact marked-component growth
from eight to forty edges. The fifty-three-root audit permits only standard
axioms and excludes repair tables and the complete Four Colour theorem.
Run `python3 tools/fourcolor/classical/check_l0_blue_junction.py --check`.
The replay matches the literal Lean incidence and field, checks the native
40/44 geometry and both attached readings, then reconstructs the larger
rim after the closed switch and a current thirteen-edge red/blue component.
Native fixture geometry and that final fixture reconstruction are program checks.
Run `python3 tools/fourcolor/classical/check_l0_blue_core.py --check` for
the core's literal source correspondence, closed blue matching, actual
eight-port cyclic return and both joined path readings. The geometric
source theorem is kernel checked.

`L0BlueClosingLockTransport.permanent_supplies_lens` derives the four
joint connections from permanent avoidance in the original six-port
exterior. The two readings use actual complete fields linked by the
marked switch. The path contraction retains arbitrary outside excursions,
coincident contacts and returns at the old tip.
`L0BlueClosingComponent.permanent_exchange` then supplies a whole current
red/purple component meeting no original port and intersecting the marked
red/blue component in exactly one original edge. Its actual switch
preserves properness and every original boundary colour. The component
is derived from the blocked branch, rather than selected as a premise.
The native source profile, geometric guards and noncrossing of all
original six-port fields remain explicit hypotheses. Existing native
geometry supplies the core profile and exposure under its stated scope.
`RotationShoreKempeLift.closed_component` lifts a boundary-free shore
component to exactly one whole source component, with no bound on the
source or deleted region. `switch_commutes` retains the complete field on
every native dart and fixes every source edge incident to the deleted side.
`L0BlueSourceGrowth.permanent_growth` consumes this lift and the native
supplier. Deleting the sole contact from the marked source cycle leaves
a connected seven-edge path. Its surviving edges and two new edges join
one strictly larger current source component under the actual switch.
The source remains Tait and its restriction is exactly the native exchange.
Every edge touching the original four-vertex path stays fixed.
The enlarged component need not bound two pentagons. Continued supply for
larger marked regions and multiple-contact exchanges remain open.
The input is reused; no new graph, colouring census or repair table is added.
Universal native selection and all classical counts remain unchanged.

`L0BlueClosingPreparation.repairs_or_middle` gives a further native
classification. The current red/blue source component at the closing
hexagon edge is defined from the same complete field. If it misses the
old path's middle edge, the corresponding whole native component has no
original ports. Switching it fixes the cap and path and gives every
reading of the red closing profile. The existing red repair then
reconstructs the literal rim through that identical intermediate field.
`indexed_trapped_forces_middle` consequently forces the closing and middle
source edges into the same actual component in every permanently blocked
blue input. The connected-middle branch is not resolved by this argument.

Run `python3 tools/fourcolor/classical/check_l0_blue_preparation.py --check`.
One switch of the existing red fixture derives the blue input; preparation
returns the exact original red field. The three actual native components
have 20, 8 and 4 edges. The final literal colouring is checked on the
complete larger map. No graph or literal field is added. This replay is
program evidence; the uniform dichotomy, source-profile transport and
composed reconstruction are kernel checked.

`check_l0_larger_contacts.py --check` replays a precise failure of extending
the supplier using only the two complete local boundary-lock packets.
It uses the preserved 58-vertex source and its recorded marked switch;
all current components are recomputed. Every closed cross component
meeting the marked thirty-edge source cycle in either of these two fields
has nine or ten contacts. Thus these packets and native geometry do not
force a one-contact component in either phase. A nine-contact switch
nevertheless grows the source component from thirty to forty-two edges,
fixing every edge touching the old path. The compact receipt is
`l0-larger-contacts-replay.json`. This is independent program evidence
about these two fields, not a kernel-certified obstruction or a claim
about every history in their Kempe class. A literal rim repair remains
available; permanent blocking and failure of L0 are not exhibited.

### One blue window reaches finishing within its own physical class

`L0BlueWindowSelection.reachable_ready` proves a class-selection law for
the literal nine-vertex native patch sewn to a finite cubic outside with
nine ordered contacts. Every proper blue input reaches `L0RimCoclosure.Ready`
in its original physical Kempe class. The outside can have arbitrary size;
its actual matching must be noncrossing for every current proper field.
No favourable future colouring or independent matching is assumed.

The argument uses the established
[block-count reducibility principle](https://arxiv.org/html/1907.04066v2#S2),
refining counts by the local field and one original Kempe class. The
sewn, wholly local and common-palette exchanges are actual fibre
bijections. Wholly local exchanges preserve the complete outside, including
observations of other colour pairs. Twenty partitions and 82 exchange or
zero-count laws force the blue input count to vanish in a permanently
blocked class. A literal blue input gives a positive count.

The finite base consists of sixteen local profiles, 194 count variables
and 102 balance descriptions. Their arithmetic checks in 2.5 seconds;
all local descriptions check in about one minute. The source descriptions
are flat packed natural-number arrays. This proof enumerates neither the
outside's colourings nor its Kempe classes. Applications reuse the theorem
without rerunning the discovery linear programme.

Run `python3 tools/fourcolor/classical/check_l0_blue_class_counts.py --check`.
The replay independently checks exact count cancellation and the preserved
source's complete nine-contact decomposition and same blue input field.
It adds no graph, colouring model or colouring orbit table. The
25-root dependency audit finds only standard axioms and excludes complete
Four Colour, old repair tables and the earlier blue preparation theorem.

`L0BlueNativeRepair.marked_pair_rim_repair` now supplies the native bridge.
Two marked pentagons and the canonical original path readings determine
the thirteen source stars. All nine candidate contacts leave: a return
would delete a leaf from a connected complementary shore while creating
two facial boundary orbits, contrary to spherical bond geometry. A general
complementary-shore theorem supplies noncrossing for every proper outside
field, without assuming that this complement is connected. The exact sewn
isomorphism retains all vertices, dart mates and six original ordered
ports. Selection and the existing finishing phase share the complete
intermediate exterior; the reconstructed larger rim is a literal witness.

`PortTangleKempeAtomicHistory.History.toAtomic` refines every saturated-region
history into finite single current maximal-component switches. Closed
components are included. `L0MarkedPairNativeRepair.marked_pair_rim_repair`
combines the blue count argument and direct red repair: proper source stars
force exactly those two closing colours. No later matching, embedding or
successful colouring is supplied as a hypothesis. The source must have
the stated marked component, canonical path readings, spherical cyclic-five
geometry and adjacent five/six face bound; its exterior has no size bound.
The 31-root native audit finds only standard axioms and excludes complete
Four Colour and old repair tables.

This proves a source-subclass repair, not universal occurrence supply.
Other path readings and larger marked regions remain open. No new strict
reduction or runtime bound is established; the 633/629/336/32 ledger is
unchanged.

### A published opposite-pair lock survives the literal L0 repair

`L0LockedDiagonalBridge` reads two complete dual potentials from the same
preserved dodecahedral exterior fields. Both are proper on the a-graph in
[Tilley, Figure 6.1](https://arxiv.org/abs/1511.06872v7), and retain equality
on its designated opposite pair. The actual component repair instead
identifies the middle deleted diagonal and colours the larger L0 rim.
The potential equations, properness and existing actual repair are kernel
checked. This is reuse of the existing repair, not an additional reduction.

Run `python3 tools/fourcolor/classical/check_l0_locked_diagonal_bridge.py --check`.
The compact receipt pins the existing input and new proof. It checks the
native endpoints, embedded icosahedral dual, deleted diagonals and the
single six-state vertex-colouring class modulo global palette. Both
potentials belong to that class, which keeps the designated pair equal.
The class and geometry checks remain independent program evidence; no
orbit table is stored. The published lock therefore obstructs a different
reconstruction, not this literal L0 rim. Universal selection remains open.


## Capped triangle strips: exact scope and failed transport

The [focused geometry audit](capped-triangle-strip-audit.json) identifies
configurations 4, 7, 13 and 17 with one explicit structural domain. The core
is the square of a path on `q` vertices: two core positions are adjacent
exactly when their path distance is one or two. The two ends have prescribed
degree five and all other core vertices have prescribed degree six. The
complete ordered ring has length `q+4`.

| Configuration | Core vertices | Ring | Current repair dependency |
|---|---:|---:|---|
| 4 | 4 | 8 | Existing coupled diamond profile |
| 7 | 5 | 9 | Original configuration certificate |
| 13 | 6 | 10 | Original configuration certificate |
| 17 | 7 | 11 | Original configuration certificate |

All adjacencies, prescribed degrees, cyclic stars and ordered rings are
checked against the pinned RSST free completions and the pinned Lean
construction programs. A corrupted boundary order is rejected. These
representation checks are independent program evidence. Complete tubular
rows and the expanded capped-ladder family are different geometries; their
existing reduction theorems do not automatically cover this open chain.

There is one actual end-extension operation for the three successive
catalogue members. Subdivide a boundary triangle at a pentagonal end, then
insert a three-neighbour fan that moves the old boundary vertex inside.
Complete rotation isomorphisms identify the outputs with configurations 7,
13 and 17. The colouring correspondence retains both the ordinary-parent
branch and the equal-endpoint contracted-parent branch, together with the
old cap colour and the fan's fresh colour. Independent enumeration verifies
the correspondence in both directions. This is a construction and joint
witness recurrence; it is not yet a repair-preserving recurrence.

The audit also distinguishes the degree-seven hub with **four** consecutive
pentagons (configuration 24) from the four-vertex `(7,5,5,5)` diamond. The
latter retains its previously checked 882-word abstract Kempe obstruction.
That predicate is not asserted to be a physical exterior. Existing
pentagonal/mixed diamond reductions cover the `(5,5,5,5)` and `(6,5,5,5)`
patterns under their proved embedded-map hypotheses; neither the longer fan
summary nor the new degree-seven representation is an unbounded repair law.

[TriangleStripTransportObstruction](../../../lean/fourcolor-classical/MettapediaFourColor/TriangleStripTransportObstruction.lean)
proves a concrete failure of the proposed pointwise transfer. Start from a
proper colouring of configuration 7's generated free completion. Add a
retained-edge boundary ear and a three-neighbour fan, using the existing
witness constructors. The resulting joint trace cannot colour the generated
configuration 13: two adjacent target vertices would be forced to the same
colour. The proof also supplies a complete target colouring after changing
the boundary. The program verifies that this change is one actual component
switch in the exterior ten-cycle. Thus the failure concerns the specified
pointwise reconstruction, not either configuration's reducibility or a
trapped Kempe class.

The five-root dependency audit uses only standard axioms and excludes the
complete theorem, original configuration repair roots and bulk repair data.
No coverage entry or original certificate is removed. Uniform strip repair,
its geometric supply and a successful repair-preserving extension remain open.

```sh
python3 tools/fourcolor/classical/audit_capped_triangle_strip.py \
  --configurations CONFIGURATION_SOURCE \
  --check tools/fourcolor/classical/capped-triangle-strip-audit.json
```

The separate Lean leaf gate is
`lake build MettapediaFourColor.TriangleStripTransportObstructionAudit`.

### Retaining the cap choice does not make both choices available

[TriangleStripCapSelectionObstruction](../../../lean/fourcolor-classical/MettapediaFourColor/TriangleStripCapSelectionObstruction.lean)
rules out a stronger repair premise: reaching a boundary that admits two
different cap colours. One colour-counting argument works for any graph
whose cap meets the first three consecutive boundary vertices. Two cap
choices require the first and third boundary colours to agree. An exterior
chord between those vertices prevents this in every exterior colouring.
Both source presentations, configurations 7 and 13, consume this argument.

The nine-port example is an actual planar triangulated disk. Its cyclic
rotation, facial boundary, triangular inner faces and Kempe closure are
proved in Lean. It has a complete colouring compatible with configuration 7.
Nevertheless, no repair against that exterior reaches the stronger domain,
even if the entire exterior colouring changes. The obstruction is therefore
not a failure of one arbitrary colour choice. It does not refute full strip
repair, end-extension with coupled choices, or a theorem with stronger
minimal-counterexample hypotheses.

The [small replay receipt](strip-cap-selection-obstruction.json) also retains
two parent witnesses with the same whole boundary and different cap colours.
Their possible ordinary-growth output traces are disjoint. This prevents
reconstructing a selected parent witness from its boundary alone; it does
not prevent an exact boundary relation from retaining all witness fibres.
The source bridge, gluing into a triangulated sphere and this memory test
are independent program checks. No colouring or matching table is stored.

The nine-root audit excludes the complete theorem and original repair
certificates. The unconditional ledger remains **633 / 629 / 32**. This is
a counterexample to the stronger premise, not a new family reduction.

```sh
python3 tools/fourcolor/classical/audit_strip_cap_selection.py \
  --configurations CONFIGURATION_SOURCE \
  --check tools/fourcolor/classical/strip-cap-selection-obstruction.json
```

The corresponding leaf gate is
`lake build MettapediaFourColor.TriangleStripCapSelectionObstructionAudit`.

### Deleting a cap can cross a whole-source Kempe class

[TriangleStripPartialRepair](../../../lean/fourcolor-classical/MettapediaFourColor/TriangleStripPartialRepair.lean)
tests the actual end growth from configuration 7 to configuration 13.
The intermediate graph retains the old boundary edge, adds the ear and fan,
and uses a fan-triangulated exterior on ten distinct ports. The end flip
deletes edge 0--1 and adds edge 9--14. Both resulting sixteen-vertex graphs
are connected planar triangulations. The complete core stars of the source
and target presentations are retained, including the target degree word
`5,6,6,6,6,5`.

For the displayed source colouring, each pair of colours has one connected
support. The existing palette-rigidity theorem therefore proves that every
finite whole-source Kempe history preserves equality of colours at 9 and 14.
Such a history cannot supply the new diagonal. This is an obstruction to
transporting that supplied whole witness while keeping every source vertex
properly coloured throughout. It is not a trapped class of the exterior, or
a refutation of strip reducibility or existential joint-witness transport.

Deleting precisely cap 9 permits three actual component switches. Each
component is reread in the resulting state and certified saturated. The
cap is then restored with a missing neighbour colour. The reconstructed
colouring works on both full graphs, although it is outside the initial
whole-source Kempe class. The proof retains this partial history and the
complete target colouring together.

The [replay receipt](strip-partial-repair.json) checks the pinned source
bridges, cyclic stars, diagonal flip, six connected supports and three
switches. Replay performs no colouring search or class enumeration. The
sixteen-root Lean audit uses only standard axioms and excludes original
repair certificates and the complete theorem. This test changes the allowed
reconstruction operation; a uniform strip repair and its geometric supply
remain open. The unconditional ledger remains **633 / 629 / 32**.

```sh
python3 tools/fourcolor/classical/audit_strip_partial_repair.py \
  --configurations CONFIGURATION_SOURCE \
  --check tools/fourcolor/classical/strip-partial-repair.json
```

The corresponding leaf gate is
`lake build MettapediaFourColor.TriangleStripPartialRepairAudit`.

### A strict strip reduction with degree-five and degree-six ambient vertices

[TriangleStripStrictRepair](../../../lean/fourcolor-classical/MettapediaFourColor/TriangleStripStrictRepair.lean)
strengthens the whole-colouring obstruction to a genuine strict reduction.
The target is a 34-vertex spherical triangulation with twelve degree-five
and twenty-two degree-six vertices. It contains configuration 7, with core
degree word `5,6,6,6,5`. Delete its new pentagonal end and add the two
diagonals triangulating the hole: the source has 33 vertices and contains
configuration 4, with core degree word `5,6,6,5`.

Six connected walks certify that every whole-source Kempe history from the
displayed colouring only renames colours. All four colours remain around
the missing vertex, preventing reconstruction from that whole-source class.
This includes arbitrary finite adaptive histories. It does not refute a
repair that temporarily removes interior vertices or discards the auxiliary
diagonals. The same fixture has such a repair: delete the neighbouring cap,
discard both diagonals, switch one saturated component, and restore the two
caps. Lean retains that history and its complete target witness together.

The seventeen-root audit proves planarity, ambient degrees, exact adjacency
changes, strict descent, the whole-history obstruction and the partial
reconstruction. It excludes the complete theorem and original repair
certificates. The [small receipt](strip-strict-repair.json) additionally
checks the full source and target occurrences, cyclic stars, ordered rings
and all cycles of lengths three through five. There are no separating
triangles or quadrilaterals; each separating 5-cycle isolates one vertex.
These last short-cycle assertions are program checks, not a Lean theorem
of internal 6-connectivity. Replay performs no colouring search or class
enumeration.

The obstruction concerns the specified whole-source repair contract. A
uniform strip repair with supplied compatible choices remains open; no
additional independent certificate is removed. The ledger stays
**633 / 629 / 32**.

```sh
python3 tools/fourcolor/classical/audit_strip_strict_repair.py \
  --configurations CONFIGURATION_SOURCE \
  --check tools/fourcolor/classical/strip-strict-repair.json
```

The corresponding leaf gate is
`lake build MettapediaFourColor.TriangleStripStrictRepairAudit`.

### One forest argument repairs both strict strip examples

[PentagonDiagonalWeakening](../../../lean/fourcolor-classical/MettapediaFourColor/PentagonDiagonalWeakening.lean)
proves a conditional repair law for arbitrary surrounding graphs. Triangulate
a five-sided hole with two diagonals from one port. If the source colouring's
two relevant bichromatic graphs are forests, deleting the diagonals separates
an actual component. One switch, or none when a colour is already free,
prepares a colouring of the weakened graph that extends across the hole.
The proof supplies the component and handles every local palette case; it
does not assume that the desired exchange is already available.

The theorem retains a physical GSLT history of length at most one, a shared
colouring on every retained vertex, and the reconstructed full colouring.
Adding the missing vertex is a strict increase in vertex count, so the
reverse operation strictly reduces the graph. There is no restriction on
the surrounding graph's size or on the component's size. The five observed
ports do not bound the information carried by that entire component.

[PentagonWeakeningConsumers](../../../lean/fourcolor-classical/MettapediaFourColor/PentagonWeakeningConsumers.lean)
uses this one theorem for the 33→34 example above and a different 15→16
example, corresponding to `R004→R007` and `R007→R013`. Four independent
elimination orders supply the two forest hypotheses in each example.
The second consumer includes complete adjacency, exact deletion and both
prescribed core degree words. The [replay receipt](pentagon-weakening-consumers.json)
also checks planar cyclic stars and complete ordered-ring occurrences
against the pinned source configurations. Replay uses neither a colouring
search nor a class table.

This establishes a shared conditional repair argument. It does **not** show
that every strip occurrence, or every relevant source colouring class,
supplies those forests. That supply theorem remains open. No additional
independent configuration certificate is replaced: the ledger remains
**633 / 629 / 32**. The seventeen-root audit excludes the complete theorem,
original repair certificates and the earlier literal repaired witness.

The core argument now uses only the actual deleted diagonal's bichromatic
bridge property. Cycles elsewhere in the graph are allowed. The theorem
`reconstruct_of_bridge` works for an arbitrary ordered port list when the
two endpoint colours are unique on that interface. Both pentagon palette
cases use this same `release` argument; forests are a sufficient way to
supply its hypothesis. This strengthens the conditional repair domain
without asserting that geometric occurrence supplies a usable bridge.

```sh
python3 tools/fourcolor/classical/audit_pentagon_weakening.py \
  --configurations CONFIGURATION_SOURCE \
  --check tools/fourcolor/classical/pentagon-weakening-consumers.json
```

The corresponding leaf gate is
`lake build MettapediaFourColor.PentagonDiagonalWeakeningAudit`.

### Uniform reconstruction around an even wheel

[Franklin's 1922 even-wheel argument](https://doi.org/10.2307/2370527)
has a shared reconstruction in `EvenWheelListRepair` and
`EvenWheelJointRepair`. The circumference is any even integer at least two;
the plane-wheel applications have circumference at least six. The exterior
is an arbitrary graph. Each petal's exterior neighbours lie in a shared set
of hats together with one designated free neighbour; the hats are independent.
Every smaller-graph colouring reconstructs, retaining the same complete exterior
colouring. No exterior Kempe-class or favourable-colouring hypothesis is used.

The source is the explicit graph quotient identifying the hub, petals and
hats. When every hat meets a petal, its collapsed fibre is connected. Finite
vertex cardinality strictly decreases. The common list proof uses
alternation when the forbidden colours are constant and a cut followed by
greedy colouring otherwise. It has no circumference-dependent certificate.
The colour representation is reused from Gonthier/Werner and Emery.

`EvenWheelConsumers` supplies the incidence and independence hypotheses for
two different wheels and proves their degrees, reconstruction for every
source colouring, connected contraction fibres and strict decreases
**18→7** and **26→10**. The first has a degree-six hub, two adjacent pentagons
and four hexagons; the second has a degree-eight hub and eight hexagons.
The [small replay receipt](even-wheel-repair.json) checks the complete
adjacency, cyclic orders and ordered ring correspondence of the first disk
with **R019**, and program-checks planarity of both sources and targets.

This standalone model has explicit geometric hypotheses. The native
planar-quotient proof and the complete assembly below discharge them for
actual matched-wheel occurrences and replace R019's original repair.
The independent source-disk bridge remains program evidence; quiz
recognition is a separate Lean theorem. General family coverage remains
open.

```sh
python3 tools/fourcolor/classical/audit_even_wheel_repair.py \
  --configurations CONFIGURATION_SOURCE \
  --check tools/fourcolor/classical/even-wheel-repair.json
python3 tools/fourcolor/classical/replay_family.py \
  --reference lean/externals/fourcolor --mettapedia lean/mettapedia \
  --package lean/fourcolor-classical --output REPLAY_OUTPUT \
  --modules EvenWheelListRepair EvenWheelJointRepair EvenWheelConsumers EvenWheelRepairAudit
```

The corresponding leaf gate is
`lake build MettapediaFourColor.EvenWheelRepairAudit`.

The geometric bridge now has an arbitrary-degree boundary theorem in
`EvenWheelBoundaryReading`. The actual hub rotation constructs its petals.
At each petal it reads the entire star, shares the final position with the
next petal, and assigns every exterior neighbour to one joint interface.
This completeness statement assumes every petal has degree at least five.
Facial triangles and chorded four-cycles prove that the owned boundary
positions are distinct, stay outside the core and are not adjacent to the
hub. This generalizes the argument previously specialized to seven-wheel
layouts; no injective port map is assumed.

`EvenWheelNativeBoundary` supplies those short-cycle hypotheses from the
native graph-backed minimal-counterexample theorems. A degree-six hub with
two consecutive degree-five neighbours and four degree-six neighbours has
ten actual distinct boundary positions. A degree-eight hub with eight
degree-six neighbours has sixteen. Both use the same general proof.
These are native recognition results, separate from the closed example
colourings above. Planar quotient admissibility and classical replacement
remain open; no additional independent certificate is removed.

The fifteen-root `EvenWheelBoundaryAudit` checks the common geometric
dependencies and standard axioms, excluding the complete theorem, the
retained P2 certificate set and original reducibility certificates.

```sh
python3 tools/fourcolor/classical/replay_family.py \
  --reference lean/externals/fourcolor --mettapedia lean/mettapedia \
  --package lean/fourcolor-classical --output REPLAY_OUTPUT \
  --modules EvenWheelBoundaryReading EvenWheelNativeBoundary EvenWheelBoundaryAudit
```

The native independent-hat guard is now proved in
`EvenWheelIndependentHats`. Mark the starts of adjacent degree-five pairs;
a petal has degree five precisely when a mark is there or immediately
before it, and otherwise has degree six. Retain the hats at unmarked rim
edges. The same proof excludes every edge between those actual retained
hats, uniformly in the hub degree. This geometric result does not require
evenness or disjoint marks; those are separate reconstruction conditions.

The geometric reason is reusable. `InducedFiveCycleCrossings` proves that
an induced dual five-cycle crosses a matching of primal edges.
`InducedFiveCycleShore` uses the native Birkhoff five-cut theorem to obtain
a five-vertex shore and connected-side Euler to supply a whole face there.
`InducedFiveCycleFilling` proves that face is pentagonal and gives a common
degree-five neighbour of the original dual cycle. An alleged edge between
retained hats produces such a cycle through the hub. Its degree-five
common neighbour would be a petal touching two retained hats, contrary to
the marked degree profile.

`EvenWheelHatConsumers` applies this argument at both the degree-six
one-pair profile and the degree-eight all-hexagon profile. The eighteen-root
`EvenWheelHatAudit` verifies shared geometric dependencies and standard
axioms, excluding the complete theorem and original repair certificates.
It supplies a missing geometric guard, not a new catalogue elimination.

```sh
python3 tools/fourcolor/classical/replay_family.py \
  --reference lean/externals/fourcolor --mettapedia lean/mettapedia \
  --package lean/fourcolor-classical --output REPLAY_OUTPUT \
  --modules InducedFiveCycleCrossings InducedFiveCycleShore \
    InducedFiveCycleFilling WheelHatReading EvenWheelIndependentHats \
    EvenWheelHatConsumers EvenWheelHatAudit
```

The attachment bridge is now proved in `EvenWheelAttachmentReading`.
Disjoint pair marks give one actual free neighbour at each petal; the two
petals of a pentagon pair share exactly the same designated vertex.
Complete cyclic stars prove that every exterior neighbour is either free
or a retained hat. Star positions and the short-cycle geometry also prove
that free neighbours stay outside the retained set.

`EvenWheelAmbientModel.iso` identifies the entire actual graph with the
joint wheel model, preserving all exterior vertices and edges.
`EvenWheelNativeRepair.source_eq` identifies the smaller graph with the
literal map of the actual graph by its quotient. Its `reconstruct` theorem
then consumes the shared list proof: every quotient colouring lifts with
the entire exterior colouring and hub colour unchanged. The same quotient
is surjective, its collapsed fibre is connected, and its vertex count
strictly decreases. The native parameter domain is an even hub degree at
least six, disjoint adjacent pentagon pairs, and degree-six petals at all
unpaired positions.

`EvenWheelNativeConsumers` proves both actual degree-six and degree-eight
applications. Its twenty-three-root audit checks both consumers use the
common list repair, whole-graph isomorphism, complete attachment reading
and native five-cycle argument. No complete theorem or original repair
certificate is used. Fresh replay of these four proof modules and their
audit takes about forty seconds; no colouring search or bulk certificate
is involved.

The replay receipt also scans the 633 prescribed source cores for this
exact matched degree profile, including occurrences inside larger cores.
It finds **R019** alone. That scan is recognition data, and its complete
disk bridge remains program-checked. The native planar construction,
reconstruction, Lean quiz recognition and complete-assembly integration
are supplied below; the scan itself earns no certificate-removal credit.

```sh
python3 tools/fourcolor/classical/replay_family.py \
  --reference lean/externals/fourcolor --mettapedia lean/mettapedia \
  --package lean/fourcolor-classical --output REPLAY_OUTPUT \
  --modules EvenWheelAttachmentReading EvenWheelAmbientModel \
    EvenWheelNativeRepair EvenWheelNativeConsumers EvenWheelNativeRepairAudit
```

The smaller-map construction now has a uniform retained-dart operation in
`TriangleFaceRestriction` and `QuotientDartGeometry`. A dart survives exactly
when its quotient endpoint labels differ. Edge reversal is unchanged, and
each original triangular facial cycle takes its first return to surviving
darts. The resulting map is plain and loopless, its dual is precubic, and
its darts represent exactly the edges of the literal simple-graph
quotient. These statements permit parallel edges. `EvenWheelDartCarrier`
supplies an actually identified hub edge, proving strict dart descent.

`EulerFaithfulQuotient.planar_and_faithful_of_lower` gives a shared way to finish
the remaining geometry. In a connected plain map, labels are constant on
node orbits. If every intended label occurs and

```text
number of edge cycles + 2 ≤ number of labels + number of face cycles,
```

the Euler inequality forces equality, exactly one node orbit per label,
and planarity. The count bound must be supplied independently. The original
equality-input theorem remains a corollary. The nineteen-root `EvenWheelDartAudit`
checks this Euler argument and the retained-dart construction, excluding
the complete theorem and original repair certificates. No additional
catalogue dependency is removed.

```sh
python3 tools/fourcolor/classical/replay_family.py \
  --reference lean/externals/fourcolor --mettapedia lean/mettapedia \
  --package lean/fourcolor-classical --output REPLAY_OUTPUT \
  --modules TriangleFaceRestriction QuotientDartGeometry \
    EvenWheelDartCarrier EulerFaithfulQuotient EvenWheelDartAudit
```

`EvenWheelHatPaths` now supplies actual exterior paths from complete hat
stars. At each retained hat, its two petal neighbours are consecutive.
The intervening star interval joins the two neighbouring free vertices;
every position in that interval survives the contraction. This argument
allows arbitrary hat degree and arbitrary exterior size.

`EvenWheelExteriorConnected.connected` joins those paths around the wheel.
A marked pentagon pair contributes the already proved equality of its
actual free vertices. All other steps use the exposed hat paths. Every
attachment of the collapsed fibre reaches the resulting component, and
ambient connectedness connects the whole surviving exterior. These are
uncoloured graph paths used for the topology of the contraction.

The exact conclusion is connectedness of the graph induced by vertices
whose quotient label is not the contracted label. It holds for every
matched degree-five/six profile, without an evenness restriction. The
degree-six and degree-eight consumers both apply the same proof.
This exterior result supplies carrier connectedness below. The Euler
count bound is supplied by the connected-side face-rank argument. No
independent certificate is removed by the exterior result alone.

The twenty-three-root `EvenWheelExteriorAudit` checks that both consumers
retain the actual hat paths, shared free vertices and ambient connectedness,
with standard axioms only and no complete theorem or original repair
certificates.

```sh
python3 tools/fourcolor/classical/replay_family.py \
  --reference lean/externals/fourcolor --mettapedia lean/mettapedia \
  --package lean/fourcolor-classical --output REPLAY_OUTPUT \
  --modules RotationStarArc ConnectedRegionBoundary EvenWheelHatPaths \
    EvenWheelExteriorConnected EvenWheelExteriorConsumers EvenWheelExteriorAudit
```

`QuotientExteriorOrbits` lifts actual exterior walks into the retained-dart
map. A quotient label outside the collapsed fibre denotes one actual
vertex. Every outgoing dart at that vertex survives, and the new node
rotation agrees with its complete old star. Each retained edge has at
least one exterior endpoint. These facts and exterior connectedness
connect the entire carrier; they do not presume that the collapsed label
already has one node orbit.

`EvenWheelCarrierConnected.connected` supplies this theorem from native
geometry. `label_surjective` proves that every intended quotient vertex
occurs on a surviving dart, using minimum degree and an actual petal/free
edge. The degree-six and degree-eight consumers use both laws.

`TriangleRestrictionFaceCount.permutation_eq_first_return` identifies the
explicit triangular operation with the existing first-return permutation.
The established orbit equivalence then gives an exact count law: surviving
faces plus completely removed faces equal the original faces. The native
carrier consumes this same law, with no face enumeration.

The fourteen-root `EvenWheelCarrierAudit` checks the two native consumers,
the first-return reuse and the one-sided Euler argument. The native Euler
count bound and witness reconstruction are supplied below. Carrier
connectedness alone earns no certificate-removal credit; the later R019
assembly supplies the complete dependency replacement.

```sh
python3 tools/fourcolor/classical/replay_family.py \
  --reference lean/externals/fourcolor --mettapedia lean/mettapedia \
  --package lean/fourcolor-classical --output REPLAY_OUTPUT \
  --modules QuotientExteriorOrbits TriangleRestrictionFaceCount \
    EvenWheelCarrierConnected EvenWheelCarrierConsumers \
    EulerFaithfulQuotient EvenWheelCarrierAudit
```


The native smaller-map geometry is now closed in
`EvenWheelCarrierPlanar.planar_and_faithful`. The collapsed region `K` is
connected. `EvenWheelFaceRank` identifies its internal faces with the
completely removed facial orbits, and consumes the existing connected-side
cycle-space theorem:

```text
internal faces of K + vertices of K ≤ internal edges of K + 1.
```

`QuotientRegionCounts` supplies the exact vertex and edge partitions.
Together with the first-return face partition and the original sphere's
Euler equation, this proves the required Euler lower bound. Carrier
connectedness and label occurrence then imply planarity and exactly one
node orbit per quotient label. Circumference, retained-hat degrees and
exterior size are unrestricted within the stated profile.

`QuotientDartColoring.coloring_dart` retains every supplied dart colour
when descending to the literal quotient graph.
`EvenWheelCarrierRepair.reconstruct` composes that transport with the
uniform list repair. Its conclusion retains one complete quotient
colouring, one complete reconstructed colouring, agreement at every
surviving dart and agreement over the whole exterior.

`smaller_admissible` proves that the smaller dual is planar, bridgeless,
plain and precubic, with strictly fewer actual darts.
`smaller_counterexample` carries non-colourability through reconstruction;
`exclude_of_reference_minimal` provides the induction consumer on the
exact native dart carrier. The reference-domain bridge is supplied below.
The degree-six one-pair and degree-eight all-hexagon consumers use the same
reduction argument.
These are consumers of Franklin's reconstruction mechanism, with its
geometric and representation obligations supplied explicitly.

The twenty-six-root `EvenWheelReductionAudit` checks that both reductions
use the common list proof, actual exterior paths, faithful node labels,
connected-side rank theorem, exact colouring transport and strict descent.
It excludes the complete theorem, original configuration certificates and
bulk repair data, and permits only the standard axioms.

The family is supplied **when the native map has the displayed matched
profile**. A theorem that every relevant map supplies such a profile is
not claimed. The R019 source bridge is independently program-checked. The
quiz recognition and complete-assembly integration below now replace one
original certificate; this native reduction proof is their common input.

```sh
python3 tools/fourcolor/classical/replay_family.py \
  --reference lean/externals/fourcolor --mettapedia lean/mettapedia \
  --package lean/fourcolor-classical --output REPLAY_OUTPUT \
  --modules EvenWheelFaceRank QuotientRegionCounts EvenWheelCarrierPlanar \
    QuotientDartColoring EvenWheelCarrierRepair EvenWheelCarrierConsumers \
    EvenWheelReductionAudit
```


`ReferenceEvenWheelExclusion.exclude` now rules out the whole matched
family in an actual reference minimal counterexample. The existing graph
backing supplies native vertex minimality. Exact primal and facial-dual
dart equivalences preserve the old dart count, so the reference's own
smaller-map colouring principle consumes the new reduction directly.
No additional minimality assumption on the native relabelling is needed.
The two-root `ReferenceEvenWheelAudit` checks this induction bridge and
its use of the same complete reconstruction, excluding every original
configuration certificate and the complete theorem.

R019 recognition and integration are now proved below. R019 has ordinal
19 and zero-based index 18; the original compiled dependency is
`Bulk.Cfg018`. The existing `RedpartSound` and presentation interfaces
consume exclusion at minimal maps, so the integration does not assert
the stronger arbitrary-map `CfReducible` contract.

```sh
python3 tools/fourcolor/classical/replay_family.py \
  --reference lean/externals/fourcolor --mettapedia lean/mettapedia \
  --package lean/fourcolor-classical --output REPLAY_OUTPUT \
  --modules ReferenceEvenWheelExclusion ReferenceEvenWheelAudit
```

### The matched-wheel law replaces R019 in a complete proof

`R019WheelQuiz.quiz_eq` reuses the pinned quiz-compiler equality for five
entries, with no reducibility computation. Seven literal degree tests
give the actual hub and the ordered neighbour word
`6,5,5,6,6,6`. `ReferenceWheelReading` preserves edge reversal, facial
traversal, complete degrees and every rotation power on the same actual
dart equivalence. `R019WheelRecognition.not_fit` therefore consumes the
uniform native reduction directly. Its ten-root audit excludes all
original configuration certificates and the complete theorem.

`WheelCatalogueSound` uses that exclusion for R019 and the retained
reconstruction for every other quiz, including mirrored occurrences.
`WheelComplete` consumes the resulting `RedpartSound` in the existing
seven arity presentations. The Four Colour, real-plane drawing and both
source-construction endpoints are complete, unconditional Lean theorems.
The earlier `CompositionalComplete` endpoint remains unchanged.

`WheelCompleteAudit` compares the exact logical dependencies of both
assemblies. Each new endpoint has **628** original repair roots. The
only removed root relative to the 629-certificate fallback is
`FourColor.Bulk.Cfg018.reducible`; all 628 residual roots and all four
existing diamond repairs are required. The audit also requires the
native geometric, list-reconstruction and strict-descent arguments, and
allows only `propext`, `Classical.choice` and `Quot.sound`.

The [receipt](matched-wheel-assembly-measurements.json) counts the
remaining work separately: 633 recognition entries, the existing
five-entry quiz-compiler equality, seven degree observations, six cyclic
positions, the four-colour choice base and all 32 discharging rules.
There is no new table of repaired colourings. Unused reference
certificates remain imported at module granularity; no on-disk artifact
or whole-proof checking-time saving is claimed. This one unbounded law
serves the degree-six pentagon-pair and degree-eight all-hexagon
consumers, but universal supply by a small collection of such laws is
still open.

With the native wheel and reference artifacts prepared, replay the new
leaf modules in order:

```sh
python3 tools/fourcolor/classical/replay_family.py \
  --reference lean/externals/fourcolor --mettapedia lean/mettapedia \
  --package lean/fourcolor-classical --output REPLAY_OUTPUT \
  --library-output lean/fourcolor-classical/.lake/build/lib/lean \
  --modules ReferenceWheelReading R019WheelQuiz R019WheelRecognition \
    R019WheelRecognitionAudit WheelCatalogueResidual WheelCatalogueSound \
    WheelComplete WheelCompleteAudit
```

The reconstruction mechanism is Philip Franklin's 1922 even-wheel
argument, pp. 231–232. The classical coverage and residual reducibility
are due to Robertson–Sanders–Seymour–Thomas, Gonthier–Werner and Chris
Emery's pinned Lean port. The new integration supplies the native
geometry, exact witness transport, reference recognition and audited
consumer; it does not claim a new classical wheel argument.

### Geometric supply of the all-six wheel

`SixStarCounting.cover` proves a graph counting law with no embedding or
colouring hypotheses. Write `B = {v : degree(v) ≠ 6}`. If there is no
all-six star, every vertex belongs to the closed neighbourhood of some
vertex in `B`. Consequently,

```text
|V| ≤ Σ(v ∈ B) (degree(v) + 1).
```

The contrapositive supplies a genuine centre and its complete neighbour
condition. It does not ask for a favourable colouring or an already
supplied reducible configuration.

`SphericalSixStarSupply.Sphere` uses the given simple graph's actual
darts and edges, connectedness, cyclic vertex rotations, triangular
facial orbits and the sphere Euler identity. Edge and face dart partitions
and the degree sum derive total curvature twelve. With degrees restricted
to five or six, this gives exactly twelve degree-five vertices. Their
closed-neighbourhood budget is `12 * (5 + 1) = 72`.
`small_or_star` therefore proves the full alternative: at most 72 vertices,
or an actual degree-six vertex with only degree-six neighbours.

`ReferenceSixStarSupply.degree_eq_face_darts` uses the actual native dart
equivalence to identify graph degree with the cardinality of the same
facial orbit used by Euler. Two-sidedness identifies this with the facial
edge boundary. The native curvature theorem consumes the existing
`orbitFaceTotalCurvature_eq_twelve`, rather than assuming a pentagon count.

A supplied centre gives an actual outgoing dart. Its cyclic petals have
degree six, so the pair-start set is empty. `no_all_six_star` consumes
`ReferenceEvenWheelExclusion.exclude` at hub degree six. The existing
smaller planar carrier, strict dart decrease and reconstruction from the
same complete exterior colouring remain in the proof. The reference's
full planar minimality supplies colourability of the smaller map; no
closure of the degree-five/six subclass under contraction is assumed.

`at_most_seventy_two` bounds the native dual vertex count of a reference
minimal counterexample whose native degrees are five or six.
`at_most_seventy_two_of_arities` supplies those native degrees from the
original reference face arities, preserving the actual face labels.
The same argument also proves `card_le_defect_budget` for unrestricted
native degrees, using their actual degree-plus-one weights.

The remaining **at most 72 dual vertices** are an unclassified residual.
This result neither enumerates nor colours those maps. It also does not
put a constant bound on maps with degrees seven or more: their actual
defects remain in the weighted sum. Thus this is a proved geometric
coverage branch, not a closed fullerene induction or universal coverage
by a few families.

`SixStarSupplyAudit` checks all eighteen counting, curvature, transport
and exclusion roots. It requires actual Euler-count lemmas in the sphere
proof and the shared wheel reconstruction, planar carrier and strict
native dart descent in the reference consumer. It excludes all original
configuration certificates, large repair tables and completed Four Colour
theorems; only the three standard axioms are permitted. The
[receipt](six-star-supply-measurements.json) binds the source and compiled
artifacts to the replay. No new certificate removal, checking-time saving
or algorithmic runtime bound is credited; the complete ledger stays
**633 / 628 / 32**.

With the existing native wheel and reference artifacts prepared:

```sh
python3 tools/fourcolor/classical/replay_family.py \
  --reference lean/externals/fourcolor --mettapedia lean/mettapedia \
  --package lean/fourcolor-classical --output REPLAY_OUTPUT \
  --library-output lean/fourcolor-classical/.lake/build/lib/lean \
  --modules SixStarCounting SphericalSixStarSupply \
    ReferenceSixStarSupply SixStarSupplyAudit
```

The wheel reconstruction remains Franklin's classical argument. The
reference map, minimality and Euler mathematics reuse Gonthier/Werner and
Chris Emery's pinned Lean port, together with the existing native
rotation-system geometry.

### Curvature-sensitive supply with unrestricted high degrees

The [curvature supply module](../../../lean/fourcolor-classical/MettapediaFourColor/CurvatureSixStarSupply.lean)
extends the same operation-led argument to all finite connected simple
spherical triangulations of minimum degree five. There is no upper bound
on vertex degree. Define

```text
H = {v : degree(v) ≥ 7},   h = |H|,
Q = Σ(v ∈ H) (degree(v) - 6).
```

Each summand in `Q` is positive. The signed Euler identity is kept intact
until the exact count is derived:

```text
Σ(v ∈ V) (6 - degree(v)) = (#degree-five vertices) - Q = 12,
#degree-five vertices = 12 + Q.
```

The defect set is the disjoint union of the degree-five and high-degree
vertices. Thus its actual closed-neighbourhood budget is

```text
Σ(v : degree(v) ≠ 6) (degree(v) + 1)
  = 6*(12 + Q) + Σ(v ∈ H) ((degree(v) - 6) + 7)
  = 72 + 7*(Q+h)
  ≤ 72 + 14*Q.
```

The final inequality follows from `h ≤ Q`. A graph with more vertices
than this exact budget must contain a degree-six vertex all of whose
six neighbours have degree six. `supply` derives Euler curvature from
the actual spherical graph-dart representation; it does not accept the
signed balance as an unexplained geometric assumption.

The [reference consumer](../../../lean/fourcolor-classical/MettapediaFourColor/ReferenceCurvatureLocalization.lean)
defines `H`, `h` and `Q` on the actual native quotient faces, using exactly
the degree-to-facial-dart correspondence from the previous supply theorem.
Its `minimum_degree` is derived from native counterexample minimality.
The supplied star consumes `ReferenceEvenWheelExclusion.exclude` with
degree six and an empty pentagon-pair set. Full planar minimality, the
same complete colouring witness, actual planar smaller carrier and strict
retained-dart decrease are inherited from the existing uniform repair.

The resulting `size_bounds` theorem has no degree restriction beyond
what reference minimality already proves:

```text
dual_vertex_count ≤ 72 + 7*(Q+h) ≤ 72 + 14*Q.
```

Zero negative curvature gives at most 72 dual vertices. With exactly
one degree-seven dual vertex and all others of degree five or six,
`Q = h = 1`, so the bound is 86. No existence or classification of maps
meeting that profile is asserted. `necessary_curvature` states
`dual_vertex_count - 72 ≤ 14*Q` with natural subtraction, which is zero
when the vertex count is below 72. `necessary_signed_curvature` proves
the corresponding integer inequality separately.

This is geometric coverage above a curvature-dependent size threshold.
It does not bound the size independently of `Q`, eliminate high-curvature
obstructions, or classify or colour the at-most-72 residual. No claim
that the contracted graph preserves minimum degree five, the original
degree profile or `Q` is needed. It supplies no closed fullerene induction
or repeated contraction algorithm within a fixed curvature class.

`CurvatureLocalizationAudit` checks the counting identities, spherical
supply, native minimum degree, full bound and both specializations. It
requires the actual Euler/dart lemmas in general supply and the joint
repair, planar smaller map and strict dart descent in every native size
consumer. Completed Four Colour theorems, original configuration
certificates, P2 conditional assemblies and bulk colouring tables are
excluded. The [receipt](curvature-localization-measurements.json) binds the
final sources and artifacts to fresh leaf replays. No additional
certificate removal or checking-time saving is credited; the ledger
remains **633 coverage entries / 628 original certificates / 32 rules**.

With the previous native wheel and six-star modules prepared:

```sh
python3 tools/fourcolor/classical/replay_family.py \
  --reference lean/externals/fourcolor --mettapedia lean/mettapedia \
  --package lean/fourcolor-classical --output REPLAY_OUTPUT \
  --library-output lean/fourcolor-classical/.lake/build/lib/lean \
  --modules CurvatureSixStarSupply ReferenceCurvatureLocalization \
    CurvatureLocalizationAudit
```

The count is elementary Euler and closed-neighbourhood arithmetic.
Reconstruction reuses Franklin's even-wheel law, the exact reference
minimality from Gonthier/Werner and Emery's pinned Lean port, and the
existing native rotation-system geometry. A further uniform reduction
with proved occurrence supply is still required to handle the remaining
high-curvature cases.


### Supplied simultaneous matched-wheel reduction

The [milestone entry point](../../../lean/fourcolor-classical/MettapediaFourColor/JointWheelMilestone.lean)
gathers a constructive operation for **arbitrarily many** separated
matched even wheels. Franklin's even-cycle list argument is reused once
for the repair scheme. Batch size and even circumference are parameters;
there is no colouring table indexed by them.

A complete occurrence records the actual hub and ordered petals, their
full stars, independent retained hats and actual free neighbours. The
matched profile has nonconsecutive pair starts: petals in each marked
adjacent pair have degree five, and all other petals have degree six.
The two petals share their free neighbour. The operation contracts the
hub, petals and retained hats of each occurrence into its own vertex.
Disjoint complete supports protect the unchanged ports.

There is **one joint smaller map**. Its vertex relation identifies exactly
each connected cluster; outside vertices retain singleton fibres. Every
original dart whose endpoint labels differ survives. Connected open
boundaries and the absence of inter-cluster edges prove connectedness;
exact vertex, edge and facial-rank counts prove planarity and faithful
node labels. The argument uses neither noncolourability nor an existing
single-wheel exclusion.

Given any complete proper colouring `C` of this carrier, all wheels read
colours from that same `C`. Each petal avoids its hub colour and its actual
free-neighbour colour. The even-cycle law selects its two-element list
colours. Recolour all petals at once, leaving every other vertex at `C`'s
value. Complete adjacency proves every original edge proper. This is a
shared complete witness, not a product of independently chosen marginal
possibilities. The kernel roots are `JointWheelCarrierPlanar.planar_and_faithful`
and `JointWheelCarrierRepair.reconstruct`.

For clusters `K_i` and batch index set `I`, the actual counts are

```text
card quotient + sum_i card K_i = card V + card I
card retained_darts + sum_i card (G.induce K_i).Dart = card G.Dart.
```

A nonempty batch removes an actual hub edge and strictly decreases the
original dart count. Empty batches preserve the graph and all three dart
permutations literally, under the proved equivalences.

Quantitative supply has two distinct domains. Every finite simple
spherical triangulation of degrees five or six has twelve degree-five
vertices. At least `N-72` centres have complete all-six stars. A maximal
packing at mutual distance at least six covers these candidates by
radius-five balls. Maximum degree six gives the proved coarse bound
`card ball_5 <= 7^5 = 16807`, hence

```text
N - 72 <= 16807 * selected.card.
```

For **valid recognized occurrences**, `WheelGeometricDomain.Data` also
requires facial triangles, chorded four-cycles, a degree-five common
neighbour of every induced five-cycle, cyclic triangular rotation and
minimum degree five. `GeometricMatchedWheel.occurrence` derives every
local field, and `GeometricWheelOpenBoundary.occurrence_boundary` supplies
paths inside the actual open boundary. `JointWheelSupply.supplied`
combines this recognition with the same packing and constant. Support
vertices lie within radius two of their hubs, so distance six supplies
both disjoint supports and no inter-cluster edges. None of these
constructive suppliers takes a noncolourability field.

Two positive spherical consumers use explicit complete quotient witnesses:

| Consumer | Wheels | Original vertices | Quotient vertices | Original darts | Retained darts |
| --- | ---: | ---: | ---: | ---: | ---: |
| Matched pentagon pairs | Two degree-six wheels | 44 | 22 | 252 | 164 |
| Larger circumference | Two degree-eight wheels | 66 | 34 | 384 | 256 |

Their complete stars, cyclic rotations, triangular faces, connectedness,
Euler counts, ordered rims, prescribed degrees, separation, open-boundary
paths and whole quotient colourings are kernel checked. General
reconstruction gives the final full colouring while retaining every
unchanged port's value. The generator
[`audit_joint_wheel_examples.py`](audit_joint_wheel_examples.py) is
exploration and exact-source reproduction; Lean checks the resulting
geometric and witness statements independently. These two small witnesses
are not a census or a certificate for the general family.

`FiniteWheelGeometry` proves the soundness of short-walk checks for all
three global short-cycle fields. `JointWheelPositiveGeometry` checks them
for both spheres. Thus even the full recognition domain has positive,
colourable inhabitants, independently of reference minimality. Compact
flat adjacency bytes agree with the original textual neighbours by a
kernel-checked decoding equality; subsequent checks reuse the decoded
rows. No claim rests on runtime Boolean evaluation alone.

`ReferenceJointWheelExclusion.exclude` is the separate final consumer.
Only there does full planar minimality colour the one joint smaller map.
The same complete colouring reconstructs the original reference map,
with strict descent measured on its actual original darts. No assumption
that the quotient remains in the degree-five/six class is needed.
`at_most_seventy_two` consumes the actual batch supplier and rederives the
existing residual bound, without the earlier single-star exclusion.

Four audits separate constructive geometry/reconstruction, recognition,
positive consumers, and final reference minimality. All use only
`propext`, `Classical.choice` and `Quot.sound`. Constructive roots exclude
minimal-counterexample arguments; all new reduction roots exclude the
original configuration certificates, completed Four Colour theorems and
large repair tables. The [receipt](joint-wheel-supply-measurements.json)
binds fresh leaf replays to source and artifact hashes, and records the
separate complete-endpoint preservation check.

With the existing native wheel dependencies prepared, the receipt lists
the modules in replay order. The final entry point is
`MettapediaFourColor.JointWheelMilestone`; the concrete reproduction is

```sh
python3 tools/fourcolor/classical/audit_joint_wheel_examples.py
```

The gain is constructive **supplied simultaneous composition**. No
additional classical certificate or coverage entry is removed: the
complete assembly remains **633 / 628 / 32**. The at-most-72 residual,
concentrated-curvature regions and universal family supply remain open.
No fixed interface-width, residual classification, executable scheduling
cost or near-linear runtime bound follows from this milestone.

## Existing constructor laws in the fixed discharging trace

The [constructor-oracle receipt](constructor-oracle-measurements.json)
reproduces the **190,147** original `Reduce` stack visits for hubs 7–11.
These are limited-part checking obligations, including repeated inputs and
lower-degree branches; they are not 190,147 fully specified planar maps.
The rules and presentations are unchanged.

Admitted alternatives are the existing four diamond configuration proofs,
the three native diamond face-pattern reductions, and the native matched
even-wheel exclusion. A configuration fitted at upper degrees retains
every original lower-degree branch. Direct wheel closure requires a complete
fixed-degree cyclic star. Fans drawn only at an uncertain spoke's upper
bound contribute no trusted triangles.

| Hub | Original visits | Family upper fits or direct exclusions | Residual visits |
|---|---:|---:|---:|
| 7 | 49,602 | 5,628 | 43,974 |
| 8 | 77,304 | 22,312 | 54,992 |
| 9 | 51,143 | 27,198 | 23,945 |
| 10 | 10,786 | 7,895 | 2,891 |
| 11 | 1,312 | 927 | 385 |
| Total | 190,147 | 63,960 | 126,187 |

The main experiment limits wheel rings to 14. The modified replay makes
584 direct wheel exclusions, 27,957 direct diamond exclusions and 35,208
diamond semireduction steps. Of its 162,699 top-level reducibility calls,
53,872 close entirely through these family inputs. The other calls still
need classical certificates. Upper-fit counts alone are not whole-axle
proof counts.

Exactly **625 original certificates** remain used for hubs 7–11: ordinals
5–633 except 8, 12, 19 and 21. Each has a top-level residual input where it
is the only catalogue match and no admitted family exclusion applies.
Disabling every other original slot reproduces the same successful traces;
also disabling R024 rejects the first residual. These witnesses concern
the fixed checker and this oracle library, not all possible coverage proofs.
Allowing the native wheel theorem's larger rings lowers residual visits to
125,736 but still retains all 625 certificates. The inherited R006 base for
R003 remains counted. **No new certificate dependency is removed**; the
complete Lean assembly stays **633 coverage / 628 originals / 32 rules**.

The residual supplies two concrete next tests. R024, a degree-seven hub
with four consecutive degree-five neighbours, fits 23,021 residual visits;
R026 fits 15,666. The not-yet-proved longer capped strips R007, R013 and
R017 jointly fit 21,902. These are leverage measurements, not repair laws.

The theta probe tests complete known active stars. All 1,082,591 smallest
induced-theta candidates force an edge between vertices required to be
independent in the contracted rigid part. This rejects that occurrence
adapter, not theta repair with other supplied geometry. The current collar
and tube laws require actual annular embeddings and ordered shores that
this axle adapter does not construct. The capped-strip geometry bridge
does not prove a repair-preserving extension. None is silently admitted.

The C replay and its matchers are **program evidence**, not a new Lean
unavoidability proof. Controls compare all 1,984 binary cyclic words at
hub degrees 6–10 with an independent pairing search, reject uncertain-degree
and phantom-fan cases, and run address/undefined-behaviour sanitizers.
Verification requires the success marker as well as the exit status.
The research-use RSST sources and full traces are supplied separately:

```sh
python3 tools/fourcolor/classical/replay_constructor_oracles.py \
  --rsst RSST_SOURCE --output REPLAY_OUTPUT \
  --receipt RECEIPT_OUTPUT
```

### Bounded fans: exact geometry and a whole-parent transport obstruction

`bounded_fan_geometry.py` constructs the family with hub degree `d`,
`d-3` consecutive prescribed neighbours, and three unrestricted remaining
neighbours. The prescribed neighbours have degree five, except that the
penultimate one may have degree six. The free ring has size `d+1+e`, where
`e` is zero or one. Complete rotation checks identify the pure members at
`d=7,...,11` with R024/R324/R567/R622/R633, and the one-six members at
`d=7,...,10` with R026/R327/R570/R623. These identifications supply geometry;
they do not prove a shared reducibility argument. The excluded three-five
pattern `(7,5,5,5)` is not a member.

`BoundedFanHistoryObstruction.lean` exhibits two spherical triangulations
on 25 vertices, both of minimum degree five, containing the degree-seven
and degree-eight pure fans. Their sole adjacency change is the proposed
end diagonal flip. All six bichromatic supports of one complete source
colouring are connected. Consequently **every finite adaptive whole-source
Kempe history** only renames colours and cannot prepare the new diagonal.
Deleting the newly internal petal instead permits two certified component
switches followed by complete target reconstruction. This refutes the
specified whole-parent history transport, not fan reducibility or repair
which eliminates and reconstructs interior witnesses.

The leaf audit checks twelve roots and excludes the complete theorem and
all original configuration repair certificates. The independent replay
also checks every vertex subset of sizes one through five: neither graph
has a cut of size at most four, and every five-cut isolates one vertex.
That cut classification is **program evidence**, not an additional Lean
minimal-counterexample theorem. No oracle or certificate removal is
credited; the complete assembly remains **633 / 628 / 32**.

```sh
python3 tools/fourcolor/classical/audit_bounded_fan_transport.py \
  --output AUDIT_OUTPUT
```

### Joint exchanges around several holes

`JointEdgeSwitch.lean` gives an exact reconstruction criterion on any
connected graph. A symmetric edge labelling integrates to one vertex
field precisely when its sum on every closed walk is zero. Fixing a root
colour makes that whole field unique. For an exchange of two nonzero edge
colours, this is equivalent to even selected-edge parity on every closed
walk. The reconstructed field is proper and, on a finite graph, comes
with a finite history of actual Kempe component switches. The proof reuses
physical component decomposition; it stores no colouring table.

`JointEdgeSwitchExample.lean` supplies a soundness control. One edge of a
theta's middle path leaves the outer cycle even but both inner cycles odd,
so no vertex field reconstructs. Selecting the other edge of that path as
well supplies the compatible complete field and physical history.
`JointEdgeSwitchAudit.lean` audits eleven roots, including the actual
component decomposition, without configuration certificates or the
completed Four Colour theorem.

This establishes the interpretation of compatible joint exchanges. It
does not select a successful exchange for an arbitrary capped strip,
prove a shared strip reduction, or admit a new checker oracle. The
complete assembly remains **633 coverage / 628 originals / 32 rules**.

### Costed transfer for capped triangle strips

`TriangleChainTransfer.lean` proves reconstruction for triangle chains of
arbitrary length and either turn. Its twelve states are ordered pairs of
distinct colours. A matrix entry retains both endpoint pairs from one
complete colouring; its cost counts violated vertex lists, truncated at
two. Zero gives a genuine list-colouring, and one gives a genuine
near-repair witness. Both caps are attached to that same witness.
The leaf audit checks thirteen roots without original configuration
certificates or the completed Four Colour theorem.

This is an interpretation theorem, **not a uniform D-reducibility law**.
It does not supply successful Kempe exchanges, the prescribed-degree
native occurrence bridge, or a strict-reduction consumer. The Python
program is not itself Lean-verified.

`TriangleChainMinPlus.lean` proves the corresponding minimum-cost
recurrence: one step minimizes over the twelve intermediate pairs and
four new colours, with costs saturated at two. A flat cache stores all
144 endpoint entries before the next cell. Its decoder is proved exact
for every length and turn word, and a decoded zero reconstructs the same
whole field and both caps. The separate nine-root audit checks that
this consumer uses the recurrence, cache decoder and complete-colouring
interpretation, without original certificates or the complete theorem.

The conjectured family has `t >= 3` triangles, degree-five ends,
degree-six other core vertices, and ring size `t+6`. Its admissible turn
words contain neither `LLL` nor `RRR`: every core boundary vertex must
retain an exterior neighbour. The ordinary chain reconstruction theorem
itself has no such turn restriction.

`replay_capped_strip_dreducibility.py` independently constructs all 64
admissible turn words at `t=3,...,8`, including mirror pairs, and replays
the pinned RSST D-closure. All clear. The two-triangle diamond remains
as the negative control: 81 extending orbits and 154 survivors. The
zigzags reproduce R007/R013/R017's extents 211/536/1363. Original RSST
sources are obtained separately; the replay omits the extent-claim exit
and contract check, and leaves the D-closure routines unchanged.

```sh
python3 tools/fourcolor/classical/replay_capped_strip_dreducibility.py \
  --source RSST_REDUCE_SOURCE --output REPLAY_OUTPUT
```

`probe_strip_transfer_invariant.py` tests a sound overapproximation after
each D-round. The complete yes/no matrix plus both cap lists is too weak:
for R007 it leaves 595 of the 609 initially bad proper boundary orbits.
Keeping costs zero, one and at least two clears the tested turn words
`L`, `LL`, `LR`, `LLR`, `LRL` and `LLRR`. Matrix zero entries are checked
independently against direct graph-colouring search. These are finite
program tests; abstract survivors are not physical trapped exteriors,
and finite successes do not establish a uniform bound or induction.

```sh
python3 tools/fourcolor/classical/probe_strip_transfer_invariant.py \
  --turns LLRR --cost-cap 2 --output PROBE_OUTPUT
```

RSST's initial raw code count includes impossible boundary words. For
R007, 3,070 raw initial codes correspond to 609 bad proper palette
orbits; the next 555 survivors must be compared with the latter. Neither
that ratio nor the observed closure depths proves a uniform transfer
invariant. No new oracle or certificate removal is credited. The
complete assembly remains **633 / 628 / 32**.

The stronger shared-observer test also widens identical matrices across
all six tested geometries. Its 19,952 initially bad observation classes,
including 347 shared between different geometries, clear in fifteen
rounds. This tests one proposed invariant across those cases; it does
not prove closure under arbitrary triangle insertion.

```sh
python3 tools/fourcolor/classical/probe_strip_transfer_invariant.py \
  --family L LL LR LLR LRL LLRR --cost-cap 2 --output PROBE_OUTPUT
```

### Uniform preparation of a cap with one possible defective edge

`KempeFourExpansion.lean` proves universal repair for the reverse
four-neighbour relation. It prepares a proper zero-sum exterior word,
then invokes the old repair against the closed joint relation. Both
short edges, all three long edges and their common hidden colour survive.
No selected old complete colouring is required to remain fixed.

`BoundaryCapNearRepair.lean` interprets this as an actual graph operation:
add a triangular ear at `a-b`, then absorb `a` with a three-neighbour fan.
Full D-repair of the old disk implies full D-repair of this auxiliary
disk, uniformly in the old graph and the rest of its boundary. The actual
cap-growth target instead deletes `a-b` and joins the new ear to `c`.
The auxiliary colouring is therefore a complete target field proper
except possibly at that one new edge. Distinct endpoint colours finish
the same field and retain its exterior trace.

The nine-root leaf audit checks the constructive preparation, complete
graph-colouring reconstruction and exact exceptional-edge calculation.
It excludes original configuration certificates and the complete theorem.
The theorem does **not** release the last defect or prove D-reducibility
of every capped strip. No new checker oracle or certificate removal is
credited; the complete assembly remains **633 / 628 / 32**.

With the preceding boundary modules prepared in the package library:

```sh
python3 tools/fourcolor/classical/replay_family.py \
  --reference lean/externals/fourcolor --mettapedia lean/mettapedia \
  --package lean/fourcolor-classical --output REPLAY_OUTPUT \
  --library-output lean/fourcolor-classical/.lake/build/lib/lean \
  --lean lean --lake lake --modules KempeFourExpansion \
  BoundaryCapNearRepair BoundaryCapNearRepairAudit
```

### A strip repair must release the auxiliary diagonal

`StripCapReleasedEdge.lean` gives an explicit common-exterior obstruction
to retaining the auxiliary diagonal during cap repair. Both sixteen-vertex
graphs are connected spherical triangulations with complete colourings.
Every auxiliary colouring makes the new target diagonal monochromatic;
the proof uses forced colours and two cases. Hence no choice of auxiliary
colouring or history confined to that graph can produce a common field.

Deleting the auxiliary diagonal permits two certified switches on actual
connected bichromatic components. The final field colours the target and
identifies the deleted edge's endpoints. This is a positive repair in the
same exterior, not a universal selector. The fixture has degree-three
exterior vertices; no minimal-counterexample obstruction is claimed.

`StripCapReleasedGeometry.lean` identifies both filled graphs with the
actual cap operations on the five-vertex path-square kernel. It proves
the complete adjacency isomorphisms, prescribed kernel degrees and ordered
boundary correspondence. The fifteen-root audit excludes original
configuration certificates and the completed theorem.

This obstruction limits the stronger constructive transfer. It does not
refute the target strip's D-reducibility or supply a new closure oracle.
The complete assembly remains **633 / 628 / 32**.

```sh
python3 tools/fourcolor/classical/replay_family.py \
  --reference lean/externals/fourcolor --mettapedia lean/mettapedia \
  --package lean/fourcolor-classical --output REPLAY_OUTPUT \
  --library-output lean/fourcolor-classical/.lake/build/lib/lean \
  --lean lean --lake lake --modules StripCapReleasedEdge \
  StripCapReleasedGeometry StripCapReleasedAudit
```

### Exact strip rounds and the information a transfer loses

`audit_strip_round_observers.py` instruments only the original checker's
driver. The D routines stay unchanged. It independently decodes balanced
ternary, filters invalid padding and checks palette/parity round trips.
RSST ring edge `i` enters vertex `i`; the graph observer's edge leaves that
vertex. Their words therefore differ by one cyclic shift. Omitting it
disagrees with independent graph search on 310 of 820 ring-nine orbits.
The corrected cap-window test still has conflicts in every nonterminal
round at half-widths one and two. Width three also fails at rings 13–14.

The saved [observer audit](strip-round-observer-audit.json) includes an
independent graph-search and chromogram replay at rings 8–10, an exact
ordered-ring comparison with separately generated dumps at rings 9–12,
and extensions through ring 14. All six successful zigzag strips clear.

| Triangles | Ring | Maximum fixed-length suffix classes |
| --- | --- | --- |
| 3 | 9 | 197 |
| 4 | 10 | 595 |
| 5 | 11 | 697 |
| 6 | 12 | 2,849 |
| 7 | 13 | 5,224 |
| 8 | 14 | 9,008 |

These are distinct right-languages at individual two-track column cuts,
using one shared palette and distinguishing invalid, eliminated and live
suffixes. They are finite discovery measurements; neither a uniform
finite-state machine nor unbounded state growth follows from this sample.

The complete cost-two matrix with both cap lists is not an exact
D-round observer. More strongly, two ring-nine words have identical
literal ordered core lists but disappear in rounds two and three. Thus
higher cost cutoffs, or a richer ordinary colouring response computed
only from those lists, cannot repair exactness. The audit saves both words
and their full survival histories. A sound widening may still be useful
even when its rounds differ from the exact rounds.

The negative control preserves all 154 final bad orbits of the two-triangle
diamond. Restricting its matchings to stack depth one incorrectly clears
it. Such a restriction removes possible exterior responses; its empty
residual cannot establish D-reducibility without a separate completeness
theorem. No new oracle or certificate removal is credited here.

```sh
python3 tools/fourcolor/classical/audit_strip_round_observers.py \
  --source RSST_SOURCE/reduce.c --output ROUND_AUDIT_OUTPUT
```

### A two-state obstruction to the cost-two widening

`probe_strip_cost_observer_kernel.py` gives a stronger negative result for
the proposed observation on the fourteen-triangle zigzag strip (ring 20).
The two states both have every middle matrix entry saturated at two.
Their two-element cap lists are either identical or intersect in one
colour. These are two orbits under one shared four-colour palette.

For each state, the [saved witness](strip-cost-observer-kernel.json) gives
one actual ring word and, for each of the three colour pairs, a balanced
noncrossing matching. **Every subset of its matched switches** returns
an observation in these two states. The checker verifies all 2,192
responses, 1,164 distinct words. An independent search on the actual
induced middle graph rules out every proper field with at most one list
violation. Six explicit chromograms check the complete matching orbits.
This uses graph and chromogram definitions directly, beyond the original
C program's ring limit.

Consequently these states survive every iteration of D-closure followed
by widening to the matrix and cap lists. This disproves sufficiency of
that particular cost-two widening for the unbounded strip law, including
the weaker requirement that it eventually clear rather than reproduce
exact rounds. Increasing the sample cannot remove this closed kernel.

The witnesses can change representative within an observation. They do
not supply one Kempe-consistent set of actual words or a physical trapped
exterior. Strip D-reducibility remains open. A successful invariant must
retain additional information or use a different proof mechanism.

```sh
python3 tools/fourcolor/classical/probe_strip_cost_observer_kernel.py \
  --output COST_KERNEL_OUTPUT.json
```

### Exact matching memory on two tracks

`KempeTwoTrackMemory.lean` proves a symbolic limitation of exact matching
observers. For each `n`, a balanced nested reference chromogram distinguishes
`2^n` left column words by their right completions. Every mixed word is
nonzero and zero-sum, hence belongs to the proper boundary-trace domain.
Fixed anchors prevent identification by a shared palette permutation.
Any deterministic column reader that reproduces this chromogram's exact
`matchg` response therefore has at least `2^n` states, even if its transition
function is specialized to that length.

The proof uses list induction and the pinned reference parser, rather than
a growing table. Its nine-root audit checks 5,701 dependencies and permits
only `propext`, `Classical.choice` and `Quot.sound`; it excludes the completed
Four Colour theorem and original configuration certificates. Fresh leaf
replays took 4.955 seconds for the theorem and 3.587 seconds for the audit.

This is a lower bound for faithful matching responses, not for the strip
D-live languages. It does not exclude a sound coarser winning invariant,
an explicit Kempe strategy or a uniform proof with stack information.
It admits no new closure oracle and removes no certificate dependency.

```sh
python3 tools/fourcolor/classical/replay_family.py \
  --reference lean/externals/fourcolor --mettapedia lean/mettapedia \
  --package lean/fourcolor-classical --output MEMORY_REPLAY_OUTPUT \
  --modules KempeTwoTrackMemory KempeTwoTrackMemoryAudit
```

### Strip and fan leverage with changed lower-degree branches

The [candidate leverage receipt](strip-fan-leverage.json) tests all 64
admissible capped-strip turn words through eight triangles (rings 9–14),
and all-five fans with hub degree `n=7,...,11` and `n-3,...,n-1` consecutive
petals. It also screens the bounded one-six fan variants separately; these
require contracts and are not treated as consequences of the all-five
D-law.

All 190,147 original trace rows match the pinned baseline. Every generated
fit passes the original isomorphism check. Independent complete plane-map
comparisons identify fifteen catalogue configurations, and each equivalent
generated matcher agrees with its original matcher on every row.

The strip candidates cover every saved sole-match residual input of six
certificates, including the bent shapes:

| Original slot | Representative turn word |
| --- | --- |
| R007 | L |
| R013 | LR |
| R014 | LL |
| R017 | LRL |
| R018 | LLR |
| R022 | LLRL |

This improves the three-slot screen restricted to zigzags. The corresponding
all-five fan slots are R024/R324/R567/R622/R633. On the original residual
trace, strip fits occur at 24,925 visits and all-five fan fits at 24,626;
these visit counts are not independent proof obligations.

A second experiment **disables the screened original slots** and gives
priority to the candidate family fits, preserving every lower-degree stack
branch and the original rules and presentation. All five hub replays pass:

| Assumed new laws | Original hub certificates retained |
| --- | ---: |
| Admissible strips through ring 14 | 619 of 625 |
| All-five fans in the stated domain | 620 of 625 |
| Both | 614 of 625 |

Disabling the candidate oracles as well makes the checker reject in every
mode. This separates an actual conditional replay from a count of upper
fits. The retained slots agree exactly with the sole-match screen even
after selections and lower-degree branches change.

**These are unproved family hypotheses in a program experiment.** The
uniform ambient repair laws and their Lean assembly interpretation remain
open. No new oracle is admitted to the proved pipeline, no original
certificate removal is credited, and the complete baseline remains
**633 coverage / 628 original certificates / 32 rules**. Checking 64 new
independent strip certificates would not establish the intended uniform
compression.

```sh
python3 tools/fourcolor/classical/measure_strip_fan_leverage.py \
  --rsst RSST_SOURCE --traces CONSTRUCTOR_REPLAY_OUTPUT \
  --output LEVERAGE_OUTPUT --hypothetical-replay
```

## A fan equality constraint is not automatically a planar edge

The [equal-branch fixture](fan-equality-source-fixture.json) tests one
specific proposed source construction for growing a fan. It contains an
actual spherical triangulation of minimum degree five, with an F(8,1)
fan. A complete field identifies precisely its prescribed marked edge.
The native contraction is planar and carries the factored proper field.
The original target is still improper at that marked edge, so this is not
an example that has already finished the repair.

The field also identifies the old boundary endpoints. Identifying these
in the target while keeping the new hub-ear edge gives 25 vertices and
70 edges. A spherical simple graph on 25 vertices has at most 69 edges.
Thus this additional quotient cannot serve as an ordinary planar source,
even though its factored complete field is proper.

Releasing the new edge and restoring the old edge before taking the
quotient gives a spherical graph on the same 25 vertex classes, with
69 edges and the same field. The new inequality would have to be kept
as interface information; an ordinary colouring of the released graph
does not impose it. No sufficiency of this richer interface is asserted.

| Graph | Vertices | Edges | Result |
|---|---:|---:|---|
| Target and flipped auxiliary | 27 | 75 | Spherical |
| Native marked-edge quotient | 26 | 72 | Spherical, properly coloured |
| Additional equality, new edge retained | 25 | 70 | Nonplanar, properly coloured |
| Additional equality, new edge released | 25 | 69 | Spherical, same colouring |
| Ordinary-fan control quotient | 24 | 67 | Nonplanar; bound is 66 |

`GraphSphericalEdgeBound` derives the edge budget from Euler and a shared
injection of three distinct darts into each face orbit. The consumer in
`FanEqualitySourceGeometry` rules out every cyclic spherical rotation of
the offending quotients. The source field, exact quotient maps, spherical
rotations and strict actual dart comparisons are checked separately.
`FanEqualitySourceGeometryAudit` forbids the complete theorem and every
original configuration repair certificate.
The [checked receipt](fan-equality-source-measurements.json) records the
source and object hashes, fresh frontend costs and the dependency audit.
The finite consumer takes about 163 seconds; later uses apply its theorem
without repeating the construction search.

The independent program replay verifies the complete stars, prescribed
fan degrees, shared field, exact quotient adjacency and a subdivision of
K3,3. These are small physical geometry and field data, not a table of
colouring answers. This result refutes the specified planar-source step;
it does not refute fan reducibility or supply a trapped exterior. The
complete-proof ledger is unchanged by this control.

```sh
python3 tools/fourcolor/classical/audit_fan_equality_source.py
python3 tools/fourcolor/classical/replay_family.py \
  --reference lean/externals/fourcolor --mettapedia lean/mettapedia \
  --reference-artifacts "$FOURCOLOR_REFERENCE_ARTIFACTS" \
  --package lean/fourcolor-classical \
  --output lean/fourcolor-classical/.lake/fan-equality-source \
  --library-output lean/fourcolor-classical/.lake/build/lib/lean \
  --modules GraphSphericalEdgeBound FanEqualitySourceGeometry \
    FanEqualitySourceGeometryAudit
```

## An abstract obstruction to merging boundary insertions

`FiveFanSemanticObstruction` rules out a proposed inference using only
Kempe closure of the old joint relation. The source has five ports and
thirty literal words, in five palette orbits. Its cyclic vertex fields
use all four colours. All answers of the selected chromograms remain
in this relation.

Two successive insertions, adjacent to three and then four old vertices,
accept every proper four-port word. A merged insertion adjacent to all
five old vertices accepts none. Both constructions retain one shared
five-vertex field. The theorem `no_closure_only_descent` formally refutes
the implication from source Kempe closure and repair of the two insertions
to repair of the merged insertion.

This is an abstract boundary-relation counterexample. No planar graph
realizing the source as its total colouring trace is supplied. It refutes
neither graph degree monotonicity nor fan or strip reducibility. A strip
induction using this interface needs additional structure supplied by the
actual strip; Kempe closure alone does not supply it.

The [receipt](five-fan-semantic-measurements.json) records eight audited
roots, standard axioms and no original configuration repair certificate
or complete-theorem dependency. The independent replay checks all 100
chromogram answers and all joint local fields: 84 proper four-vertex
boundaries are accepted by the two insertions, and none by the merge.
No new oracle or certificate removal is credited.

```sh
python3 tools/fourcolor/classical/audit_five_fan_semantics.py
python3 tools/fourcolor/classical/replay_family.py \
  --reference lean/externals/fourcolor --mettapedia lean/mettapedia \
  --reference-artifacts "$FOURCOLOR_REFERENCE_ARTIFACTS" \
  --package lean/fourcolor-classical \
  --output lean/fourcolor-classical/.lake/five-fan-semantic \
  --library-output lean/fourcolor-classical/.lake/build/lib/lean \
  --modules FiveFanSemanticObstruction FiveFanSemanticObstructionAudit
```

## Prescribed-degree sharing inside an embedded skeleton

The complete endpoint `FourColor.SkeletonComplete.colorable_of_planeDrawing`
retains **633 coverage entries / 533 original certificates / 32 rules**.
Its dependency audit compares all four complete endpoints with the preceding
wheel assembly: exactly ninety-five original repair dependencies disappear,
and no new original certificate enters. The fifteen aligned skeleton classes
retain 152 original certificates for 247 members, with one shared law supplying
the other ninety-five. The earlier wheel assembly is retained.

The shared law is contraction repair under boundary-triangle descent.
Deleting a boundary edge and inserting a vertex adjacent to its two ends and
the opposite triangle vertex extends one complete contracted assignment.
Every selected old edge keeps its equality, every other edge stays proper,
and no new edge is contracted. A repair of that larger graph then descends
through the split chromogram on the same exterior. The erased boundary edge
must be uncontracted. This is an operation on complete witnesses, rather than
a rule about degree numbers alone.

R080 and R095 have one eight-vertex embedded skeleton. In the aligned
coordinates, their prescribed degrees are respectively
`(6,5,5,6,7,6,6,5)` and `(6,5,6,6,7,6,6,5)`; both use the interior contract
`0--5`. The actual reference boundary triangle, graph isomorphism, complete
contract assignments and ordered rings are kernel-checked. R080 therefore
uses R095's certificate through the uniform law, without its own repair data.
The complete consumer still performs the original planar reconstruction and
strict reduction; its occurrence coverage is unchanged.

[The skeleton measurement](skeleton-degree-measurements.json) independently
aligns all 33 catalogue members of this skeleton, preserving the full free
completion and cyclic stars. Their original ten D checks and 23 contraction
checks replay with all published assertions intact. The coordinate box has
216 degree vectors: 209 lie within the original checker's ring-14 bound and
seven remain outside that bound. Of those tested, 115 are D-reducible and
53 more admit a single internal-edge contraction. The other 41 fail every
single internal-edge contract tested; more complicated reducers are not
excluded.

Plain degree monotonicity is insufficient. No tested downward change loses
D-reducibility, but two downward changes lose a specified contraction.
The original, unmodified checker independently confirms both failures.
At those changes, two exterior attachments merge into one; the operation
is not a boundary-triangle subdivision. The R448 rectangle is also proved:
its degrees are
`(8,5,5,5+e,5,7,5+f,5)`, independently for `e,f ∈ {0,1}`. The two actual
boundary triangles may be deleted in either order, retaining the same
interior contract `0--4` and one complete assignment. Three members use
alternative contractions, whose validity and reconstruction are checked
natively. Their original configuration-recognition programs remain unchanged.

The native consumers and retained bases are:

| Derived member | Retained original base |
|---|---|
| R022, R080 | R095 |
| R081 | R096 |
| R147 | R187 |
| R149 | R188 |
| R244 | R254 |
| R361 | R378 |
| R405, R415, R421 | R448 |
| R148, R414 | R455 |
| R416 | R445 |
| R430 | R456 |

R147 and R244 retain three selected edges each, including exterior
attachments. These are joint complete assignments, with all selected edges
transported together. The native occurrence checker consumes the validated
alternate contracts without changing its configurations or discharging.
Thus every sole-match input of each replaced slot is covered by the proved
repair, rather than by a hypothetical family oracle.

The same operation also serves the seven-vertex interior skeleton. Its
25 original RSST claims independently replay unchanged (eight D and
seventeen C). Native geometric recognition and joint assignments then give:

| Derived member | Retained original base |
|---|---|
| R018, R051, R052 | R073 |
| R054, R058 | R075 |
| R057, R337, R342 | R358 |
| R121 | R144 |
| R122 | R139 |
| R126 | R145 |
| R329 | R340 |
| R336 | R357 |
| R335, R402 | R410 |

The contraction still needs a valid smaller quotient. The initially proposed
inheritance from R358 to R329 and R340 selects both sides of a triangle:
it forces the ends of the restored boundary edge equal. Lean proves that
both proposed contracted-assignment types are empty, verifies their exact
native edge selections, and rejects their contract decoders. Such a vacuous
repair cannot enter the complete occurrence consumer. R340 therefore retains
its original repair, and R329 uses a different valid contract from R340.

A third skeleton, anchored by R103, uses the same law. All 24 published
RSST claims replay unchanged (eight D, sixteen C), and every proposed
lower contract was screened before the full map bridges were built.
Six retained parents with single-edge contractions serve thirteen native members:

| Derived member | Retained original base |
|---|---|
| R103, R151, R182, R191, R192 | R219 |
| R366, R577 | R585 |
| R431, R598 | R603 |
| R418 | R446 |
| R572 | R580 |
| R578, R582 | R587 |

R151 uses a two-operation composition rather than an independent repair at
its intermediate graph. The first triangle operation produces a complete
field and an ordered interface; the second consumes exactly that interface.
Resetting it to the intermediate catalogue presentation would reverse its
orientation. Keeping it gives a cyclic alignment with R219 and a repair of
R151 using only R219's original certificate. The dedicated dependency audit
excludes both the original R151 repair and the intermediate R191 repair.
R191 now has a separate reflected descent to R219; its original repair is
also absent from the complete assembly.

The same law serves the two remaining large skeletons. Their 22 and 20
published RSST checks replay unchanged (respectively two D/twenty C and
eight D/twelve C). Every proposed lower contraction passes the native
contract decoder before the complete field bridge is used.

| Skeleton | Derived members | Retained original base |
|---|---|---|
| R153 | R153, R245 | R260 |
| R153 | R178, R252 | R281 |
| R153 | R370 | R468 |
| R153 | R432 | R467 |
| R153 | R434 | R469 |
| R084 | R086, R154 | R201 |
| R084 | R084, R157 | R197 |
| R084 | R158, R247 | R266 |
| R084 | R246 | R261 |

These fourteen applications of the existing operation include
three- and four-edge joint contracts. They introduce no new repair scheme
or table of colouring answers. The final occurrence proof supplies the same
planar smaller maps and strict dart descent as before.

Reflection is a proved transport, rather than an assumption that an exterior
is symmetric. A signed chord forest parses any matching chromogram.
Reversing its concatenations and nested chords gives exactly the reversed
matching language, retaining every possible joint answer at arbitrary depth.
Consequently reflection preserves a complete Kempe-closed exterior relation.
Vertex-ring reversal also rotates the edge trace by one; that rotation is
included in the graph and contracted-assignment transport.

The reflection core uses no original repair certificate. It supplies eight
native descents: R018/R051 from R073, R084 from R197, R148 from R455,
R191 from R219, R335 from R410, R370 from R468, and R418 from R446.
The first residual interval was rebuilt without R018; simply bypassing its
occurrence would leave its old certificate hidden in the bundled lemma.
All four complete endpoint audits confirm the exact dependency removal.

R246 is a further same-contract consumer. A different embedded-core alignment
places it below R261 under one triangle operation; the lexicographically
chosen degree vectors hid this comparison. The full 21-vertex permutation,
native boundary triangle, ordered ring and complete three-edge assignment
are checked. Its selected contract is exactly the published R246 contract,
so the residual interval uses the shared proof directly. No alternate
occurrence branch or new repair scheme is required.

The R017 seven-vertex core supplies a sixth prescribed-degree family. Its
15 published degree vectors are recorded in the native assembly receipt.
Lean checks actual neighbour counts and exclusion from the ordered boundary
for all fourteen new decoded graphs, including the rejected inheritance.
Nine native repairs share four feeding generators:

| Derived member | Retained original generator |
|---|---|
| R017, R053, R056 | R074 |
| R061, R118, R124 | R140 |
| R113, R119 | R141 |
| R120 | R138 |

R113 consumes the R119 contract already transported from R141, rather than
R119's original reducer. Its complete field, selected edge and shared
exterior pass through both triangles. The endpoint audit forbids the old
R119 certificate as well as each other replaced repair.

R055 and R060 retain their original certificates, giving six original bases
for the fifteen members. The attempted R140 inheritance for R055 forces
vertices 6 and 7 equal through vertex 14, although their boundary edge must
remain proper. Lean proves that this exact contracted-assignment type is
empty, transports the contradiction to the native ring trace, and rejects
the native decoder. This does not refute R055's own reducer or other
operations. These are C-repairs for the classical occurrence consumer;
the unbounded strip D-reducibility theorem is not asserted.

The R101 eight-vertex core supplies a seventh prescribed-degree family.
Six native repairs share three retained original generators:

| Derived member | Retained original generator |
|---|---|
| R101, R362, R377 | R394 |
| R413, R556 | R558 |
| R420 | R447 |

R362 consumes the R377 contract transported from R394, preserving one
complete field and exterior through both triangles. R413 uses the same
reflection law as the earlier families. The audit forbids all six lower
original repairs, including R377's independent certificate. Actual degree
counts and interior status are checked for ten decoded native maps.

The fourteen-member class retains eight original certificates: R180,
R185, R360, R394, R444, R447, R454 and R558. The attempted R394 inheritance
for R360 forces vertices 0 and 1 equal through vertex 17, although the
edge between them must remain proper. Lean proves the exact selected
assignment type empty and its native decoder rejected. This excludes
that fixed inherited contract, not R360 itself or alternative reducers.

The R049 seven-vertex core supplies five more native applications:
R049 and R050 inherit R137, R338 inherits R359, and R125 and R403 inherit
R412. R049 and R125 use the joint reflection law. The complete field and
selected edge are preserved through each boundary-triangle operation.
All eight native graphs have checked actual core degrees and interior
status; the thirteen-member class retains eight original certificates.

Seven further embedded-core families use the same law:

| Core family | Catalogue members | Retained original bases | Derived repairs |
|---|---:|---:|---:|
| R106 | 13 | 12 | 1 |
| R150 | 13 | 11 | 2 |
| R104 | 12 | 8 | 4 |
| R184 | 11 | 9 | 2 |
| R209 | 11 | 9 | 2 |
| R211 | 10 | 6 | 4 |
| R078 | 11 | 7 | 4 |

R599 uses the original R604 contract, which remains a counted base.
The failed fixed R613 inheritance is not used for this step.

R078 is the first of these families with a vertex interior to its core's
outer cycle. The seven native interpretations prove that this vertex has
exactly the same five core neighbours. Every triangle operation changes
only its exterior attachments; no new repair primitive is needed. The
helper's geometric extension is independently checked against all 33 earlier
reconstructions and all 11 R078-class reference maps, while the native
maps actually used by the proof are kernel-checked.

The fifteen classes contain 247 coverage members and retain 152 original
repair certificates. Another 381 original certificates remain outside
these classes. The total is 533; all 633 coverage entries and 32 discharging
rules remain. These counts measure original repair dependencies, not a
minimum basis, a smaller unavoidable set or saved kernel time.

None of the retained sets is proved minimal.
Unrestricted coordinate monotonicity, a single base per skeleton, and the
uniform capped-strip law remain unproved. The shared repair primitive is
boundary-triangle descent; reflection supplies its ordered-interface
transport. Finite native map and quotient-validity checks remain explicit.

The [native assembly receipt](skeleton-degree-assembly-measurements.json)
records the checked sources and artifacts. The new leaves and endpoint
audits use the pinned prepared reference artifacts; this is not another
from-scratch replay of all reference certificates. Only standard axioms are
allowed. No new table of colouring or switching answers is introduced, and
no kernel-time or certificate-byte saving is credited.

From the repository root:

```sh
python3 tools/fourcolor/classical/probe_skeleton_degree_law.py \
  --rsst "$RSST_SOURCES" --output lean/fourcolor-classical/.lake/skeleton-degree-probe
python3 tools/fourcolor/classical/replay_family.py \
  --reference lean/externals/fourcolor --mettapedia lean/mettapedia \
  --reference-artifacts "$FOURCOLOR_REFERENCE_ARTIFACTS" \
  --package lean/fourcolor-classical \
  --output lean/fourcolor-classical/.lake/skeleton-degree-repair \
  --library-output lean/fourcolor-classical/.lake/build/lib/lean \
  --modules BoundaryTriangleContractRepair ConfigurationContractRepair \
    SkeletonDegreeInputs SkeletonDegreeRepair SkeletonDegreeRepairAudit \
    SkeletonRectangleInputs SkeletonRectangleRepair SkeletonRectangleRepairAudit \
    SkeletonGeneratorInputs SkeletonGeneratorRepair SkeletonGeneratorRepairAudit \
    SkeletonSecondInputs SkeletonSecondRepair SkeletonSecondRepairAudit \
    SkeletonThirdInputs SkeletonThirdRepair SkeletonThirdRepairAudit \
    JointTriangleInputs JointTriangleRepair JointTriangleRepairAudit \
    SkeletonFourthInputs SkeletonFourthRepair SkeletonFourthRepairAudit \
    SkeletonFifthInputs SkeletonFifthRepair SkeletonFifthRepairAudit \
    KempeBoundaryReflection KempeBoundaryReflectionAudit \
    ReflectionSkeletonInputs ReflectionSkeletonRepair ReflectionSkeletonRepairAudit \
    SkeletonAlignedInputs SkeletonAlignedRepair SkeletonAlignedRepairAudit \
    R017DegreeInputs R017DegreeRepair R017DegreeRepairAudit \
    R101DegreeInputs R101DegreeRepair R101DegreeRepairAudit \
    R049DegreeInputs R049DegreeRepair R049DegreeRepairAudit \
    R106DegreeInputs R106DegreeRepair R106DegreeRepairAudit \
    R150DegreeInputs R150DegreeRepair R150DegreeRepairAudit \
    R104DegreeInputs R104DegreeRepair R104DegreeRepairAudit \
    R184DegreeInputs R184DegreeRepair R184DegreeRepairAudit \
    R209DegreeInputs R209DegreeRepair R209DegreeRepairAudit \
    R211DegreeInputs R211DegreeRepair R211DegreeRepairAudit \
    R078DegreeInputs R078DegreeRepair R078DegreeRepairAudit \
    SkeletonCatalogueResidual SkeletonCatalogueSound SkeletonComplete SkeletonCompleteAudit
```

## Moving a hole through an actual facial star

The new [facial selection law](../../../lean/fourcolor-classical/MettapediaFourColor/FacialHoleMobility.lean)
applies to arbitrary spherical exteriors. Delete a vertex of degree five
or six and start from any complete colouring of the remaining graph.
After at most one actual Kempe-component switch, either a colour is free
at the hole or a target neighbour has a unique colour there. At degree
five the target is one prescribed neighbour; at degree six it is either
of two consecutive neighbours. The degree-six statement does not select
one member of that pair in advance.

The proof uses the four remaining cyclic ports. The two complementary
connections cannot both cross, so one specified whole component can be
switched. A small palette-normalized colour check proves that its boundary
reading has the required outcome. No exterior-state or strategy table is
used.

[Hole exchange](../../../lean/fourcolor-classical/MettapediaFourColor/FacialHoleExchange.lean)
then puts that neighbour's colour into the hole and erases the neighbour.
Every other vertex retains its value from the same switched field. The
history before the exchange uses the original deleted graph; the exchange
itself changes which vertex is deleted.

There are [four native consumers](../../../lean/fourcolor-classical/MettapediaFourColor/FacialHoleExamples.lean)
on two spherical graphs: the three-triangle straight strip and a bent
four-triangle strip, with their complete prescribed stars. Each supplies
both a five-star and a six-star application. The target neighbours belong
to the actual core, and every colouring of each deleted graph is admitted.

The [audit](../../../lean/fourcolor-classical/MettapediaFourColor/FacialHoleMobilityAudit.lean)
checks 17 roots, uses only standard axioms and excludes original repair
certificates and the completed theorem. The
[receipt](facial-hole-mobility-measurements.json) also records an independent
colour and rotation replay. This is a local movement law. It supplies no
uniform strip termination, native strict reduction or additional
certificate removal. The complete assembly remains **633 / 533 / 32**.

```sh
python3 tools/fourcolor/classical/audit_facial_hole_mobility.py
python3 tools/fourcolor/classical/replay_family.py \
  --reference lean/externals/fourcolor --mettapedia lean/mettapedia \
  --reference-artifacts "$FOURCOLOR_REFERENCE_ARTIFACTS" \
  --package lean/fourcolor-classical \
  --output lean/fourcolor-classical/.lake/facial-hole-mobility \
  --library-output lean/fourcolor-classical/.lake/build/lib/lean \
  --modules FacialHoleMobility FacialHoleExchange FacialHoleExamples FacialHoleMobilityAudit
```

## Current component partitions lose information needed by later switches

The [physical counterexample](../../../lean/fourcolor-classical/MettapediaFourColor/JointComponentUpdateObstruction.lean)
uses two spherical triangulations on 15 and 16 vertices. They retain the
same complete stars of a capped three-triangle strip, with core degrees
5, 6, 6, 6, 5. Delete the first cap vertex. The two proper partial fields
agree on every old vertex; their ordered boundary words, complete retained
core fields and all six exterior colour-pair connectivity relations agree.

In both graphs, switch the same actual zero/two component at boundary
port zero. The old-vertex fields still agree, but exterior zero/three
connectivity between ports two and six now differs. One hidden exterior
vertex, introduced by subdividing an edge in its two facial triangles,
accounts for the difference. Current pair relations do not retain how the
different pairs meet inside the exterior.

The [two-step consumer](../../../lean/fourcolor-classical/MettapediaFourColor/JointComponentUpdateHistory.lean)
then switches the actual one/two component at port one. This identical
request produces colour one at port three in the first graph and colour
two in the second. Thus neither the exact next connectivity observation
nor the boundary answer to this fixed two-switch program factors through
the initial summary. The actual graphs, proper fields and whole-component
histories are retained throughout.

This refutes that observation update, not strip repair or a strategy using
richer exterior information. Both exteriors have vertices of degree four;
they are not minimal-counterexample obstructions. No general lower bound
on all finite-state strategies is asserted. The earlier facial movement
law retains the actual exterior and remains applicable.

The [audit](../../../lean/fourcolor-classical/MettapediaFourColor/JointComponentUpdateAudit.lean)
checks 21 roots and 11,664 declarations, permits only standard axioms and
excludes original repair certificates and the completed theorem. The
[receipt](joint-component-update-measurements.json) records three fresh
source/object matches and an independent graph-search replay of all 216
component-walk certificates. The complete assembly remains **633 / 533 / 32**;
this result removes no further certificate and supplies no uniform strip
termination theorem.

```sh
python3 tools/fourcolor/classical/audit_joint_component_update.py
python3 tools/fourcolor/classical/replay_family.py \
  --reference lean/externals/fourcolor --mettapedia lean/mettapedia \
  --reference-artifacts "$FOURCOLOR_REFERENCE_ARTIFACTS" \
  --package lean/fourcolor-classical \
  --output lean/fourcolor-classical/.lake/joint-component-update \
  --library-output lean/fourcolor-classical/.lake/build/lib/lean \
  --modules JointComponentUpdateObstruction JointComponentUpdateHistory JointComponentUpdateAudit
```

## Routing to a terminal edge through a facial peeling

The [routing induction](../../../lean/fourcolor-classical/MettapediaFourColor/FacialHoleRouting.lean)
uses the actual exterior throughout. Its geometric input is a facial
peeling: start from a terminal set, then add fresh vertices. Each added
vertex has either a complete degree-five star with one earlier neighbour,
or a complete degree-six star with two consecutive earlier neighbours.
These stars and their earlier neighbours are supplied before a colouring
is read.

For every proper colouring with one region vertex deleted, the theorem
either finishes the whole graph or moves the hole into the terminal set.
Each exchange follows at most one actual Kempe-component switch. It fills
the old hole, erases the selected neighbour and keeps every other value
from that same prepared field. Component switches may recolour exterior
vertices; exterior values are never replaced by independently selected
marginals.

The induction is uniform in the number of peeling steps. With `k` added
vertices, it uses at most `k` exchanges and `k+1` switches. Its witness
retains every preparation history, complete partial field and compatible
exchange. All holes remain inside the supplied region. The terminal
outcome distinguishes a proper field with a hole in the terminal set from
a complete colouring of the whole graph.

Two [native consumers](../../../lean/fourcolor-classical/MettapediaFourColor/FacialHoleRoutingExamples.lean)
independently supply their complete peelings:

| Spherical strip | Admitted initial holes | Terminal edge | Exchanges | Switches |
|---|---:|---|---:|---:|
| Straight three-triangle strip | All 5 core vertices | 12--13 | at most 3 | at most 4 |
| Bent four-triangle strip | All 6 core vertices | 14--15 | at most 4 | at most 5 |

Every colouring of each deleted graph is admitted. The route selects one
endpoint of its terminal edge; it does not promise both choices or combine
separate endpoint witnesses. No colouring-answer table is used.

The [audit](../../../lean/fourcolor-classical/MettapediaFourColor/FacialHoleRoutingAudit.lean)
checks 16 roots and 20,625 declarations, with only standard axioms and no
original repair certificates or completed theorem. The
[receipt](facial-hole-routing-measurements.json) records fresh builds and
an independent reconstruction of both spheres, all complete cyclic stars
and the two geometric peelings.

This supplies bounded routing through the core. It does not supply a
finishing law at the terminal edge, a recognition theorem for every strip,
a smaller planar map or strict actual dart descent. Those remain separate
obligations. No family oracle or certificate removal is credited; the
complete assembly remains **633 / 533 / 32**.

```sh
python3 tools/fourcolor/classical/audit_facial_hole_routing.py
python3 tools/fourcolor/classical/replay_family.py \
  --reference lean/externals/fourcolor --mettapedia lean/mettapedia \
  --reference-artifacts "$FOURCOLOR_REFERENCE_ARTIFACTS" \
  --package lean/fourcolor-classical \
  --output lean/fourcolor-classical/.lake/facial-hole-routing \
  --library-output lean/fourcolor-classical/.lake/build/lib/lean \
  --modules FacialHoleRouting FacialHoleRoutingExamples FacialHoleRoutingAudit
```

## A strip core that requires four colours

The [physical colour obstruction](../../../lean/fourcolor-classical/MettapediaFourColor/StripCoreColourObstruction.lean)
is a fourteen-vertex simple spherical triangulation containing the exact
complete cyclic stars of the three-triangle capped strip. The five core
vertices have degrees `5,6,6,6,5` in path order.

Every complete four-colouring uses all four colours on that core. The
proof is a short symbolic argument: omitting one core colour would force
both pairs of opposite rail vertices to have equal colours. The exterior
adjacencies then force two adjacent vertices to have the same colour.
No list of colouring answers is used in this proof.

A proper field with the middle core vertex deleted initially uses only
two colours on the remaining core. Such a partial field cannot literally
finish. Nevertheless, the same field repairs after two actual Kempe
component switches, followed by a literal fill. Their complete component
walks and the compatible intermediate fields are checked together.

Thus a three-colour-core finishing domain is too restrictive, even if the
exterior may be recoloured freely. This does not refute strip repair or a
potential that is allowed to decrease during its final completed macro.
The exterior includes degree-four vertices; this is not a reference
minimal-counterexample obstruction.

The [audit](../../../lean/fourcolor-classical/MettapediaFourColor/StripCoreColourObstructionAudit.lean)
checks 20 roots and 11,568 declarations, permits only standard axioms and
excludes original repair certificates and the complete theorem. The
[receipt](strip-core-colours-measurements.json) records fresh kernel builds
and an independent replay of the geometry, complete colourings and both
component switches. No original certificate is removed; the complete
assembly remains **633 / 533 / 32**. Uniform strip finishing remains open.

```sh
python3 tools/fourcolor/classical/audit_strip_core_colours.py
python3 tools/fourcolor/classical/replay_family.py \
  --reference lean/externals/fourcolor --mettapedia lean/mettapedia \
  --reference-artifacts "$FOURCOLOR_REFERENCE_ARTIFACTS" \
  --package lean/fourcolor-classical \
  --output lean/fourcolor-classical/.lake/strip-core-colours \
  --library-output lean/fourcolor-classical/.lake/build/lib/lean \
  --modules StripCoreColourObstruction StripCoreColourObstructionAudit
```

## Facial construction supplies routing to either strip end

The [strip constructor](../../../lean/fourcolor-classical/MettapediaFourColor/FacialStripRouting.lean)
starts from an actual edge and attaches fresh facial triangles. Each new
vertex has degree five or six and precisely the two frontier neighbours
in the previous core. Either new edge may become the next frontier.
Rotation and actual degree recover its complete cyclic star uniformly.

For any construction length `t`, every proper one-hole field on its core
either finishes or reaches the starting edge. When both starting vertices
also have degree five or six, the
[rerooting induction](../../../lean/fourcolor-classical/MettapediaFourColor/FacialStripRerooting.lean)
also supplies routing to the final frontier. Each direction uses at most
`t` hole exchanges and `t+1` actual component switches. Every retained value
comes from the same prepared whole field. The theorem admits fields after
further preparations; repeated rerouting has no proved total finishing bound.

The [native consumers](../../../lean/fourcolor-classical/MettapediaFourColor/FacialStripRoutingExamples.lean)
use the existing straight and bent spheres, with terminal edges
`13--12` / `9--11` and `15--14` / `10--12`, respectively. Their faces,
freshness, exact core adjacencies and actual degrees supply the construction.

The [audit](../../../lean/fourcolor-classical/MettapediaFourColor/FacialStripRoutingAudit.lean)
checks 25 roots and 20,571 declarations, with only standard axioms and no
original repair certificates, completed theorem or earlier hand-supplied
routing stars. The [receipt](facial-strip-routing-measurements.json) records
four fresh kernel builds and an independent geometric replay.

This closes geometric routing supply for the stated actual constructions.
Finishing, global occurrence supply and strict actual dart reduction remain
separate obligations. No new family oracle or certificate removal is claimed;
the complete assembly remains **633 / 533 / 32**.

```sh
python3 tools/fourcolor/classical/audit_facial_strip_routing.py
python3 tools/fourcolor/classical/replay_family.py \
  --reference lean/externals/fourcolor --mettapedia lean/mettapedia \
  --reference-artifacts "$FOURCOLOR_REFERENCE_ARTIFACTS" \
  --package lean/fourcolor-classical \
  --output lean/fourcolor-classical/.lake/facial-strip-routing \
  --library-output lean/fourcolor-classical/.lake/build/lib/lean \
  --modules FacialStripRouting FacialStripRerooting \
    FacialStripRoutingExamples FacialStripRoutingAudit
```

The [literal fan quotient receipt](winn-literal-fan-quotient-measurements.json)
checks a smaller-map construction for the degree-seven paired fan. The
hub, four petals and three alternating hats form one contracted cluster;
every other vertex retains its own label. Every proper quotient colouring
supplies the complete source of the physical repair. Independent hats
ensure that all exterior edges remain proper. With a connected complement,
the retained-dart carrier is planar, has exactly those node labels and has
strictly fewer actual darts. Every complete carrier colouring reconstructs
the target after at most six actual exterior component exchanges.

Three existing native spheres supply the connected complement and original
rotation directly. Their actual dart counts decrease from 66 to 44, 66 to
44 and 144 to 122; the smaller carriers have 6, 6 and 19 nodes. Explicit
proper smaller-map fields establish nonempty consumers and recover the
same complete initial exteriors. The dependency audit excludes original
configuration certificates, the completed theorem and auxiliary cones.

The geometric result below supplies the connected complement uniformly.
The native whole-graph interpretation below supplies its port and adjacency
bridge. Those stages alone removed no additional certificate. The final
rotation transport and complete fan assembly are recorded below; larger
hubs and one-six fan variants remain separate obligations.

```sh
python3 tools/fourcolor/classical/audit_winn_literal_fan_quotient.py
```

The [geometric fan receipt](winn-geometric-fan-repair-measurements.json)
supplies the remaining exterior by actual star paths. Each end hat loses
one neighbour; the middle hat loses two facially consecutive neighbours.
The unremoved interval of each complete cyclic star connects all of its
surviving neighbours. These paths join the five retained boundary ports,
and ambient connectedness connects every remaining vertex to them.

This theorem uses the actual middle facial triangle, independent hats,
injective ports, boundary-cycle edges and a connected triangular sphere.
The native minimal-counterexample library proves that every triangle is
facial. Once the exact paired-fan graph and ordered rotation are supplied,
`FanSevenGeometricRepair.exclude_of_reference_minimal` consumes the actual
smaller-map colouring and strict dart descent to exclude the occurrence.
The three native consumers obtain connectedness from the uniform star
argument; their audit excludes the earlier precomputed exterior tours as
well as original configuration certificates and the completed theorem.

The native whole-graph interpretation below supplies the exact adjacency
and boundary ports. Rotation transport and oracle integration were still
necessary at this stage; the final result below discharges them for R024.
Larger hubs and one-six variants remain separate.

```sh
python3 tools/fourcolor/classical/audit_winn_geometric_fan_repair.py
```

The [native whole-fan model receipt](winn-native-fan-model-measurements.json)
reads the entire graph from a native degree-seven hub with four consecutive
degree-five neighbours. The other three rim degrees have no upper bound.
The first three rim vertices and hats two through six give eight distinct
ordered ports. The complete degree-five stars supply every boundary edge
and every core attachment. The native minimum-degree and short-cycle laws
also supply independence of the selected hats.

`FanSevenMinimalModel.iso` is an isomorphism to the whole actual ambient
graph: every exterior vertex and edge is retained, and adjacency is proved
in both directions. Its proof depends on the native geometric suppliers,
not finite native fixtures, configuration certificates or the completed
theorem. The independent program reads the ports and full stars of the
existing 26-vertex sphere before checking complete model adjacency. The
two 13-vertex controls lie outside this native domain because their first
rim vertex has degree four.

This whole-graph interpretation supplies the next theorem's original
ordered rotation and reference-minimality adapter. On its own it earned no
R024 replacement; the complete result follows. The other hub degrees and
one-six variants remain open.

```sh
python3 tools/fourcolor/classical/audit_winn_native_fan_model.py
```

## Native degree-seven fan: one further complete-proof replacement

The [native reference exclusion](../../../lean/fourcolor-classical/MettapediaFourColor/ReferenceFanSevenExclusion.lean)
rules out a degree-seven hub with four consecutive degree-five neighbours
in a reference minimal counterexample. The other three rim degrees have
no upper bound. The actual complete stars supply the eight ordered ports
and all core attachments; the native short-cycle laws supply independence
of the three selected hats.

[Exact dart transport](../../../lean/fourcolor-classical/MettapediaFourColor/GraphRotationTransport.lean)
conjugates the original vertex permutation through the whole-graph
isomorphism. Reversal, face steps, cyclic order, triangular faces and sphere
balance are preserved. Contracting the hub, four petals and three hats gives
one planar retained-dart carrier with strictly fewer original darts. Original
reference minimality supplies its complete colouring. Every such colouring
admits the physical fan strategy: at most six actual exterior component
exchanges, followed by one whole reconstructed native field. No favourable
initial boundary choice is assumed.

The [R024 quiz bridge](../../../lean/fourcolor-classical/MettapediaFourColor/R024FanRecognition.lean)
reads exactly that occurrence from the pinned catalogue. The new
[complete assembly](../../../lean/fourcolor-classical/MettapediaFourColor/FanComplete.lean)
retains **633 coverage entries / 532 original repair certificates / 32 rules**.
The [endpoint audit](../../../lean/fourcolor-classical/MettapediaFourColor/FanCompleteAudit.lean)
finds exactly one removed original root, `FourColor.Bulk.Cfg023.reducible`,
relative to the preserved 533-certificate skeleton assembly. All four
complete endpoints use the native construction and shared physical witness;
the reduction's own audit excludes original repair certificates and the
completed theorem. The total decrease from 628 is 96.

The [guarded program replay](native-fan7-oracle-measurements.json) matches
23,021 residual visits and closes all 1,677 sole-match R024 inputs. Every
matched core degree is fixed, so no degree-monotonicity assumption is used.
The unchanged presentations for hubs seven through eleven verify with
R024's certificate disabled and the proved fan oracle enabled. Disabling
that oracle fails the control. This program evidence is separate from the
Lean dependency audit that earns certificate-removal credit.

The [assembly receipt](native-fan7-assembly-measurements.json) checks nine
fresh leaf replays, four complete endpoint differences and the preserved
skeleton/native-model artifact hashes. An independent control reads the
existing 26-vertex native sphere: the exact rotation has 144 darts and its
actual smaller carrier has 122; its complete smaller-map field repairs to
one proper whole original colouring. No new colouring table or whole-proof
speedup is claimed. Higher fan degrees, one-six variants and uniform ambient
strip finishing remain open. Classical coverage still supplies all 633
entries and 32 rules.

```sh
python3 tools/fourcolor/classical/replay_family.py \
  --reference lean/externals/fourcolor --mettapedia lean/mettapedia \
  --reference-artifacts "$FOURCOLOR_REFERENCE_ARTIFACTS" \
  --package lean/fourcolor-classical \
  --output lean/fourcolor-classical/.lake/native-fan7 \
  --library-output lean/fourcolor-classical/.lake/build/lib/lean \
  --modules GraphRotationTransport ReferenceFanSevenExclusion \
    R024FanQuiz R024FanRecognition ReferenceFanSevenAudit \
    FanCatalogueResidual FanCatalogueSound FanComplete FanCompleteAudit
python3 tools/fourcolor/classical/audit_native_fan7_assembly.py \
  --kernel-report lean/fourcolor-classical/.lake/native-fan7/family-results.json
```

The independent replay also accepts `--rsst`, `--traces`, `--output` and
`--receipt` through `measure_native_fan7_oracle.py`. Supply the separately
pinned original sources and the constructor replay's baseline traces;
neither the restricted original program nor its detailed generated traces
is redistributed here.

## Shared fan-tail repair and the failed shorter-interface lift

The [repair theorem](../../../lean/fourcolor-classical/MettapediaFourColor/FanTailResetRepair.lean)
handles a supplied branch with any positive number `r` of extra petal pairs.
The ordered interface has `2*r+8` ports. It retains the entire exterior and
the joint observations at every port; its width is not bounded independently
of `r`.

The fixed prefix has colours `(3,1,2,0,1,3,2)`. The suffix hats use zero or
two, starting at zero and ending at two, and its free ports use one. A
current two/three component joining port five to the last hat supplies the
barrier. Planar separation keeps every selected zero/one tail component
away from the prefix. One shared choice on each original component changes
the tail free ports to zero and the zero-coloured hats to one. The
[reconstruction](../../../lean/fourcolor-classical/MettapediaFourColor/FanTailResetReconstruction.lean)
uses the resulting one/two hat transition, prefixes two fixed pairs, and
returns a single complete fan colouring with that same whole exterior.

The component union has a genuine finite history. If every nonlast suffix
hat is initially zero, the alternating boundary path supplies one actual
component containing all selected roots; `repair_one` proves that exactly
one elementary switch suffices at every length. `not_direct` proves that
the incoming field itself cannot extend: the fixed hub and three exterior
neighbours exclude all four colours at the final right petal.

The [native consumers](../../../lean/fourcolor-classical/MettapediaFourColor/FanTailResetNative.lean)
have 19 and 23 vertices, hub degrees nine and eleven, respectively, and six
or eight prescribed degree-five petals. Their three remaining hub
neighbours have degree at least five. Actual sphere rotations, full ambient
graph isomorphisms and ordered collars supply their geometry. Four certified
current-component exchanges reach the incoming domain; the shared tail
law gives the fifth exchange and reconstructs a proper whole native field.
These are ordinary spherical examples, not hosts satisfying every
minimal-counterexample short-cycle condition.

The independent [replay](audit_fan_tail_reset.py) also checks the exact failed
lift of the shorter proof. Its old `g--h` boundary edge becomes a longer
path containing an inactive colour. The actual zero/two component through
the last hat avoids `g`, so the old component readback does not transfer.
The whole-tail correction repairs this failure. This is a counterexample
to that interface shortcut, not to fan reducibility or to longer strategies.

The [audit](../../../lean/fourcolor-classical/MettapediaFourColor/FanTailResetAudit.lean)
checks six generic and twelve native roots, covering 20,792 declarations
with standard axioms. Generic roots exclude native fixtures, original
repair certificates and the completed theorem. The
[receipt](fan-tail-reset-measurements.json) records four fresh leaf replays,
the two physical histories and 81 preserved source/object pairs from the
complete assembly. Finite native rotations, graph recognition and witness
fields remain explicit; no colouring lookup table is introduced.

This is one observed repair branch, not the full higher-fan source theorem.
The component barrier must still be reached or replaced by another finishing
branch for every admitted initial field. Even hub degrees, one-six
variants, native higher-hub smaller-map admission and strict dart descent
also remain open. No new oracle, independent certificate removal or
whole-proof speedup is credited. The complete assembly remains
**633 coverage entries / 532 original repair certificates / 32 rules**.

```sh
python3 tools/fourcolor/classical/replay_family.py \
  --reference lean/externals/fourcolor --mettapedia lean/mettapedia \
  --package lean/fourcolor-classical \
  --output lean/fourcolor-classical/.lake/fan-tail-reset \
  --library-output lean/fourcolor-classical/.lake/build/lib/lean \
  --modules FanTailResetReconstruction FanTailResetRepair \
    FanTailResetNative FanTailResetAudit
python3 tools/fourcolor/classical/audit_fan_tail_reset.py \
  --kernel-report lean/fourcolor-classical/.lake/fan-tail-reset/family-results.json
```

## A common component isolates every inner fan hat

The [inner-hat repair](../../../lean/fourcolor-classical/MettapediaFourColor/FanInnerHatRepair.lean)
handles another source branch for every number `r` of extra pairs. It uses
`r + 2` petal pairs and retains all `2*r + 8` ordered boundary ports.
The fixed prefix is `2,1,2,0,2,3,1`; subsequent free ports are one, and
the tail hats are two or three, ending in three. The additional premise
is one actual current zero/one component containing every nonfirst free
port. This is observed component information, not independently chosen
boundary possibilities or a universal source-supply assertion.

Each inner hat lies between consecutive free ports in that component.
Complementary planar separation forces its current two/three component
to meet the boundary only at that hat. A common phase selects exactly
the components through colour-two inner hats. It preserves the prefix
and all free ports, leaves colour-three hats fixed, and makes every tail
hat three. One joint reconstruction, with hub three, colours every petal
and retains the entire final exterior. For positive `r`, when the first
inner hat is two, the initial field cannot extend directly: two adjacent
petals are forced to the same remaining colour.

The two [native consumers](../../../lean/fourcolor-classical/MettapediaFourColor/FanInnerHatNative.lean)
are 19- and 23-vertex spherical triangulations with hub degrees nine and
eleven, six and eight prescribed degree-five petals, and other rim
degrees 5, 5 and 7. Their actual exterior gate supplies the common
component. The [independent replay](audit_fan_inner_hat.py) checks one and
two elementary switches respectively, followed by complete native
colourings and exact exterior readback. These are ordinary spherical
occurrences; their global minimum degree is three. No internally
six-connected minimal-counterexample host is claimed.

The [audit](../../../lean/fourcolor-classical/MettapediaFourColor/FanInnerHatAudit.lean)
checks six generic and twelve native roots, requiring actual component
choices, physical histories and whole reconstruction. It excludes original
configuration certificates, completed Four Colour endpoints, native
fixture dependencies from the generic law, and the older source strategies.
The [receipt](fan-inner-hat-measurements.json) records the fresh leaf replay
and preserved earlier proof artifacts. There is no new colouring table,
oracle, catalogue removal or credited kernel saving. The current complete
assembly remains **633 coverage entries / 532 original certificates / 32 rules**.
Universal higher-fan source selection, even-degree and one-six variants,
native higher-hub smaller maps and strict descent remain open.

```sh
python3 tools/fourcolor/classical/replay_family.py \
  --reference lean/externals/fourcolor --mettapedia lean/mettapedia \
  --package lean/fourcolor-classical \
  --output lean/fourcolor-classical/.lake/fan-inner-hat \
  --library-output lean/fourcolor-classical/.lake/build/lib/lean \
  --modules FanInnerHatRepair FanInnerHatNative FanInnerHatAudit
python3 tools/fourcolor/classical/audit_fan_inner_hat.py \
  --kernel-report lean/fourcolor-classical/.lake/fan-inner-hat/family-results.json
```
