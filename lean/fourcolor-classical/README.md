# Classical Four Colour and compositional reconstruction

The current complete theorem is [TriangleChainComplete](MettapediaFourColor/TriangleChainComplete.lean),
with **633 coverage entries / 473 original repair certificates / 32 rules**.

The [Lean 4.36 compositional package](compositional/README.md) builds the
shared matching, sign and boundary repair laws with `lake build LocalRepair`.
The default `lake build` checks `PlanarRepair`, including the matching and
locality audits, geometric selection of a least cubic map, the
[conditional spherical theorem](MettapediaFourColor/LocalSphericalSelection.lean)
and its [transfer to plane drawings](MettapediaFourColor/LocalReference.lean).
It also checks the intrinsic parity and fan inductions. A second default
target, [EmbeddedRepair](compositional/EmbeddedRepair.lean), reconstructs
configuration 4 using the joint diamond law. The
[history theorem](MettapediaFourColor/Config4Reconstruction.lean) identifies
the two insertions behind the actual disk glued into the ambient map.
A third target, [FamilyRepair](compositional/FamilyRepair.lean), checks
the near-linear diamond bridge, diamond profiles, five-ring transport,
hinges, simultaneous wheels, five/six operations, distance layers,
branching junctions and loop histories. [One matching per junction](compositional/README.md#choosing-once-for-a-whole-network)
explains how to coordinate the choices in a whole diagram. It gives
an exact terminal test when the signs and permitted edits are specified.
The [two-exchange example](MettapediaFourColor/LocalTwinCut.lean)
explains why a pentagon may require a change of mark before a finishing
exchange. The open premise is a geometric improvement for one exposed
pair. The earlier complete classical assembly was checked on Lean 4.34. Its replay on 4.36 is a separate build.

The [source theorem](MettapediaFourColor/LocalPortFloodOriginalSource.lean)
colours every finite connected simple spherical triangulation with vertex
degrees five and six, at **all orders**. A nontrivial cyclic five-edge cut
gives compatible shore colourings. Otherwise the dual satisfies the
internal connectivity condition of the [wheel argument](compositional/README.md#all-original-fivesix-spheres).
Both branches return complete Tait colourings on the native dual. The
[older induction](MettapediaFourColor/FiveSixJointAudit.lean) and
[bounded Micromath comparison](../../tools/fourcolor/micromath/selection/README.md)
remain separate constructions.

The [degree-preserving induction](MettapediaFourColor/FourCycleAssembly.lean)
also permits degrees below five. Cut along triangles and induced squares,
keeping both possible diagonal fillings on each side of a square.
Each smaller graph inherits the original upper degree bound. This proves
colourability for every such sphere of maximum degree six. Different
[pieces](MettapediaFourColor/FourCyclePieces.lean) can also use different
laws, with degrees measured before gluing.

The [pentagon step](MettapediaFourColor/FiveCycleDescent.lean) works in
minimum degree five with no upper bound. An induced pentagon without a
common degree-five neighbour can be cut and reassembled, preserving
injective degree bounds on all recursive calls. The [hand argument](compositional/README.md#a-joint-choice-across-a-pentagon)
explains why the two sets of complete boundary colourings must intersect.

The [one-large-vertex theorem](MettapediaFourColor/ShortBoundaryAssembly.lean)
extends the result to all simple spherical triangulations with at most
one degree above six. The degree can be arbitrarily large, and one
such vertex is allowed in **each** maximal piece. The proof derives
internal six-connectivity when it needs it. It does not impose that
condition on the input.

The [straight return](compositional/README.md#a-straight-return-to-a-five)
contracts a whole row at once. A two-bit colour difference tells us
exactly when one complete colouring of the smaller map lifts. Parity
and the edges at the turn guarantee the lift for the stated returns.
A separate exchange rule can rescue rows with a different end.

At [a five beside a six](compositional/README.md#three-paths-at-a-five-beside-a-six),
three paths decide an unbounded exchange question. For one fixed split
of the palette, every successful sequence can be replaced by at most
one exchange on the quotient. A 17-vertex sphere shows why it matters
to reopen both pairs and change the split.
For a stationary quotient where direct filling fails, reopening
gives [independent control of all four tips](compositional/README.md#four-tips-on-reopening)
under one split. The same moves can force changes away from the tips.
At every five-six contact, [five switches](compositional/README.md#five-switches-and-a-count)
suffice to fill the centres or return to the smaller map with the four
tips restored and a different boundary reading. Unequal counts of the
two readings within a Kempe class guarantee a short completion.
At a six with two nonopposite neighbours of degree five,
[three preliminary switches](compositional/README.md#three-switches-to-line-up-a-six)
supply the paired field or finish. At consecutive fives a separate
count selects the first axis from an opening opposite it. Turning a
return on the smaller map into strict progress remains open.
At a six with neighbours of degrees 5,6,5 in succession,
[the diamond identity](compositional/README.md#two-hexagons-between-two-pentagons)
adds the counts of both openings. A chain back to one input forces
a complete colouring from the other. The geometry supplies such
returns for the patterns 5655** and 56565* and their reflections.
The [pentagon path argument](compositional/README.md#following-the-pentagons)
lets these counts travel through arbitrary connected patches of
pentagons. A particular crossing doubles them. At a terminal patch
every crossing towards another touching pair has two large faces
across a common edge between pentagons.
In the residual problem every pentagon touching another pentagon
must [touch a face of size at least seven](compositional/README.md#a-wheel-with-a-pentagonal-neighbour)
or a strict gain is possible. One rule for a nine-site rim covers
all the shorter profiles. It starts with any proper exterior field.
The [six-petal extension](compositional/README.md#two-large-faces-near-each-pentagon)
forces two distinct large faces near **every** pentagon if improvement
fails. For internally six-connected duals, pairwise distance at least
four between large faces now suffices for colourability.
The [two-pole theorem](compositional/README.md#two-poles-of-arbitrary-degrees)
lifts the separation restriction for two large faces. In the original
simple spherical triangulation, two vertices of arbitrary degree are
allowed in each maximal piece, with all other degrees at most six.
A two-row pattern handles the tight case for both parities.
The [paired rim count](compositional/README.md#a-fork-or-four-short-rims)
shows where residual improvement could still fail. A large face
has two large companions within three steps, or four large faces
have length at most fifteen and at most five non-pentagonal neighbours each.
The [seven-petal repair](compositional/README.md#a-fork-is-necessary)
rules out the paired alternative for residual failures. One large
face must have at least two other large faces within three steps.
The number of large faces is unrestricted.
The [separated pairs theorem](compositional/README.md#colouring-separated-pairs-from-geometry)
supplies the colouring directly from geometry on internally
six-connected maps. Each large face may have one large companion
within three steps. A six-site boundary has a four-round strategy
with twelve exceptional patterns.
[A branching budget](compositional/README.md#a-budget-for-branching-faces)
allows forests of nearby large faces. A residual failure needs
a cycle on at most five of those faces or at least twelve units
from branching faces of length seven through fifteen.
[Distances between companions](compositional/README.md#when-branches-cost-nothing)
remove the forest condition and the upper bound on the number
of branches when each centre's companions stay six steps apart.
With separation five, only exact five-step pairs can cost anything.
[Only four rim patterns](compositional/README.md#four-possible-positive-rims)
can contribute to failure with separation five. Six distinct
centres carrying such patterns would be necessary.
[Five steps between companions](compositional/README.md#five-steps-between-companions)
now suffice on the reduced sphere. A common rule on the
three nonzero edge differences repairs all four profiles.
[Two paths through adjacent middles](compositional/README.md#two-paths-through-adjacent-middles)
sharpen the four-step exception. In the residual exchange
problem, failure forces this geometry or three large
vertices pairwise within three steps.
[Two wings with one exterior](compositional/README.md#two-wings-with-one-exterior)
settles the positive touching rims in the absence of close triangles.
For a forest of large vertices in a reduced piece, at most three
isolated centres of degree eight through fifteen with a 5, 6, 5
rim segment suffice for four-colourability.
[Four contacts per bare pentagon](compositional/README.md#four-contacts-per-bare-pentagon)
allows cyclic networks of nonadjacent sevens on reduced pieces.
It assumes no triangle of large vertices at pairwise distance
at most three. The direct colouring also needs the absence of
a crowded subset, while the residual improvement uses the
given single-edge colourings.
[A weighted count](compositional/README.md#why-adjacent-sevens-can-be-allowed)
also handles adjacent sevens. Under the same triangle restriction
the residual improvement holds for degrees 5–7 and at least 36.
Direct colouring still requires the initial fields supplied by
the uncrowded condition.
[Starting outside a hole](compositional/README.md#starting-outside-a-hole)
removes that extra condition for degrees five through seven.
On a reduced piece it suffices to exclude three distinct sevens
pairwise at distance at most three. No bound on their number
or on the length of a cycle of nearby sevens is required.
[Three sevens anywhere](compositional/README.md#three-sevens-anywhere)
allows every arrangement of up to three degree-seven vertices
on a simple spherical triangulation of maximum degree seven.
Each maximal piece can use this theorem independently. The
contact inequality for failed wheel repairs has no degree limit.
[Count a rim once](compositional/README.md#count-a-rim-once)
gives an exposed hexagon repair and a weighted test for capped
cores. It needs no upper degree bound on the exposed vertex.
[Two pentagon neighbours](compositional/README.md#two-pentagon-neighbours)
derives a necessary degree inequality for the general residual
problem by counting the two flanks of each rim vertex.
[Contract toward a large vertex](compositional/README.md#contract-toward-a-large-vertex)
supplies the exterior colourings by induction. Every simple
spherical triangulation with at most three vertices of degree
above six per maximal piece has a complete four-colouring.
[Why four large vertices suffice](compositional/README.md#why-four-large-vertices-suffice)
extends the induction to four vertices above degree six in
each maximal piece. A rim count forces a periodic repair in
the tight case.
[When two hexagons ask for help](compositional/README.md#when-two-hexagons-ask-for-help)
extends the induction to five vertices above degree six per
maximal piece. Two adjacent hexagons between pentagons cannot
both require full payment under failed repairs.
[Keeping several neighbours](compositional/README.md#keeping-several-neighbours)
lets any set of rim vertices remain in one exterior. Under the
residual hypotheses a failure requires at least six large vertices
each with at most four large neighbours, regardless of the total
number of large vertices.
[Surviving large vertices](compositional/README.md#surviving-large-vertices)
uses the graph induced by the vertices of degree above six.
The induction now covers spheres where no three such vertices
are pairwise nonadjacent. It also covers up to seven, eight or
nine of them when they have a spanning subgraph of constant
degree two, three or four, respectively.
[A pentagon count](compositional/README.md#why-a-bare-pentagon-costs-four)
gives a separate necessary condition in a minimal obstruction.
Count degree-seven vertices and pentagons touching either a
vertex of degree at least eight or one of two adjacent large
vertices. The sum must reach sixteen.
In the [residual problem](compositional/README.md#bare-pentagons-form-disjoint-pairs)
a pentagon without a large neighbour can share neighbours with at
most one other such pentagon. Two distinct partners give a strict
gain using one opened edge and a single exterior colouring.
The [capped wheel](compositional/README.md#why-the-last-shared-pair-disappears)
rules out even a single such pair. The argument also works with
the low-neighbour erasures from smaller maps. It forces the
degree-seven count plus twice the exposed pentagon count to reach
thirty plus the total excess of large degrees over seven.
[Spacing the contacts](compositional/README.md#why-twelve-pentagons-need-direct-contact)
rules out a residual failure with fewer than twelve pentagons
next to a vertex of degree at least eight or to a seven with a
large neighbour. The estimate needs no separation of the large
vertices. Its application on the original triangulation uses the
smaller-map hypothesis.
[A stronger allowance](compositional/README.md#why-one-pair-of-links-suffices-with-six-large-vertices)
gives a complete induction when there are six large vertices and
one is adjacent to two others. In the remaining six-vertex case
all six would have to attain the same charge bound exactly.
[A second transfer](compositional/README.md#why-all-six-large-vertices-cannot-tie)
eliminates that equality case. Six large vertices per maximal
piece suffice at any distances and degrees. The proof still needs
coverage when a piece contains seven or more.
[A weighted transfer](compositional/README.md#how-to-pay-for-a-bare-pentagon)
now covers seven such vertices per piece. It charges the cost of a
bare pentagon on specific incident edges. The remaining case requires
at least eight large vertices in a single piece.
[A movable boundary](compositional/README.md#how-to-move-a-boundary-before-repairing-it)
also handles adjacent sevens with two shared hexagons and enough
private pentagons. This is a local reduction in the remaining
internally six-connected case, with no bound on the number of large
vertices.
[One rim calculation](compositional/README.md#why-one-calculation-covers-both-orientations-and-shorter-rims)
also handles a shared pentagon and a second pentagon across one
edge. It covers both orientations and every assignment of five or
six to five free neighbours.
[Eight large vertices](compositional/README.md#why-eight-large-vertices-suffice)
now suffice, with no bound on their degrees. In the only equality
case one seven supplies the pentagon needed to repair its neighbour.
[Pruning the pentagon graph](compositional/README.md#why-a-pentagon-branch-needs-a-leaf)
gives an obstruction of unbounded size. A branch surviving leaf
deletion forces a repair unless its centre sees a vertex of degree
at least eight.
[Adjacent tight links](compositional/README.md#why-tight-links-cannot-touch)
give a repair even if the other large neighbours have unbounded
degree. The argument keeps one visible throughout the exchanges.
[A selection argument](compositional/README.md#four-independent-large-vertices)
colours every spherical triangulation with no four pairwise
nonadjacent vertices of degree at least seven. The condition
can also be applied separately inside each maximal piece.
[A connected set of five pentagons](compositional/README.md#five-connected-pentagons)
supplies a colouring of the reduced cubic map when every neighbour
of those pentagons has degree at most seven in the triangulation.
The two ends use a common exterior field.
[A count of run ends](compositional/README.md#eight-pentagon-clusters)
bounds how much each cluster can contribute. When pentagons
touch only pentagons and heptagons, a remaining obstruction
needs at least twenty large faces and eight distinct clusters
of three or four pentagons.
[A single centre](compositional/README.md#one-centre-and-three-exceptions)
can account for an unbounded number of large neighbours. A
spherical triangulation is four-colourable if all but at most
three vertices of degree at least seven are the centre or
adjacent to it. The centre itself may have any degree.
[Two centres](compositional/README.md#two-centres) suffice,
even when their neighbourhoods overlap. Either neighbourhood
may be replaced by any four vertices. The choice can be made
separately on each maximal piece.
[Rational weights](compositional/README.md#overlapping-covers)
also work. For example, four neighbourhoods covering every large
vertex twice suffice, even when no two would cover them once.
The [opposite wings repair](compositional/README.md#opposite-wings)
forces a simultaneous matching of crowded degree-seven vertices
with no larger neighbour to less crowded degree-seven neighbours
in a failed instance.
[Directed requests](compositional/README.md#directed-requests)
improve the reduced bounds to 26 large faces and ten active
pentagon clusters when pentagons meet only pentagons and heptagons.
[Nine large vertices](compositional/README.md#nine-large-vertices)
gives four colours on any connected simple spherical triangulation
with at most nine vertices above degree six, also piece by piece.
[Five independent large vertices](compositional/README.md#five-independent-large-vertices)
gives four colours if no five vertices of degree above six are
pairwise nonadjacent. In particular four cliques can cover them.
[Mixed neighbourhood covers](compositional/README.md#mixed-neighbourhood-covers)
combine these criteria, for instance one closed neighbourhood
and up to five exceptional large vertices anywhere on the sphere.
[Disjoint large stars](compositional/README.md#disjoint-large-stars)
give a second criterion on reduced spheres. Every pair of large vertices
may be as close as distance three, regardless of how many there are.
[Overlapping rims](compositional/README.md#overlapping-rims)
allow common neighbours under an exterior colouring condition.
A local score below twelve in total forces a repair.
[Sharing a rim](compositional/README.md#sharing-a-rim) removes
the charge at every large centre whose neighbours see no other one.
[Shared hexagons](compositional/README.md#paying-for-shared-hexagons)
give two further degree bounds without assuming that large centres are separated.
[Trimming triples](compositional/README.md#trimming-triples)
allows three exceptional large vertices and an arbitrary number of other large rims under local conditions.
[Counting the ends of runs](compositional/README.md#counting-the-ends-of-runs)
removes the length limit on pentagon runs and locates a remaining obstruction at paired large rims.
[Pairing shared pentagons](compositional/README.md#pairing-shared-pentagons)
allows unbounded overlap at pentagons on independent large rims under the hexagon condition.
[Thirty units per heptagon](compositional/README.md#thirty-units-per-heptagon)
gives an Euler test for native gain, including the case of at most 32
pentagons in pentagon triangles when every pentagon touches only fives and sevens.
[Three pentagons](compositional/README.md#six-sites-around-three-pentagons)
give a six-site language for every nonfinishing exterior class and
a proof of the contact edges forced by changing a single component.
[Three switches](compositional/README.md#a-fill-or-a-new-stripe-in-three-switches)
suffice to fill a triangle of pentagons from an alternating exterior
or to return to the identical rim with a new equality pattern.
[Shared switches](compositional/README.md#paths-and-barriers-for-shared-switches)
use binary implications to test a proposed path or pair of barriers
and reconstruct a single exterior colouring.
[Binary cuts](compositional/README.md#a-distance-law-for-component-switches)
encode both exact reachability and the number of rounds when each
round can switch arbitrarily many components of one difference.
[Reversible switches](compositional/README.md#reversible-diameter-switches)
on six sites force intersecting paths if no colouring in a class fills.
[One connected cut](compositional/README.md#one-connected-cut-for-two-rounds)
detects exactly when two rounds with fixed first direction can fill
the three holes. A 61-vertex sphere requires three from the given field.
[Independent interfaces](compositional/README.md#independent-interfaces)
explain exactly how one component exchange can satisfy arbitrarily
many edge requests after a connected deletion.
[Shared targets](compositional/README.md#shared-targets) determine
when several repairs can meet. A sharp bound on odd bipyramids
separates fixed schedules from schedules chosen at the seam.
[Three openings](compositional/README.md#when-every-pair-succeeds)
can each pair up successfully without ever reaching one shared colouring.
[Persistent openings](compositional/README.md#keeping-a-spoke)
follow a common five-neighbour exterior for two rounds at a time.

An earlier ground-up extension is [joint polygon filling](MettapediaFourColor/PolygonHoleBatchOutput.lean):
independent holes use explicit ear-removal/fan-filling programs, with shared
boundary parity, one actual spherical output and six fewer darts per centre.
Its [complete reconstruction](MettapediaFourColor/PolygonHoleBatchWitness.lean)
uses one whole colouring. Geometry now supplies the operation for every row length of
[five-column cylinders](MettapediaFourColor/FiveCylinderAllRows.lean), every
positive-frequency [icosahedral dome](MettapediaFourColor/IcosahedralPolygonSupply.lean),
and every positive-frequency refinement of an arbitrary-length
[six-column cylinder](MettapediaFourColor/CylinderAffinePolygonSupply.lean).
No further refinement of those input maps is performed. The affine consumers
derive their coarse colourings from earlier geometric operations; the generic
affine theorem does not supply a colouring of an arbitrary coarse sphere.

The [cyclic-band fold](MettapediaFourColor/CyclicBandNativeFold.lean) supplies
the even-row branch from the existing antiprism base. Removing `p` row pairs
removes exactly `12*p*width` actual darts. A full column period fixes both
boundary rings and transports every complete shorter colouring in a
[shared graph exterior](MettapediaFourColor/CyclicBandContext.lean).
Native replacement in an arbitrary exterior remains a separate obligation.
The [geometric collapse](MettapediaFourColor/CyclicBandContextQuotient.lean)
now gives the exact smaller graph quotient, with connected fibres and a
strict vertex decrease, in any shared graph exterior. It is distinct from
the colouring fold: contracting edges supplies geometric minor data,
while the fold reconstructs colours without identifying adjacent vertices.
The [native tests](../../tools/fourcolor/classical/band-quotient-measurements.json)
include asymmetric icosahedral caps. Spherical realization from a general
graph-annulus occurrence still requires its actual facial rotations; the
oriented native cell criterion below now supplies this realization.

The [native capped-band construction](MettapediaFourColor/CappedBandGeometry.lean)
now derives the whole sphere from two arbitrary indexed triangular disk
caps and the intervening band. Its
[twist-compensated shortening](MettapediaFourColor/CappedBandTwist.lean)
reindexes the far cap attachment in the smaller map. Every actual cap
vertex and its complete colour remain fixed, without cap symmetry or a
full-turn period. Any positive number `p` of row pairs can be removed,
with exactly `12*p*width` fewer native darts.
The [two native consumer families](MettapediaFourColor/CappedBandNativeConsumers.lean)
include a wheel disk paired with an open icosahedral cap.
An [independent native replay](../../tools/fourcolor/classical/check_strong_twisted_annulus.py)
recognizes a 106-column annulus in the preserved 4,539-vertex source and
shortens it to 4,327 vertices, preserving both complete caps and removing
1,272 darts. The [receipt](../../tools/fourcolor/classical/capped-band-measurements.json)
distinguishes the generic Lean law from that program-checked occurrence.
Universal extraction from the first chart contact, and the non-annular
defect cases, remain open. No additional classical removal is credited.

The [native cut criterion](MettapediaFourColor/NativeAnnulusRecognition.lean)
now obtains both indexed disk caps from the actual induced rotation,
two complete boundary circuits, triangular returns and exact source-degree
losses. Inherited Euler balance forces separation; component restriction
preserves the original face steps and accounts for every retained edge.
The [native replay](../../tools/fourcolor/classical/check_annulus_native_cut.py)
checks those geometric inputs in the two cap constructions and the
preserved large source. After its shortening, the 4,327-vertex residual
has only two simple regular straight-transport cycles. Both develop just
two band steps and are too thin for another row-pair shortening.
This refutes that particular universal supply assertion; non-straight
bands and other compatible reductions remain undecided. Supplying the
cut criterion from arbitrary first contact is still open.

The [native triangular-cell theorem](MettapediaFourColor/NativeBandOccurrence.lean)
now supplies that entire cut criterion from an injective array of the two
actual oriented triangles in each band column. Cyclic native vertex orders
force every interior star to be complete. The end vertices lose exactly two
specified neighbours, the two induced facial circuits have opposite column
directions, and every other face remains triangular. Pure index reversal
puts the two boundaries in a common order; no cap symmetry is assumed.
Together with the original sphere and minimum degree four, these facts
derive both complete disk caps and their actual disjoint component regions.
Boundary chords belonging to a cap are retained.

The [audit](MettapediaFourColor/NativeBandOccurrenceAudit.lean) checks 35 roots
and 10,016 declarations, excluding the completed theorem, classical repair
certificates, discharging and minimal-counterexample assumptions. The
[receipt](../../tools/fourcolor/classical/native-band-occurrence-measurements.json)
records eleven fresh leaf replays and actual cell checks on the two cap
families, the preserved large source and its thin residual. The theorem
does not assert that every five/six sphere contains a sufficiently thick
injective band.

The [original-source shortening](MettapediaFourColor/NativeBandSourceFold.lean)
now consumes these actual cells. The two induced cap regions and the band
interior partition the original vertices bijectively. Every retained edge
lies in one actual cap; every edge meeting the interior belongs to its
complete native star. This supplies the whole-source graph map used by
reconstruction, rather than only a correspondence of displayed rows.
The smaller rotation is spherical, every complete smaller colouring pulls
back to a proper colouring of the original graph, and all actual cap colours
remain fixed. The exact decrease is `12*p*width` measured against the
original graph's dart count.

The [source audit](MettapediaFourColor/NativeBandSourceAudit.lean) covers
58 roots and 10,947 declarations with the same trust exclusions. Its
[receipt](../../tools/fourcolor/classical/native-band-source-fold-measurements.json)
records six further fresh module replays. No smaller-map planarity or
successful boundary colouring is assumed. The smaller sphere is not claimed
to remain in the five/six subclass. Universal chart supply, thin-band and
non-annular contacts remain open; no additional classical certificate is removed.

The [thin-band obstruction](MettapediaFourColor/ThinBandPaletteObstruction.lean)
rules out a stronger fixed-interface repair: nine joint boundary observations
block every pair of independent whole-cap colour permutations. Its native
consumer uses actual middle-row edges. The
[independent replay](../../tools/fourcolor/classical/check_thin_cap_palette_obstruction.py)
constructs an actual 4,327-vertex source and a 4,221-vertex one-row-shorter
target, generates a complete target colouring without a stored colouring
table, and checks those observations and every target edge. The small
impossibility theorem is Lean-proved; this large native realization is
program-checked. Other cap registrations and component recolourings remain
undecided, and source colourability is not refuted.

Importantly, that same replay verifies the existing wheel-recognition domain
on the 4,327-vertex source, including 4,255 all-six stars. Thus the thin-band
failure does not obstruct every existing operation. Universal supply of that
wheel domain from five/six spherical geometry remains open. The
[receipt](../../tools/fourcolor/classical/thin-band-palette-measurements.json)
records four audited roots, two fresh leaf checks and the native replay;
no classical dependency removal is credited.

The [original five/six dual theorem](MettapediaFourColor/NativeFiveSixDual.lean)
now derives cyclic-five connectivity directly from the input sphere.
Distinct triangular faces share at most one edge, so the actual dual is
simple. It retains the source darts and edges, is connected, cubic,
spherical and bridge-free, and its face periods are precisely the original
vertex degrees. A dual cut is an original binary face boundary; its
nonempty support has at least three edges. The existing inward-peeling
argument then excludes cyclic cuts of sizes three and four on this same
source, without a distinguished tangle or noncolourability premise.
This reconstructs the known cyclic connectivity of fullerenes; see
[Kutnar–Marušič, introduction](https://arxiv.org/abs/math/0702511).

The [audit](MettapediaFourColor/NativeFiveSixDualAudit.lean) checks 31 roots
and 22,908 declarations, excluding the complete theorem, classical repairs,
discharging and counterexample minimality. The
[receipt](../../tools/fourcolor/classical/native-five-six-dual-measurements.json)
records eight fresh leaf checks. Nontrivial five-cut classification,
geometric cylinder recognition and the full wheel-domain supplier remain
open. Cyclic-five connectivity is an input to those steps, not a colouring
or a complete coverage theorem.

The [original short-cycle geometry](MettapediaFourColor/NativeFaceCorners.lean)
now proves that every source triangle is facial. The
[four-cycle theorem](MettapediaFourColor/NativeFourCycleChord.lean) proves
that every source four-cycle has a chord. An actual source cycle supplies
its exact dual edge cut; cyclic-five connectivity forces a one-face or
two-adjacent-face shore at widths three and four respectively. These are
geometric statements on the original sphere, independent of minimality.

[OriginalWheelSupply](MettapediaFourColor/OriginalWheelSupply.lean) consumes
both results. Its only additional wheel guard is explicit: every induced
five-cycle has a common degree-five neighbour. Under that condition,
Euler and packing supply a nonempty separated wheel batch above 72
vertices, one smaller spherical carrier and compatible reconstruction
from its complete colouring, with strict original-dart descent.
The five-cycle condition is not proved universal; smaller outputs are
not assumed to retain degrees five and six.
The [audit](MettapediaFourColor/NativeShortCycleSupplyAudit.lean) checks
21 roots and 24,874 declarations, excluding the complete theorem,
classical configuration certificates, discharging and counterexample
minimality. The [receipt](../../tools/fourcolor/classical/native-short-cycle-supply-measurements.json)
records seven fresh leaf checks. Five-cycle classification, geometric
cylinder recognition, the at-most-72-vertex residual and induction-domain
closure remain open. No additional certificate removal is credited.

An [induced original five-cycle](MettapediaFourColor/NativeInducedFiveCut.lean)
now supplies its actual matching cyclic five-cut. Its crossed edges retain
their source identities; both shores are connected and contain cycles.
[Connected-side Euler](MettapediaFourColor/NativeFiveShoreFilling.lean)
proves that a five-vertex shore supplies an actual degree-five source
vertex adjacent to the whole cycle. An unfilled cycle therefore has at
least seven vertices on each dual shore. These statements use neither
minimal-counterexample structure nor the older minimality-based filling law.

The [geometric consumer](MettapediaFourColor/NativeFiveCutGeometry.lean)
also supplies exactly five actual transition faces, exactly two crossing
occurrences on each, and at most twenty remaining facial occurrences.
This numerical budget does not yet identify two simple ten-cycle
boundaries or a sequence of hexagonal rings. Those recognition and peeling
steps, and the terminal cylinder correspondence, remain open.
The [audit](MettapediaFourColor/NativeFiveCutGeometryAudit.lean) checks
17 roots and 23,265 declarations with standard axioms, excluding the
completed theorem, classical repairs, discharging and minimality-based
five-cycle filling. The [receipt](../../tools/fourcolor/classical/native-five-cut-geometry-measurements.json)
records five fresh leaves and four fixed native replays, including two
unfilled cylindrical cuts and a filled cut in the 4,327-vertex residual.
Run `python3 tools/fourcolor/classical/check_native_five_cut_geometry.py`.
The native occurrence replays are program evidence, separate from the
generic Lean theorems. No further certificate removal is credited.

The [native five-cut boundary theorem](MettapediaFourColor/NativeFiveCutBoundaries.lean)
now supplies those two complete simple shore circuits, with all actual
ports on the corresponding facial return and joint length at most twenty.
The matching comes from the original induced five-cycle. A uniform
[bridge exclusion](MettapediaFourColor/MatchingFiveShoreBridge.lean) proves
that a bridge would leave two cyclic components needing at least four
distinct original cut ports each, exceeding the five available. It uses
exact five-cuts rather than a size-at-most-four cut with contradictory
cardinality assumptions.

The [audit](MettapediaFourColor/NativeFiveCutBoundariesAudit.lean) covers
eleven roots and 23,008 declarations with standard axioms. Its exact-five
bridge proof excludes the older small-cut bridge theorems; the source's
cyclic-five connectivity still legitimately uses the earlier exclusion of
smaller cyclic cuts. The [receipt](../../tools/fourcolor/classical/native-five-boundaries-measurements.json)
records four fresh leaves and actual induced-rotation replays on four
fixed sources. Run
`python3 tools/fourcolor/classical/check_native_five_boundaries.py`.
Both unfilled examples have boundary lengths ten and ten. The generic
[length theorem](MettapediaFourColor/NativeFiveCutLength.lean) now derives
this equality from every unfilled original five-cycle. Its actual shore
patch has five degree-two ports; Euler and inner face length at least five
force a nonempty cyclic strict interior. Cyclic-five connectivity then
forces each outer boundary to have length at least ten. The joint budget
makes both lengths exactly ten.

The [hexagonal-face theorem](MettapediaFourColor/NativeFiveCutHexagons.lean)
then shows that all five actual transition faces are hexagonal. A pentagon
would lower the joint budget below twenty. This reconstructs the local
boundary conclusion of Kutnar–Marušič,
[Lemma 2.3](https://arxiv.org/html/math/0702511v1#S2), retaining the actual
source cut and complete native shore circuits.
The [audit](MettapediaFourColor/NativeFiveCutHexagonsAudit.lean) excludes
counterexample minimality, the complete theorem and classical certificates.
The [receipt](../../tools/fourcolor/classical/native-five-hexagons-measurements.json)
separates fresh Lean checks from four fixed native program controls. Run
`python3 tools/fourcolor/classical/check_five_shore_density.py`.
Ordered ring attachments and cylinder recognition remain
open. No further original certificate removal is credited.

Finite peeling is now [proved on the actual source](MettapediaFourColor/ExactFiveTerminalPeeling.lean).
Every cyclic five-cut is a matching, by a cubic vertex-toggle argument
against cyclic-five connectivity. Removing a supplied ten-cycle shore
boundary produces another exact five-cut with both cycle witnesses and
exactly ten fewer actual dual vertices. Iteration reaches the five faces
around an actual original degree-five vertex; a shore has size `5 + 10*n`.
The original unfilled five-cycle supplies the first cut, without assuming
a successful decomposition or a colouring.

This verifies the descent part of the pentacap argument in
[Kutnar–Marušič, Theorem 2.4](https://arxiv.org/html/math/0702511v1#S2).
The [audit](MettapediaFourColor/ExactFivePeelingAudit.lean) covers twenty
roots with standard axioms and excludes counterexample minimality,
the complete theorem and classical certificates. The
[receipt](../../tools/fourcolor/classical/native-five-peeling-measurements.json)
records ten fresh module replays and actual induced-rotation controls on
both shores of two fixed cylindrical sources. Run
`python3 tools/fourcolor/classical/check_native_five_peeling.py`.
Ordered annular layer reconstruction and native cylinder recognition
remain open. Decreasing shore cardinality is recognition progress, not
a new colouring reduction or a proof of universal five/six coverage.
No further original certificate removal is credited.

The [native layer boundary](MettapediaFourColor/FiveCutLayerBoundary.lean)
now has exactly its ten cycle edges. The inward port map is bijective;
five old ports and five inward exits saturate the boundary degree budget.
Every actual edge between boundary vertices occurs in the supplied walk,
so there are no hidden chords. The
[port-order theorem](MettapediaFourColor/PortBoundaryOrder.lean) identifies
the exact boundary dart at each port: it is the next original rotation
dart. Its proof uses the retained port-face observation and the same
complete native boundary circuit.

The [audit](MettapediaFourColor/FiveCutLayerBoundaryAudit.lean) checks
eleven roots with standard axioms, including the actual edge-exhaustion
and port-face dependencies. The
[receipt](../../tools/fourcolor/classical/native-five-layer-boundary-measurements.json)
records three fresh modules and stronger checks on the same two fixed
native sources. The reverse-interface theorem below now identifies the
next outside boundary. Whole-source cylinder recognition remains open.
No further original certificate removal is credited.

The [native reverse-interface theorem](MettapediaFourColor/NativeReversedFiveInterface.lean)
now identifies that next boundary exactly. The five old ports and the five
inward targets are disjoint and partition the actual old ten-cycle. At an
old port the new outside retains the full original star; at a new port
cubic rotation forces the next boundary direction. These local cases
propagate around one fixed complete face orbit. Simplicity then excludes
additional darts and fixes every next face step to the old predecessor.
The next outside boundary is therefore precisely the reversed old
ten-cycle, including when the new inside is a terminal pentagon.

This result preserves literal original endpoints and directions; it does
not merely compare boundary lengths or unordered vertex sets. Its source
hypotheses are an original five/six sphere and an actual cyclic five-cut
with a ten-cycle shore of at least six vertices. The existing peeling
argument supplies those hypotheses on each nonterminal layer.
Whole-source cylinder recognition, pentacap registration and the resulting
colouring reduction remain open, as do the non-cylindrical at-most-72
residual, output-domain closure and higher-degree coverage.
The [audit](MettapediaFourColor/NativeReversedFiveInterfaceAudit.lean)
checks the actual port partition, original rotations, face-orbit propagation
and exhaustive support. The
[receipt](../../tools/fourcolor/classical/native-reversed-interface-measurements.json)
records fresh Lean replays and stronger reverse-order controls on the same
two fixed cylindrical sources. No additional certificate removal is credited.

[Native facial transport](MettapediaFourColor/FlatTransportDefect.lean) now
proves that every two-dimensional translation orbit on a five/six sphere
encounters a pentagon, with a transcript whose earlier sources are six-valent.
One direction alone can close into a regular ring. The theorem does not
give an injective chart, classify its first self-contact or turn a defect
encounter into a reduction. The [receipt](../../tools/fourcolor/classical/native-chart-fold-measurements.json)
separates these proofs from the remaining collision and universal supply problems.

An [internally even triangular disk](MettapediaFourColor/TriangularDiskDoubleColouring.lean)
now obtains a complete three-colouring by native doubling along its simple
outer boundary. Euler counts, connectedness, actual vertex cycles and even
degrees are proved for the constructed sphere; every original edge is
retained in the pullback. This reconstructs the classical disk criterion.
The [induced-exterior consumer](MettapediaFourColor/GeometricExteriorCorner.lean)
supplies the common field for a corner exchange from explicit disk geometry,
without an input colouring. General connected-region complements can have
multiple components and cut vertices, so their geometric decomposition is
still open. A complete compatible interior and strict core elimination do
not follow from this exterior theorem. The
[receipt](../../tools/fourcolor/classical/exterior-disk-double-measurements.json)
separates the generic Lean proofs from five program-checked native sources.

The universal supplier remains open. A specified minimum-forest lift has a
checked exterior obstruction. Its connected-region repair now has a
[supplied tree with at most ten junctions and actual separator/distance constraints](MettapediaFourColor/DefectRegionGeometry.lean).
A [joint three-arm law](MettapediaFourColor/JunctionFiveRepair.lean) extends to
[arbitrary arm lengths in the actual induced triangular grid](MettapediaFourColor/JunctionArmEdges.lean).
It preserves complete shared port witnesses and exterior colours. Its finite
base has 13 periodic strip states and 234 complete junction colourings on
97 vertices, checked by a proved decoder. No universal spherical occurrence,
crowded-defect extension or additional classical removal is claimed.
The [receipt](../../tools/fourcolor/classical/polygonal-hole-measurements.json)
separates Lean proofs, finite experiments and the remaining supply problem.

The [minimum-region geometry](MettapediaFourColor/DefectCoreGeometry.lean)
now bounds an exceptional core by 64 actual region vertices and supplies
ambient corridor-distance constraints. A
[joint overlap repair](MettapediaFourColor/JunctionOverlapRepair.lean)
uses two actual component exchanges to join existing fields on a 159-vertex
induced union. Its complete boundary contracts remain shared.

The [boundary-release obstruction](MettapediaFourColor/BoundaryReleaseCoreGeometry.lean)
proves that one jointly realized 20-variable relation admits no extension
retaining each exterior colour or changing it only to colour four. An
[independent native replay](../../tools/fourcolor/classical/boundary-release-core-measurements.json)
realizes it on a minimum 188-vertex defect region in a 4,539-vertex sphere.
Absorbing two original vertices supplies a checked 124-hole mixed programme,
4,415 output vertices and 744 fewer darts. The finite obstruction and
actual-path implication are Lean-proved; the native occurrence, minimum
and positive repair remain program certificates. Universal adaptive supply
is open. Two absorbed vertices are sufficient, not certified optimal.

The [joint fan-filling theorem](MettapediaFourColor/FanHoleBatchOutput.lean)
now reaches **minimum-degree-five pieces**. Independent degree-five/six
stars are filled simultaneously, preserving shared boundary vertices and
actual edge identities. Joint parity cancellation gives an Eulerian sphere;
its complete three-colouring reconstructs with one fourth colour for the
removed centres. Every centre removes exactly six actual darts.

Geometry supplies the choices for two unbounded families:

- [Every capped antiprism](MettapediaFourColor/AntiprismColouring.lean), with
  rim length at least five, including the icosahedron. These pieces have no
  clique separator of size at most three. Both rim parities are covered.
- [Six-column capped cylinders](MettapediaFourColor/FiniteCylinder.lean) of
  arbitrary length. Four end fillings cancel the twelve degree-five end
  vertices while leaving the degree-six interior unchanged.

The [intrinsic assembly](MettapediaFourColor/IntrinsicFanAssembly.lean) now
admits antiprisms as geometrically recognized pieces alongside the earlier
Eulerian and small bases. Its native cuts, recognition and reconstruction
are proved without a supplied decomposition or successful colouring.

The [refined-corridor theorem](MettapediaFourColor/RefinedIcosahedralFanReduction.lean)
now supplies a joint reduction across arbitrarily separated odd vertices.
At every icosahedral refinement frequency `3*m`, with `m >= 2`, six coarse
matching edges carry `12*m` independent hexagonal holes. Actual junctions
cancel, and the twelve original degree-five vertices receive exactly one
terminal parity change each. The output is an Eulerian sphere with exactly
`72*m` fewer darts. One complete output colouring reconstructs all retained
colours and gives every removed centre colour four.

The [matching law](MettapediaFourColor/MatchedRefinementCorridors.lean) proves
geometric independence uniformly for disjoint coarse edges, including across
shared triangle boundaries. The [audit](MettapediaFourColor/HexagonalTransportAudit.lean)
excludes the complete theorem, repair certificates, discharging and
minimal-counterexample premises. This refinement family already had a
different native colouring proof; the new result is its supplied simultaneous
reduction, rather than a first colourability theorem.
The [receipt](../../tools/fourcolor/classical/hexagonal-transport-measurements.json)
records the 49-root dependency audit and fresh leaf replays separately from
the preserved classical lane gate.

The [independent replay](../../tools/fourcolor/classical/check_hexagonal_transport.py)
also tests analogous formulas on refined antiprisms of both rim parities
and refined cylinders of different widths and lengths. Those additional
formulas remain program-checked. The six-column cylinder refinements also
have the uniform Lean consumer below. The 42-vertex fixture rules out hexagonal
fans alone for that geometry by an exact capacity argument, and supplies
a mixed pentagonal/hexagonal repair. General mixed-hole supply remains open.

The [native route theorem](MettapediaFourColor/SphericalParityRoutes.lean)
now supplies disjoint paths for every simple spherical triangulation whose
degrees are five or six. A minimum parity edge set has no cycles or branches;
its endpoints are exactly the degree-five vertices. Along each path, choices
of the actual incident oriented faces compose through every turn. The
minimum T-join and disjoint-path argument reconstructs
[Došlić–Vukičević, Corollary 5](https://doi.org/10.1016/j.dam.2006.12.003),
with attribution; its use for native fan corridors is a separate step.

[NativeRefinementSphere](MettapediaFourColor/NativeRefinementSphere.lean)
constructs the refined sphere from the original geometry at every positive
frequency. The cells are actual triangular faces, their edge mates are
derived, and original corner degrees are preserved. No fine-map geometry,
colouring or successful reduction is supplied as an input. The
[route audit](MettapediaFourColor/SphericalParityRoutesAudit.lean) excludes
the completed theorem, configuration certificates and discharging.

The [three physical replays](../../tools/fourcolor/classical/check_native_parity_routes.py)
include bent paths in a 32-vertex source with degree-five/six vertices. Its
frequency-six refinement admits 40 independent hexagonal holes and a native
spherical quotient with 240 fewer darts; complete colouring reconstruction
passes. These exact fixture counts remain program checks.

The [complete supplied reduction](MettapediaFourColor/SuppliedNativeFanReduction.lean)
now closes the uniform bridge. For **every** finite simple spherical
triangulation with degrees five or six and every `m >= 2`, it supplies
native face charts and independent hexagonal corridors in the frequency
`3*m` refinement. Consecutive edges retain the same face choice at both
ends. Actual turns, shared endpoints and shared cell boundaries are all
covered. The whole batch cancels every odd degree and produces one smaller
Eulerian sphere. If the selected parity forest has `e` edges, there are
`2*m*e` holes and exactly `12*m*e` fewer darts. One complete three-colouring
reconstructs with all retained values unchanged and all removed centres
assigned the fourth colour.

The theorem supplies the paths and compatible choices from the original
geometry; none is a favourable-choice premise. The
[cylinder consumer](MettapediaFourColor/RefinedCylinderFanReduction.lean)
allows both arbitrary coarse length and arbitrary refinement parameter.
Together with the explicit icosahedral consumer, it instantiates the same
joint transport on two different geometric constructions. The
[audit](MettapediaFourColor/SuppliedNativeFanAudit.lean) and
[receipt](../../tools/fourcolor/classical/native-fan-reduction-measurements.json)
cover the full supply-to-reconstruction chain.

**Scope:** the conclusion colours the actual refinement. Original edges
have become paths, so restricting its colours to original vertices does
not colour the unrefined graph. Universal supply on unrefined five/six
spheres, and then on general minimum-five pieces, remains open. No further
classical certificate removal is credited; the baseline stays **633 / 473 / 32**.

The [isolated-pentagon obstruction](MettapediaFourColor/IsolatedPentagonObstruction.lean)
proves that pentagonal holes alone cannot suffice on a precise separated-defect
domain. An [independent replay](../../tools/fourcolor/classical/check_supplied_fan_geometry.py)
constructs a 92-vertex instance and repairs that one instance using both hole
sizes; it does not prove general mixed-hole supply. The
[extension audit](MettapediaFourColor/MinimumFiveFanAudit.lean) checks 47 roots
and 12,484 declarations, excluding the complete theorem, classical repair
certificates, discharging and minimal-counterexample premises. The
[receipt](../../tools/fourcolor/classical/minimum-five-fan-measurements.json)
separates Lean proofs, finite experiments and retained imports. Classical
counts remain **633 / 473 / 32**; no new removal or total speedup is claimed.

## Eulerian foundation and triangle assembly

The separate [intrinsic theorem](MettapediaFourColor/IntrinsicParityColouring.lean)
now proves four-colourability from a degree-only geometric class condition:
every maximal induced piece without a clique separator of size at most three
is small (at most four vertices) or has all degrees even. The ambient
spherical embedding supplies the pieces' embeddings; no decomposition tree,
per-piece rotation or colouring is an input.

Eulerian pieces reduce by native degree-two removal and degree-four folding.
Actual triangle cuts split non-base assemblies, and one whole palette
permutation glues their complete colourings. All operations have strict
actual dart descent. This reconstructs the classical Golovina–Yaglom
Eulerian theorem as a reusable foundation, with attribution to the
[Tsai–West account](https://dwest.web.illinois.edu/pubs/eultri.pdf).

[Actual consumers](MettapediaFourColor/IntrinsicAssemblyConsumers.lean)
include branching assemblies with `6*k+14` vertices and nested assemblies
with `6+n` vertices. Both use nontrivial even bipyramids and tetrahedral
insertions. The general [selected-face constructor](MettapediaFourColor/SelectedFaceInsertions.lean)
derives spherical geometry and recognition at every application.

A [parity-pair fold](MettapediaFourColor/ParityPairReduction.lean) extends the
operation to a four-valent hub with a legal opposite pair carrying all
possible odd-degree defects. Their degrees must sum to an even number.
Its output is Eulerian; every complete smaller four-colouring reconstructs.
[Odd bipyramids](MettapediaFourColor/OddBipyramidReduction.lean) supply every
guard at all odd rim lengths at least five and lie outside the first class.
Universal supply beyond the domains above remains open.

The [audit](MettapediaFourColor/IntrinsicReductionAudit.lean) covers 31 roots
and 11,697 declarations. It excludes the complete Four Colour theorem,
original repair certificates, discharging and minimal-counterexample
assumptions, and permits only the standard kernel axioms. The
[receipt](../../tools/fourcolor/classical/intrinsic-reduction-measurements.json)
separates fresh leaf replays, retained imports and costs. No colouring tables,
further certificate removals or whole-proof speedup are claimed.

## Earlier classical repair stages

The following sections retain their dated assembly counts and scopes.

The earlier [fan-degree assembly](MettapediaFourColor/FanDegreeComplete.lean)
retains **633 coverage entries / 529 original repair certificates / 32 rules**.
One [boundary-triangle contraction-repair law](MettapediaFourColor/BoundaryTriangleContractRepair.lean)
replaces 95 further original dependencies from the earlier 628-certificate
assembly. Exact native bridges preserve degrees, ordered boundaries and
selected contraction edges; four complete endpoint audits count the actual
remaining originals. The [receipt](../../tools/fourcolor/classical/skeleton-degree-assembly-measurements.json)
records those dependencies and the retained geometry work.

The [native degree-seven fan](MettapediaFourColor/ReferenceFanSevenExclusion.lean)
removes one further original certificate, R024. Four consecutive degree-five
neighbours supply the actual fan; the other three rim degrees have no upper
bound. Contracting one connected cluster gives a planar smaller map with
strict original-dart descent. Every complete smaller-map colouring repairs
through at most six actual exterior component exchanges, retaining one whole
field. The [complete audit](MettapediaFourColor/FanCompleteAudit.lean) checks
all four endpoints against the preserved 533-certificate skeleton assembly.
The [receipt](../../tools/fourcolor/classical/native-fan7-assembly-measurements.json)
also records the independent checker replay: all 1,677 sole-match R024
inputs close. This 532-certificate assembly is preserved.

The same [boundary-triangle operation](MettapediaFourColor/FanDegreeContractRepair.lean)
now transports four retained one-six fan repairs to the corresponding
pure-five fans at hub degrees seven through ten. Exact native maps,
reflected ordered boundaries and valid selected contractions preserve
one whole assignment. R024 already has its independent native proof;
the other three uses remove R324, R567 and R622, giving **529** retained
originals. The four upper bases R026, R327, R570 and R623 remain explicit.
The [complete audit](MettapediaFourColor/FanDegreeCompleteAudit.lean) and
[independent replay](../../tools/fourcolor/classical/fan-degree-contract-assembly-measurements.json)
record the exact three-root difference and all sole-match inputs closed.
This does not establish arbitrary degree monotonicity or an independent
higher-fan source strategy. Coverage is unchanged.

The new [conserved-block law](MettapediaFourColor/KempeConservedBlock.lean)
and [fixed-cap fibre](MettapediaFourColor/KempeConservedFiber.lean) retain
the joint information required by a possible higher-fan repair. If every
response conserves a boundary block's colour sum, no matching chord crosses
that block. Its internal palette choices and every restricted matching
response then lift with the complementary cap colours exactly fixed.
Conservation concerns the whole relation; a checked four-port counterexample
shows that a zero sum at one current word is insufficient.

The [source-cap interpretation](MettapediaFourColor/FanCapProjection.lean)
also proves that a complete fan contraction assignment, when its middle
gap vanishes, supplies a proper colouring of the same nine-vertex disk
with three adjacent degree-five interior vertices. The ordered observation
is exactly the first two and last four boundary edge colours. Two
[native spherical consumers](MettapediaFourColor/FanCapProjectionNative.lean)
have explicit complete sources whose fan boundaries cannot extend unchanged.
Their proper projected caps therefore do not assert a full repair.

The [replay and audit](../../tools/fourcolor/classical/fan-cap-projection-measurements.json)
separate these Lean laws from a finite terminal-language identity. At all
five one-six fans, hub degrees seven through eleven, the RSST terminal
bad set is exactly the zero-middle inflation of the same fourteen-orbit
six-edge core. An independent graph search checks every initial trace;
an independent chromogram calculation checks the core. The fixed-cap
middle games clear all fourteen directly colourable cap profiles in at
most three rounds, on rings three through seven. These are program checks.
The uniform terminal-kernel containment, especially forcing a persistent
fan obstruction to conserve a zero middle gap, remains unproved. No new
oracle or certificate removal is credited; the complete count remains 529.

The [uniform middle repair](MettapediaFourColor/FanMiddleRepair.lean)
now replaces the separate finite middle games with one theorem for every
middle length at least three. Start from its boundary cycle and one leaf;
repeat a four-neighbour insertion and finish with a three-neighbour cap.
Every insertion retains one original joint boundary predicate and one
complete colouring witness. One affine palette change aligns the entire
middle with the same proper cap triangle.

The [exact fan covers](MettapediaFourColor/FanMiddleNative.lean) reconstruct
all five one-six fan disks, hub degrees seven through eleven. Two
[spherical consumers](MettapediaFourColor/FanMiddleNativeConsumers.lean)
interpret their local disks and source caps in the supplied native graphs.
Exterior chords between boundary vertices remain exterior constraints;
the local disks are not asserted to be induced subgraphs. The
[41-root audit and replay](../../tools/fourcolor/classical/fan-middle-repair-measurements.json)
exclude original certificates and completed endpoints. No colouring table
is added. This proves middle repair and joint cap reconstruction, not the
missing conservation premise for every original fan obstruction. No new
oracle, strict native reduction or certificate removal is credited.

A small [existing-cap counterexample](MettapediaFourColor/ExistingCapObserverObstruction.lean)
checks why the final triangle argument cannot simply expose another old
vertex. On the same connected spherical tetrahedron, a triangular face
observation is Kempe-closed, but the four-port nonfacial cycle observation
is not. Every matching for one proper trace admits a response identifying
two vertices of the complete graph. The graph and all complete colouring
witnesses are retained; the missing premise is valid boundary geometry.
The [16-root audit](../../tools/fourcolor/classical/existing-cap-observer-measurements.json)
excludes originals and completed endpoints.

The separate [final-flip probe](../../tools/fourcolor/classical/fan-final-flip-probe.json)
checks the actual five native disk constructions. Each smaller source is a
minor with three interior vertices; repeated four-neighbour insertions
recover the preflip graph. The remaining diagonal flip uses the existing
six-petal. Closure-only repairs using the last three or four petals fail
in the abstract matching game, with 24 and 48 source-supported bad orbits.
Those local closed predicates are not asserted to be physical exterior
classes. A full joint fan repair remains open; the ledger stays 633/529/32.

A separate [physical fold theorem](MettapediaFourColor/FanPairedFoldObstruction.lean)
refutes a proposed one-step induction. A proper 14-vertex spherical map
expands to a 16-vertex fan occurrence, but neither choice of the prescribed
adjacent-pair exterior component admits extension. Six retained boundary
colours force the hub and successive petals, leaving no colour for the
remaining petal; the contradiction is independent of the inserted ear colour.
Another actual component repairs the same target in one switch. Lean checks
both spherical rotations, the exact vertex/edge operation, strict dart
descent, whole fields, both saturated components and the alternative history.
The [37-root audit and replay](../../tools/fourcolor/classical/fan-paired-fold-measurements.json)
use no original certificates or completed endpoints. The hosts have minimum
degree three; no minimal-counterexample host or trapped class is claimed.
This rules out the prescribed fold, not ambient fan repair or the
terminal-kernel conjecture. No new oracle or certificate removal is credited.

A [physical contraction-transport law](MettapediaFourColor/FacialContractTransport.lean)
now works along every simple path of actual degree-five vertices, at any
length. Cyclic stars supply a route for every complete one-hole field.
It either finishes or produces a complete assignment contracting the
selected incident edge at the endpoint. The same entire exterior follows
an actual Kempe history; a restricted component may become several exterior
components. The [16- and 18-vertex fan consumers](MettapediaFourColor/FacialContractTransportNative.lean)
have hub degrees seven and eight and different exterior caps. Their explicit
sources cannot reconstruct with that exterior fixed. The
[audit and replay](../../tools/fourcolor/classical/facial-contract-transport-measurements.json)
exclude original certificates and completed endpoints. Finishing the final
contraction and constructing a smaller planar map remain separate. This
source-transport result earns no new oracle or removal; the count stays 529.

A [shared tail repair](MettapediaFourColor/FanTailResetRepair.lean) now handles
one longer-fan branch at arbitrary width. A current component supplies a
planar barrier, so selected tail components can be switched without changing
the fixed prefix. One joint reconstruction colours every remaining petal.
When the tail boundary path is completely alternating, exactly one actual
switch suffices, independently of its length. Two supplied spherical
[consumers](MettapediaFourColor/FanTailResetNative.lean), with hub degrees
nine and eleven, retain complete fields through checked five-switch histories.
The [receipt](../../tools/fourcolor/classical/fan-tail-reset-measurements.json)
also replays the failed degree-seven shortcut. This branch supplies no new
configuration oracle: reaching a finishing branch from every higher-fan
source, its native smaller map and strict dart descent remain open.

A complementary [inner-hat phase](MettapediaFourColor/FanInnerHatRepair.lean)
handles a second arbitrary-width branch. One actual exterior component
through the nonfirst free ports isolates each inner hat at the boundary.
A shared phase changes precisely the colour-two inner hats to three,
then reconstructs every petal with the same complete final exterior.
The incoming field cannot extend directly when its first inner hat is two.
Two spherical [consumers](MettapediaFourColor/FanInnerHatNative.lean)
have hub degrees nine and eleven and remaining rim degrees 5, 5 and 7;
their physical phases use one and two elementary switches respectively.
The [audit and replay](../../tools/fourcolor/classical/fan-inner-hat-measurements.json)
exclude original certificates and the completed theorem. Supplying this
component from every source remains open; this branch earns no additional
certificate-removal credit.

The [facial strip constructor](MettapediaFourColor/FacialStripRouting.lean)
now supplies complete stars and two-ended hole routing at arbitrary length.
Each route uses at most one exchange per attachment and at most one more
actual component switch. [Two native consumers](MettapediaFourColor/FacialStripRoutingExamples.lean)
retain the same whole fields and actual geometry. Routing does not prove a
terminating finishing strategy or a new strict native reduction. The full
ambient strip repair and universal coverage by a few laws remain open.

## Earlier construction reports, through 26 October 2026

The following records retain their original counts. The current assembly
and pending strip-finishing step are stated above.

The [matched-wheel assembly](MettapediaFourColor/WheelComplete.lean) is an
unconditional complete proof with **628 original repair certificates**,
one fewer than the earlier 629-certificate assembly. It replaces R019's
original repair with Franklin's uniform even-wheel argument. The
[exact dependency audit](MettapediaFourColor/WheelCompleteAudit.lean)
checks the Four Colour, plane-drawing, source-construction and source-sweep
endpoints. All 633 coverage entries and 32 discharging rules remain.
The earlier assembly is preserved as a fallback.

The [branching milestone](MettapediaFourColor/TernaryClosureMilestone.lean)
constructs compatible whole colourings on an independently defined
ternary-tree class with arbitrarily many junctions. One six-hole mesh joins
three child disks; two reflected boundary modes make the constructor closed
under nesting. The [native history](MettapediaFourColor/TernaryNativeHistory.lean)
derives connected root fibres, exact quotients, planar original-dart carriers,
strict descent and retained observations uniformly in all child disks.
The next cap and collar guards are supplied by the quotient geometry.

Two [actual consumers](MettapediaFourColor/TernaryBranchingConsumers.lean)
have vertex histories `354 -> 53 -> 34` and `665 -> 85 -> 66 -> 34`.
The latter combines two junctions, four leaf shapes and a longer annulus.
The [loop law](MettapediaFourColor/OctahedralLoopComponents.lean) identifies
two actual maximal bichromatic components, each containing a twenty-cycle
and four free cap vertices. Compatible whole-component switches give exactly
the field used by reconstruction; independently switching one endpoint fails.
The separate [physical replay](../../tools/fourcolor/classical/audit_branching_loop.py)
shows that sewing two entire boundary circles introduces a handle, and
checks a spherical repair. This topology test is program evidence.

The [audit](MettapediaFourColor/BranchingClosureAudit.lean) separates geometry
from colouring and excludes reference minimality, the complete theorem and
original configuration certificates from the new constructive roots. The
[receipt](../../tools/fourcolor/classical/branching-closure-measurements.json)
records all finite bases, sixteen-column interfaces and fresh replay costs.
There is no per-junction colouring table. These are selected-field
constructions and native histories on the stated class; global supply by
this grammar is open. No further classical dependency removal is credited.

The matched-wheel family has an even hub degree at least six. Its neighbours have
degrees five in disjoint adjacent pairs and six elsewhere. Native
minimal-counterexample geometry supplies its complete boundary, a planar
smaller map and strict descent. One whole smaller colouring reconstructs
the original graph, preserving the entire exterior. The same argument
serves degree-six and degree-eight consumers; no circumference bound or
new colouring table is used. A theorem supplying these families in every
relevant map remains open. The
[measurement](../../tools/fourcolor/classical/matched-wheel-assembly-measurements.json)
separates this proved replacement from the retained recognition and base
work; it claims no whole-proof speedup.

The [geometric supply theorem](MettapediaFourColor/SphericalSixStarSupply.lean)
now derives a usable all-six star in every connected simple spherical
triangulation with degrees five or six and more than **72 vertices**.
Euler and the actual dart partitions give exactly twelve degree-five
vertices. Each covers at most six vertices together with its neighbours;
above 72, some degree-six vertex has only degree-six neighbours.

The [native consumer](MettapediaFourColor/ReferenceSixStarSupply.lean)
transports these same counted vertices to the empty-pair wheel law.
Consequently a reference minimal counterexample in this degree-five/six
subclass has at most **72 dual vertices**. Full planar minimality supplies
the smaller colouring; the contracted graph need not remain in the
subclass. The finite residual is neither enumerated nor coloured here,
and vertices of degree seven or more remain outside this constant bound.
The [receipt](../../tools/fourcolor/classical/six-star-supply-measurements.json)
records the proof and dependency audit. The ledger stays **633 / 628 / 32**.

The [curvature-sensitive extension](MettapediaFourColor/CurvatureSixStarSupply.lean)
allows every degree at least five, with no maximum-degree bound. Let `h`
count vertices of degree at least seven and let `Q` be their total
`degree - 6`. Euler gives exactly `12 + Q` degree-five vertices. The same
closed-neighbourhood budget is exactly `72 + 7*(Q+h)`, at most `72 + 14*Q`.
Above either threshold there is an actual all-six star.

The [native consumer](MettapediaFourColor/ReferenceCurvatureLocalization.lean)
therefore proves that every reference minimal counterexample has
`dual_vertex_count ≤ 72 + 7*(Q+h) ≤ 72 + 14*Q`. Minimum degree five is
derived from native minimality. Zero negative curvature recovers 72;
exactly one degree-seven vertex and otherwise degrees five or six give
86. Both natural and signed versions of `dual_vertex_count - 72 ≤ 14*Q`
are proved. This localizes the remaining size to negative curvature; it
does not exclude the high-curvature cases or colour the small residual.
No preservation of `Q` under contraction is assumed. The
[receipt](../../tools/fourcolor/classical/curvature-localization-measurements.json)
records the independent audit and unchanged **633 / 628 / 32** baseline.

The [conditional adjacent-pentagon theorem](MettapediaFourColor/P2Replay62Complete.lean)
proves `P2Law → FourColorTheorem`. Here `P2Law` is the explicit, unproved
claim that a minimal counterexample has no adjacent pentagonal faces.
All seven original arity presentations are freshly kernel-checked against
the changed solver, including 35,412 member checks. Its logical dependency
closure uses exactly 62 individual classical repair certificates. The
checker has 62 configuration-quiz inputs and seven arity-indexed P2 inputs;
the 633-entry source catalogue and its original decoding equality remain
imported. The seven case trees and 32 discharging rules remain.

The [receipt](../../tools/fourcolor/classical/p2-replay62-measurements.json)
separates 26,209 new Lean source bytes from 84,000,704 compiled proof bytes
and 6,414.819 summed fresh frontend seconds. Prepared upstream artifacts
are excluded from that timing, and independent groups ran concurrently.
Of 226 imported individual certificate bodies, 164 are unused by this
endpoint. No checking-cost or unconditional saving is claimed. The
earlier unconditional complete assembly remains separate, with 629 original
certificate dependencies and 619 shared charge checks; those shared
presentation improvements have not been transported into the 62-input
endpoint. Run the ordered replay targets in the receipt before
`lake build kernelP2Replay62Complete`.

The earlier [structural question law](MettapediaFourColor/P2ConditionalQuestion.lean)
handles 515 of the reference's 633 quizzes by one induction over arbitrary
question syntax. Its separate conditional assembly uses 118 individual
certificates and the unchanged recognition tree. It remains available via
`lake build kernelP2Conditional`.

The [pipeline probe](../../tools/fourcolor/classical/p2_pipeline_probe.py)
checks the retained set: 60 configurations for hubs 7–11,
and two additional configurations for hubs 5–6. These are program checks
of the original presentation's Boolean obligations, with separate small
kernel controls, distinct from the complete kernel replay above. Run
`lake build p2PipelineProbe`. The stronger classwise six-port L0 repair
law remains open; its general geometric recognition bridge is proved below.

The [bounded proof-term replay](MettapediaFourColor/P2ReplayPrototype.lean)
checks one degree-six member and one complete degree-seven presentation
step against that exact 62-entry solver. Fifteen dependent declarations are
checked again by the kernel; a negative control rejects the insufficient
64-entry proposal. Run `lake build kernelP2ReplayPrototype`. The complete
seven-presentation replay now has its own audited endpoint above; the prototype's
cost is exposed in the
[receipt](../../tools/fourcolor/classical/p2-replay-prototype-measurements.json).

The [reference-map realization](MettapediaFourColor/ReferenceRotationMinimal.lean)
uses the original darts and their actual node and edge orbits. It preserves
all three map permutations and every facial length. For a reference minimal
counterexample it derives the spherical cubic class, endpoint simplicity,
at least 20 vertices and cyclic-five edge connectivity. Every strictly
smaller admitted cubic map receives an actual Tait colouring from the
reference's own dart-count minimality. This bridge uses no configuration
certificate or complete Four Colour theorem; its
[receipt](../../tools/fourcolor/classical/p2-reference-rotation-measurements.json)
records sixteen audited roots. Run `lake build kernelReferenceRotation`.
The [actual P2 exterior](MettapediaFourColor/ReferenceP2Exterior.lean)
recognizes every adjacent pentagon pair, supplies the strict smaller
colouring and retains both full pieces and their common six-port equation.
A hypothetical reference counterexample supplies the existing least-area
witness and essential escaping exchange without an extra geometric or
successful-choice hypothesis. Proving that this exchange finishes or gives
a smaller genuine witness remains open; P2 is not proved.

The [structural supplier](MettapediaFourColor/ReferenceP2Structural.lean)
also derives Birkhoff's full internal-six condition on the original source
and its exact eight-vertex sewing. Exactly the 62 retained repairs exclude
their quizzes everywhere, including reflected readings. Its geometric
subproofs use no original configuration certificate. Run
`lake build kernelReferenceP2Structural`; the
[receipt](../../tools/fourcolor/classical/p2-structural-measurements.json)
records the separate audits and the actual sewing consumer.

One uniform cut argument is now available: removing an induced leaf from
a cyclic six-edge shore makes a five-edge cut and preserves its cycle.
If the complement has at least seven vertices, Birkhoff's theorem forces
the original shore to be a five-cycle with the leaf attached. This is
consumed on the actual reference sewing. An escaping exchange has not
been shown to supply that six-edge shore or leaf.
An [explicit program countermodel](../../tools/fourcolor/classical/p2-hexagon-free-junction-input.json)
has minimum face size five, internal-six geometry and no retained
configuration, yet an actual escaping Kempe junction has a twelve-edge
boundary and no induced leaf. It has a proper colouring and no asserted
least-obstruction or trapped-class property. Thus those structural inputs
alone do not supply the small cut; progress from whole-class minimality
remains the missing step.

The bounded [joint-state probe](../../tools/fourcolor/classical/check_p2_joint_cube.py)
has a 108-state abstract blocking system with coherent switches for all
three colour pairs, commuting component switches within each pair and
palette symmetry. It includes all 42 path words which do not directly
extend, but no rim or finishing word. It has no proved physical planar
realization. This rules out deriving repair from those boundary laws alone;
it refutes neither P2 nor a geometry-sensitive proof.

The [universal transfer cap](MettapediaFourColor/ChargeCapFive.lean) now
supplies every five-unit single-edge bound in the degree-eleven presentation.
This reuses the reference's existing theorem: incoming charge is at most
five and outgoing charge is nonnegative. All 54 hubcaps retain their parts,
case splits and weighted covers. Recursive member checks fall from 509 to
234, with no new inclusion tests or configuration certificates. The three
complete endpoints consume the shared cap. Fresh presentation replay takes
121.59 seconds before and 86.84 after; compiled artifacts fall from 2,267,200
to 2,001,040 bytes. These are presentation costs, not a full reference-proof
benchmark. The [receipt](../../tools/fourcolor/classical/charge-cap-measurements.json)
separates these results from native L0 selection, which remains open.
The total shared charge-check saving is now 619.

The [shared degree-seven run law](MettapediaFourColor/Sector7Run.lean)
now supplies the fourth-spoke charge bound for the cyclic pattern
`5,5,5,>=7,>=7,6,6`, with every intervening hat unrestricted in the
classical discharging domain. Part refinement transports the same law to
the original region and eight leaves in two sibling branches. All three
complete endpoints consume it. Eight additional recursive member checks
are absent; that step brought the shared charge-check saving to 344. Nine new
part-inclusion checks and the arity/cover side conditions remain.
The [measurement receipt](../../tools/fourcolor/classical/sector7-run-measurements.json)
records mixed costs: the same nine local charge conclusions take 3.8 to
2.4 seconds in three paired controls, with a larger compiled artifact.
Fresh endpoint replay also grows because of the added integration. No
whole-replay speedup or artifact-size saving is claimed. Catalogue counts
remain 633 configurations and 629 original certificate dependencies.

## Joint boundary geometry and actual retained colourings

[FacialArcSeparation](MettapediaFourColor/FacialArcSeparation.lean) and
[FacialComponentBoundary](MettapediaFourColor/FacialComponentBoundary.lean)
prove noncrossing for actual Kempe components around an arbitrary-width
spherical collar, including the joint constraint for complementary pairs.
The [D0099 collar](MettapediaFourColor/StripBoundaryCollar.lean) supplies this
geometry for every colouring of an actual source-preserving exterior.

[StripSpineActual](MettapediaFourColor/StripSpineActual.lean) lifts exterior
histories to any compatible five-vertex endpoint on the actual induced
three-hole map. Its [component-choice consumer](MettapediaFourColor/StripBoundaryOperations.lean)
supplies both endpoints and the common punctured-source witness for every
exterior input and shared whole-component choice. The
[24-root audit](MettapediaFourColor/StripBoundaryAudit.lean) excludes complete
Four Colour endpoints and bulk repair data. See the
[measurement receipt](../../tools/fourcolor/near-linear/component-boundary-measurements.json).

The independently replayed nine-layer boundary game remains program evidence.
Formal useful-choice selection, full restoration, internal family variation
and independently proved occurrence supply remain open. No catalogue count
or certificate dependency is removed.

## Hole triangulation supplies the retained joint witness

[StripTriangleInput](MettapediaFourColor/StripTriangleInput.lean) proves that
any colouring of a graph receiving the source with seven interior vertices
retained supplies one common boundary and interior witness. Earlier joint relations are
therefore nonempty for this induction input.

[StripHoleSurgeryExample](MettapediaFourColor/StripHoleSurgeryExample.lean)
checks a literal operation: delete the final degree-five source vertex and
triangulate its hole with two diagonals. The connected planar triangulation
has 38 vertices and 216 darts, compared with 39 vertices and 222 darts before
surgery. Prescribed core cyclic orders and old facial steps away from the
removed vertex are retained. Every smaller-map colouring supplies the
retained joint witness; successful final closure remains a further obligation.

One genuine induction input is repaired by three switches of actual current
components, followed by joint source reconstruction. The independent program
exhausts every two-query component-union repair on this input, including
compatible intermediate internal reselection, and finds none. That negative
result is a program check. The positive geometry, induction input and
three-switch history are kernel checked. This establishes neither a uniform
three-query bound nor a repair selector for arbitrary induction colourings.

The 22-root audit excludes the complete Four Colour theorem and bulk repair
tables. One literal history uses three compact connected-component
certificates; no strategy table is added. A varying internal family and
independent geometric supply remain open. The current ledger is
633 configurations / 629 original certificates / 619 shared charge checks.

```sh
lake build MettapediaFourColor.StripHoleInputAudit
```

The [receipt](../../tools/fourcolor/near-linear/strip-hole-input-measurements.json)
records the literal operation, audit and independent policy replay.

The [adjacent-cap splicing law](MettapediaFourColor/KempeCupSplice.lean)
preserves noncrossing at every boundary width and retains the erased
original edge's component choice. A parity argument proves that any
guarded sequence of cap closings cannot manufacture the corner pair to
its right. [Reverse lifting](MettapediaFourColor/KempeCupLift.lean) preserves
coherent choices through any finite cap history. The
[source selector](MettapediaFourColor/AdjacentCapSelection.lean) derives the
active matching and side or corner exit from the accepted original exterior
for each of three D0099 base forms. Both exits retain that exterior
chromogram and reconstruct all nineteen source vertices with two explicit
core-colouring formulas. The hidden cap choices remain correlated.

Two further [shared cap laws](MettapediaFourColor/StripCrossCapRepair.lean)
now repair six related original inputs. The
[pinched-cap law](MettapediaFourColor/StripPinchedRepair.lean) uses the same
two component anchors for every boundary satisfying its explicit guard;
the cross-cap law composes it with existing symbolic repairs. The
[graph consumer](MettapediaFourColor/StripCapReconstruction.lean) reconstructs
compatible source and exterior colourings agreeing at all eleven ports.
Planar disk geometry supplies the required Kempe closure.

Nine of the fifteen displayed inputs are repaired. Six residual inputs,
the smaller replacement's colouring contract, ambient strict reduction and
geometric supply remain open. These laws remove no coverage entry or
classical certificate dependency.

Replay `lake build kernelCapCupRouting`; the
[receipt](../../tools/fourcolor/near-linear/cap-lift-selection-measurements.json)
records the thirty-two-root dependency audit, compact proof sources and
measured replay cost. No new table of colouring witnesses is used.
Replay `lake build kernelPinchedStrip` for the new laws and graph consumers;
their [receipt](../../tools/fourcolor/near-linear/variable-cap-repair-measurements.json)
records the fourteen-root audit and retained finite colour-and-partner
checks. The compact proof sources add no matching or full-colouring table;
their measured replay cost is not credited as a kernel saving.

The [constructive sector recognizer](MettapediaFourColor/SevenPairSectorRecognition.lean)
now builds the shared seven-pair chart from one actual directed edge.
Twenty-two triangle attachments and a uniform degree-closing law construct
all 31 facial correspondences. Its caller supplies a finite degree test on
the generated vertices; distant labels may coincide. The actual-pair
consumer then obtains the existing further-seven conclusion.

The [closing law](MettapediaFourColor/FacialChainClosure.lean) works at
arbitrary degree and supplies all eight remaining sector seams. Proving
that the relevant surviving branches pass the degree test, or supply a
certified alternative reduction, remains open. Replay
`lake build kernelSevenPairRecognition`; the
[receipt](../../tools/fourcolor/near-linear/seven-pair-recognition-measurements.json)
records unchanged catalogue counts and the retained source-rule checks.

The [shared seven-pair sector](MettapediaFourColor/SevenPairSector.lean)
now gives a geometric continuation from a specified facial degree profile.
Fifteen fixed degrees and the same signed high-edge transfer imply that a
flat second centre has a degree-at-least-seven vertex at one of three
specified outer positions. In the actual minimal map that vertex differs
from both selected centres and lies within radius two of the second.
The original radius-five degree bound makes it exactly seven. Six further
chart degrees remain unrestricted, and distant vertex labels may coincide.

The argument forces eleven incoming net units against an initial deficit
of ten when all three outer positions are low. It uses checked source-rule
paths, rather than a colouring catalogue certificate. Classification into
this profile, the remaining pair/path/triangle branches and universal
coverage remain open. No catalogue entry or classical certificate is
removed. Replay `lake build kernelSevenPairSectorData`, then
`lake build kernelSevenPairSector`; see the
[receipt](../../tools/fourcolor/near-linear/seven-pair-sector-measurements.json).

The [complete wheel repair](MettapediaFourColor/WheelFamilyChecked.lean)
now supplies the previously open D3009 contract. All 66,430 repair states
and all 531,441 input indices have passed kernel checks. One shared
boundary-collapse law transports that repair to all six ordered placements
of a second degree-five rim vertex, with no target repair tables.
Actual embedded occurrences, strict two-vertex descent and compatible
colouring reconstruction are connected in the same consumer. Its two GSLT
sector witnesses retain a common centre and both seam colours.

The [audit](MettapediaFourColor/WheelFamilyAudit.lean) checks every finite
shard and excludes the complete Four Colour theorem from these dependencies.
The actual shared-fan consumer now supplies an adjacent flat-seven pair
without an assumed wheel repair. Joint pair/path/triangle closing laws and
universal fan supply remain open. The classical assembly still uses 633
coverage entries and 629 original configuration certificates.
See the [full receipt](../../tools/fourcolor/near-linear/wheel-family-measurements.json).
Replay the finite stages in order:

```sh
lake build kernelWheelRepairPilot
lake build kernelWheelRepairCheckCommon
lake build kernelWheelRepairRecords kernelWheelRepairInputs
lake build kernelWheelFamilyChecked
```

The finite replay checks a source base; the six target repairs come from
the shared theorem. This is a completed local family, not universal coverage.

The [four-triangle core theorem](MettapediaFourColor/FourTriangleCore.lean)
now handles both the D0051 fan and D0052 tripod with one facial-interval
argument. Their exact source stars retain all shared vertices. Proper
rotation intervals exclude collisions; facial triangles exclude extra core
edges. The [actual-map consumer](MettapediaFourColor/FourTriangleRecognition.lean)
supplies these geometric laws from vertex minimality. The
[complete source bridge](MettapediaFourColor/FourTriangleConstruction.lean)
now identifies the ten-port patches with classical configurations 33 and 37,
retaining their distinct orientation conventions. Their existing rank
certificates cover all proper inputs; a
[shared theorem](MettapediaFourColor/FullRankRepair.lean) supplies repair
without using either original contract check. The
[actual consumer](MettapediaFourColor/FourTriangleRepairGeometry.lean)
uses a valid singleton contract, strict two-vertex descent and joint exterior
repair to reconstruct a colouring from either complete occurrence.
The [common boundary theorem](MettapediaFourColor/FacialBoundaryScheme.lean)
now supplies complete positive-orientation boundaries from the four inner
faces and six degrees. It also replaces the geometry behind both earlier
three-triangle chain layouts. Each exterior port has one owner; a triangular
seam identifies its other reading, preserving one joint boundary map.
The [complete consumer](MettapediaFourColor/FourTriangleCompletedOccurrence.lean)
connects these core data to actual strict reconstruction for both layouts,
without an assumed boundary occurrence. A degree-preserving reflection of
D0052 aligns its complete source with the reversed classical presentation.
All ports are transported together. Universal geometric supply remains open;
no certificate or catalogue entry is removed.
The target comes from a replayed spherical example with adjacent flat
sevens: none of the tested diamond, chain or one/two-five wheel cores lies
within radius three of either centre, while D0052 lies within radius two.
Only the two centres are required to be flat in this experiment; it does
not refute the stronger shared-fan coverage target.
Replay `lake build kernelFourTriangleCore`; see the
[receipt](../../tools/fourcolor/near-linear/four-triangle-measurements.json).
The full bridges and actual consumers replay with
`lake build kernelFourTriangleRepair kernelFourTriangleGeometry`; see their
[separate receipt](../../tools/fourcolor/near-linear/four-triangle-repair-measurements.json).
Replay the shared boundary completion and both consumers with
`lake build kernelFacialBoundary`, followed by the migrated chain consumers
`lake build kernelChainRecognition` and `lake build kernelExtendedChain`.
The [completion audit](MettapediaFourColor/FacialBoundaryAudit.lean) excludes
rank certificates from the geometric roots and checks the retained repair
dependencies separately; see the
[completion receipt](../../tools/fourcolor/near-linear/facial-boundary-measurements.json).

The [shared-fan closing law](MettapediaFourColor/RuleFanTripodSupply.lean)
now supplies the tripod directly. In the six-star
`[receiver, 5, 5, a, b, 5]`, let `t` be the outer tip across `a–b`.
If `(degree a, degree b)` is `(7,6)` or `(6,7)` and `degree t = 5`,
the same four actual faces complete D0052. The existing consumer reconstructs
a colouring through strict descent, so this combination cannot occur in
the minimal counterexample. If the seven has a unique high neighbour `q`,
the remaining seam constraint is `degree t = 6` or `t = q`.
The same tip stays within radius three of the original receiver.
This is a necessary constraint in the joint classification, not its completion.
Replay `lake build kernelRuleFanTripod`; the
[receipt](../../tools/fourcolor/near-linear/rule-fan-tripod-measurements.json)
records the ten-root audit and retained classical repair dependencies.
An independent [spherical replay](../../tools/fourcolor/near-linear/rule-fan-tripod-audit.json)
exhibits both degree placements, without claiming flatness of their neighbourhoods.

The [joint charge-rule law](MettapediaFourColor/JointTripodRuleSupply.lean)
now recognizes the tripod from three actual rule readings. Rules `002_1`
and `003_1` share a six-to-seven dart; rule `002_2` uses the adjacent dart
selected by the same rotation. When its sender also has degree six,
their combined observations supply all four faces and all six core degrees.
Complete boundary construction and strict colouring reconstruction follow.
Consequently their three unit transfers contribute at most two in an actual
minimal counterexample. This bound retains the common intermediate vertex;
independent maxima would permit all three.
Replay `lake build kernelJointTripodRules`; see the
[receipt](../../tools/fourcolor/near-linear/joint-tripod-rules-measurements.json).
The geometric example constructs a full ten-port occurrence from these
same readings. A separate [finite replay](../../tools/fourcolor/near-linear/joint-tripod-rules-audit.json)
finds the three matches in a spherical example where the shared fan sender
and both retained seven-centres are flat. Its original receiver has charge
`+3`, so it does not satisfy the full flat-neighbourhood hypothesis.
The new joint constraint is available to the remaining classification;
universal supply and catalogue compression remain open.

The [second side of the shared fan](MettapediaFourColor/SecondFanResidual.lean)
now has an exact geometric classification. At a flat degree-seven second
free centre, either a new high neighbour occurs within radius three, or
there are precisely one or two degree-five neighbours. The original marked
five is retained. In the two-five branch, all other neighbours have degree
six, exactly one outer tip has degree five, and no extra source-rule match
contributes. The single-five branch consumes the same explicit D3009 repair
contract below. `lake build kernelSecondFan` checks the classification and
its six-root audit; see the
[receipt](../../tools/fourcolor/near-linear/second-fan-measurements.json).
The [two-five family](MettapediaFourColor/TwoFiveWheelRepair.lean) now consumes
that same source repair through one boundary-triangle collapse. All six
placements of the second five have checked complete adjacency, cyclic
stars, prescribed degrees and ordered ports. No per-position repair table
is added. Actual colourings are equivalent to joint cyclic choices, and
`TwoFiveWheelColouring.repaired_sectors` produces two compatible GSLT
sector witnesses for the same exterior. `WheelFamilyChecked` supplies the
full D3009 premise from the complete finite certificate. Actual occurrence
is supplied by the shared
[boundary-completion theorem](MettapediaFourColor/WheelBoundaryCompletion.lean).
`TwoFiveWheelOccurrence.supplied` selects the second-five position from the
actual neighbour orbit and constructs twenty distinct vertices, twelve
ordered ports, all source edges and full core rotations within radius two.
The original D3009 occurrence now uses the same geometric proof.
`SecondFanWheelOccurrence.alternatives` consumes this on the actual flat
second centre, retaining its marked last five and exact charge observations.
No full repair is needed for this geometric classification.
The [six source programs](MettapediaFourColor/TwoFiveWheelConstruction.lean)
now preserve all ninety darts, source cyclic orders and boundary traces.
One [disk proof](MettapediaFourColor/TwoFiveWheelPreembedding.lean) and
[reconstruction theorem](MettapediaFourColor/TwoFiveWheelRepairGeometry.lean)
cover all six positions. A valid centre-to-marked-five singleton contract
uses strict two-vertex descent in the actual ambient map; the same source
repair reconstructs its colouring. `second_high_neighbor` excludes both
wheel alternatives of the second-fan classifier, conditional on that one
full D3009 repair. No separate target repair certificate is introduced.
Replay `lake build kernelTwoFiveConstruction`, then
`lake build kernelTwoFiveEmbedding`; see the
[reconstruction receipt](../../tools/fourcolor/near-linear/two-five-embedding-measurements.json).
The [seven-centre bridge](MettapediaFourColor/RuleFanSevenCluster.lean)
combines both wheel repairs with the existing diamond and chain reductions.
On the flat degree-at-most-seven domain, the surviving shared fan supplies
an actual adjacent pair of sevens. The same first centre then has a unique
high neighbour, an induced three-centre path, or a facial seven-triangle.
Their complete radius-two views stay within radius five of the original
receiver. Joint closing laws remain explicit in `occurs_of_joint_laws`;
this does not certify the paper's pair/path/triangle classifications.
Replay `lake build kernelRuleFanSevenCluster`; see the
[joint-view receipt](../../tools/fourcolor/near-linear/rule-fan-seven-cluster-measurements.json).
Replay `lake build kernelWheelBoundaryCompletion`; see the
[geometric receipt](../../tools/fourcolor/near-linear/wheel-boundary-completion-measurements.json).
Replay `lake build kernelTwoFiveWheel`; see the
[receipt](../../tools/fourcolor/near-linear/two-five-wheel-measurements.json).
The earlier [three finite experiments](../../tools/fourcolor/near-linear/two-five-wheel-probe.json)
remain discovery evidence rather than premises of this transfer.

The [wheel occurrence](MettapediaFourColor/ActualWheelOccurrence.lean) now
constructs the complete D3009 source from its degree profile in the actual
minimal facial dual: one seven-valent centre, one five-valent neighbour and
six six-valent neighbours. All 21 vertices are distinct, all source edges
and core cyclic stars are preserved, and the thirteen ordered boundary
ports lie within radius two. Shared outer corners are identified before
constructing the joint map. Triangle and four-cycle laws exclude collisions.
The [general wheel law](MettapediaFourColor/WheelNeighborhood.lean) works at
arbitrary degree. `lake build kernelWheelNeighborhood` replays the construction,
its exact-budget consumer and the sixteen-root dependency audit. See the
[receipt](../../tools/fourcolor/near-linear/wheel-occurrence-measurements.json).
[D3009Preembedding](MettapediaFourColor/D3009Preembedding.lean) now turns this
occurrence into an injective disk. The
[reconstruction consumer](MettapediaFourColor/D3009RepairGeometry.lean) chooses
a valid interior contract and reconstructs the actual ambient colouring,
conditional on a full thirteen-port repair law. Vertex minimality supplies
its initial colouring through the established strict two-vertex reduction.
That full repair law is now supplied by `WheelFamilyChecked.source_repair`;
counts stay at 633 coverage entries /629 original certificates. Replay
`lake build kernelWheelEmbedding`; see the
[geometry receipt](../../tools/fourcolor/near-linear/wheel-embedding-measurements.json).

The [guarded local rule law](MettapediaFourColor/LocalCyclicRules.lean)
now extends that accounting to high receivers that have high neighbours.
Each outer-tip contribution retains both adjacent low-degree guards.
The [exact formula](MettapediaFourColor/PuncturedCyclicCharge.lean) separates
the low-neighbour budget from the signed high-edge boundary; it does not
choose incoming and outgoing transfers independently. Applied to the
[retained flat-seven pair](MettapediaFourColor/PuncturedPairCharge.lean),
the first budget plus its one high-edge transfer equals ten. If that edge
is the only high edge at both ends, the shared transfer cancels and the
two low budgets sum to twenty. Further high neighbours stay in the boundary.
The same local source law constructs the tripod rule matches directly
from a consecutive `5–6–6–5` neighbour segment at a seven: its outer tip
between the two sixes cannot have degree five in a minimal counterexample.
The full flat-pair classification remains open. See the
[receipt](../../tools/fourcolor/near-linear/punctured-charge-measurements.json).
Replay `lake build kernelExactCyclicCharge` first, checking the shared local
law and the earlier consumers, then `lake build kernelPuncturedCharge`.
The two finite Lean examples retain their executable rule sums symbolically;
their numerical charges are separate program checks.

The [exact cyclic charge law](MettapediaFourColor/ExactCyclicCharge.lean)
now accounts for every transfer at a receiver of degree `d >= 7` with only
five- and six-valent neighbours:
`finalCharge = 10(6-d) + 4k + 2m + E`. The extra term counts actual matches
of eight oriented source rules. In the single-five flat-seven residual,
two rule types are impossible and there are precisely two budgets:
`(m,E) = (2,2)` or `(3,0)`. The
[actual-map consumer](MettapediaFourColor/ExactFanResidual.lean) retains
these observations and the preceding reduction exclusion. The wheel occurrence
above supplies their common geometric source;
its colouring repair is supplied by `WheelFamilyChecked.source_repair`.
`lake build kernelExactCyclicCharge` replays the identity, consumer, finite
exact-charge examples and audit. The
[receipt](../../tools/fourcolor/near-linear/exact-charge-measurements.json)
records two jointly flat program examples and the common `D3009` wheel
source. The complete repair is now kernel certified above; catalogue counts
are unchanged.

The latest local reduction bridge is
[ExtraChargeReduction](MettapediaFourColor/ExtraChargeReduction.lean).
An exact `004_1` source-rule occurrence and a retained degree-five companion
close one missing triangle. The outer degree then selects the existing
mixed-diamond or eight-port-chain repair. Its actual-map consumer rules out
this extra charge in the single-five residual below. Other extra inflows
remain open. `lake build kernelExtraCharge` replays both finite branches,
their complete source readings, the reduction consumer and its dependency
audit. The [receipt](../../tools/fourcolor/near-linear/extra-charge-measurements.json)
retains the existing configuration-7 certificate and unchanged catalogue counts.

The preceding local coverage step is the
[uniform cyclic charge law](MettapediaFourColor/CyclicCharge.lean): at a
receiver of degree `d >= 7` with only degree-five/six neighbours, the final
charge is at least `10(6-d) + 4k + 2m`. Here `k` counts degree-five
neighbours and `m` counts wedges with a degree-five outer tip. Its
[actual-map consumer](MettapediaFourColor/CyclicFanContinuation.lean)
shows that a flat seven in the shared source-rule fan either has a third
high centre or has exactly the retained shared five and six other
degree-six neighbours. This includes the second-free degree-six branch.
`lake build kernelCyclicCharge` replays the general law, geometric consumer,
finite examples at degrees seven and eight, and dependency audit. The
[receipt](../../tools/fourcolor/near-linear/cyclic-charge-measurements.json)
separates this classification progress from unchanged catalogue counts.

The preceding
[shared fan charge law](MettapediaFourColor/RuleFanCharge.lean) and its
[actual third-centre consumer](MettapediaFourColor/ActualRuleFanCharge.lean)
close the second-free degree-five branch.
A flat degree-seven continuation has an alternative to returning through
the same six-valent fan: a twelve-unit incoming bound forces an adjacent
high centre, and minimal-map faciality excludes the original receiver. The
precise degree guards and remaining branches are recorded in the
[receipt](../../tools/fourcolor/near-linear/rule-fan-charge-measurements.json).
With the preceding artifacts prepared, `lake build kernelRuleFanCharge`
replays the general theorem, actual consumer, finite positive-charge example
and dependency audit. This adds no catalogue or certificate-count saving.

For the connection to Goertzel and Fable's original plan, the reusable results,
and the remaining compression work, see the
[compositional proof-plan guide](../../papers/benxiv/fourcolor-compositional/README.md).

This package combines [Chris Emery's Lean port](https://github.com/corun1024/4ct)
with MeTTapedia's GSLT colouring-witness semantics. It reuses the classical
mathematics of Robertson, Sanders, Seymour and Thomas, following Gonthier and
Werner's formalization. The dependency is pinned to
`3db71e0a786a1f19be04c5266fe3d06fed216885`; `LICENSE` retains its MIT notice and
upstream attribution.

The [near-linear catalogue bridge](MettapediaFourColor/NearLinearDiamondRepair.lean)
reuses this mathematics for `D0000` and `D0001` from the
[2026 catalogue](https://github.com/near-linear-4ct/reducible-configurations).
The two source files and their MIT notice are pinned in
[`tools/fourcolor/near-linear`](../../tools/fourcolor/near-linear).
Kernel checks establish the decoding, complete graph isomorphisms, every
cyclic neighbour list, prescribed internal degrees and ordered rings.
The source-to-source boundary insertion commutes with the reference insertion.
Both entries inherit the existing profile and split repair against every
Kempe-closed exterior relation; an actual repaired colouring of the second
entry also retains its GSLT insertion history.
The 23-root audit excludes every original configuration certificate and
complete Four Colour endpoint. The finite shared profile remains.
Replay with `lake build MettapediaFourColor.NearLinearDiamondAudit`; source
fidelity is checked by `python3 ../../tools/fourcolor/near-linear/audit_diamond_sources.py`.
This is exact reuse for already-covered configurations. It removes no further
dependency from the 633-entry assembly and does not verify the newer coverage
or simultaneous-repair algorithm. The
[receipt](../../tools/fourcolor/near-linear/diamond-measurements.json)
records these boundaries explicitly.

`TwoDiamondConfigurations` gives exact graph, ring and joint-boundary
semantics for configurations 3 and 6. `TwoDiamondCompositionGSLT` reconstructs
both diamonds with one shared tip colour, then interprets the reference map.
`TwoDiamondSplitRepair` transfers configuration 6's existing nine-port repair
to configuration 3 through an actual embedded boundary insertion.
`TwoDiamondAudit` checks the witness and repair dependencies; `CompleteAudit`
excludes the original certificates for configurations 1, 2, 3 and 4.
The assembly retains 629 original certificates and all 633 coverage entries.

`TwoDiamondTangle` and `TwoDiamondIntrinsic` realize configuration 3 as an
actual twenty-vertex cubic open disk, preserving the reference rotations,
internal edges and joint colouring witnesses. `TwoDiamondCycleReplacement`
replaces it by an eight-cycle in any fixed exterior, preserving the spherical
cubic connected bridgeless map class and removing twelve whole-map vertices.
The earlier colouring implication made exterior Kempe closure explicit.
`TwoDiamondHubColoring.reconstruct` now removes that extra hypothesis: a supplied
colouring of the smaller cycle map always reconstructs an original colouring.
It permits disconnected exteriors and may recolour them. The repair still
uses configuration 6's retained base certificate. Recognition of the disk in
an arbitrary source and geometric coverage remain separate obligations.

`TwoDiamondOccurrenceReduction` now transports this reduction to an actual
source graph supplied with an exact vertex-shore occurrence. The reusable
`OpenTangleVertexOccurrence` adapter constructs the complementary exterior,
preserves source vertices, rotations and edge pairs, and transports every
assembled colouring pointwise back to the source. The smaller map has twelve
fewer vertices, and every supplied smaller colouring reconstructs. Such an
occurrence therefore excludes a source from the vertex-minimal counterexample
class. No exterior-connectivity or extra normal-form premise is needed.
Deriving the occurrence from a face pattern, finding one and proving global
coverage remain separate. Replay the twelve-root dependency and axiom audit
with `lake build MettapediaFourColor.TwoDiamondOccurrenceAudit`.

`TwoDiamondBoundaryHub` replaces the disk by one ordered eight-valent hub
for reference Kempe semantics. Equal face returns preserve literal exterior
cofaciality; the spherical source gives a planar plain quasicubic reference
map. This hub is an observation device, not the smaller cubic induction map.
The cycle's supplied face colouring transports into the hub. Every repaired
hub colouring reads back to a proper physical exterior colouring with exactly
the same ordered boundary word, including the closing seam.
`OpenTangleKempeRepair.glue_of_closed_observation` then joins the compatible
witnesses. This reusable law needs a closed observation that reads back to
actual witnesses, without requiring it to describe every exterior colouring.

The [hub receipt](../../tools/fourcolor/classical/two-diamond-hub-measurements.json)
records the local gate and dependency audit. The target is
`lake build MettapediaFourColor.TwoDiamondHubAudit`.
It excludes all configuration certificates from geometry and transport,
and permits only the retained configuration-6 base in reconstruction.
No complete Four Colour endpoint is used. The separate GSLT construction
witness remains available; the new implication consumes the actual joint
colouring reconstruction. No executable physical Kempe path is extracted.
The complete assembly retains 629 original certificates and 633 coverage entries.

`SourceTaitInverse` connects physical edge colourings back to reference face
colourings. A conserved nonzero edge field on a two-sided spherical rotation
map with connected primal and facial dual has a face potential with exactly
those edge differences. The underlying `RotationConservedFacePotential`
theorem needs no cubicity; any two
potentials differ by one global colour shift, and fixing one face makes the
potential unique. In the cubic case, the existing face-to-edge interpretation
returns every supplied edge colour exactly. `TwoDiamondCycleFaceTransport`
uses this round trip on the actual smaller cycle replacement, retaining both
pieces' witnesses and the whole seam equation even for disconnected exteriors.
`SourceTaitInverseAudit` excludes complete colouring endpoints and all
configuration colour certificates. The new hub consumer uses this representation
bridge for reconstruction; the bridge itself transports a supplied witness
and removes no catalogue dependency.
The [transport receipt](../../tools/fourcolor/classical/source-tait-inverse-measurements.json)
records its nine-root audit, source/artifact hashes and program evidence.

`MettapediaFourColor.Complete` proves the finite planar-graph theorem and
supplies compatible colouring witnesses along exact source constructions.
It supplies all 633 reducibility obligations and consumes all seven discharging
presentations, including the shared proofs for arities nine, ten and eleven.
These endpoints have no unproved reducibility or coverage inputs:

| Endpoint in `FourColor.CompositionalComplete` | Conclusion |
| --- | --- |
| `fourColorTheorem` | The reference's real-plane map theorem |
| `colorable_of_planeDrawing` | `G.Colorable 4` for any finite simple graph with an actual noncrossing path drawing |
| `supported_source_construction` | An exact closed construction of each bridgeless spherical cubic source map, with compatible GSLT colouring choices |
| `supported_source_sweep` | Compatible choices for any complete valid source vertex sweep |

Empty graphs, disconnected graphs and isolated vertices are included in the
plane-drawing theorem. The source-map endpoints retain literal vertices,
edges and cyclic order, including parallel edges. Compatible choices are
existential; an arbitrary partial colouring need not extend.

The lightweight `MettapediaFourColor` facade retains the reusable conditional
adapters. Import `MettapediaFourColor.Complete` explicitly for the complete
assembly. `OrbitAssembly`, `Orbit11Assembly` and `Orbit9Assembly` remain
available as the intermediate conditional results.

`MettapediaFourColor.DiamondGeometricSupply` connects the three shared
diamond reductions to one geometric occurrence law. Three pentagonal
incidences at a five- or six-sided face supply an edge with pentagonal
flanks. In a spherical cubic all-five/six map, double counting forces such
an edge when there are fewer than 56 vertices. The actual face lengths
select the appropriate existing strict reduction under normal form.
Its minimality consumer uses no complete Four Colour endpoint or original
catalogue certificate. The
[worked argument](../../papers/benxiv/fourcolor-compositional/tube-example/README.md#geometric-supply-from-pentagonal-neighbour-density)
and [audit receipt](../../tools/fourcolor/classical/diamond-supply-measurements.json)
separate this geometric coverage from the unchanged 633 configurations and
629 original certificate dependencies of the complete assembly.

A separate [uniform corridor reduction](../../papers/benxiv/fourcolor-compositional/tube-example/README.md#two-row-deletion-with-a-cyclic-seam-shift)
now removes two rows from any recognized hexagonal tube with at least three
rows, at every width `k ≥ 2`, using a cyclic seam shift. It reconstructs
colourings and preserves the source class with exactly `4k` fewer vertices.
Its audit excludes this classical package and finite tube-stabilization
certificates. This geometric family theorem is not yet consumed by the
complete endpoints; their catalogue and certificate counts are unchanged.

A second [uniform family reduction](../../papers/benxiv/fourcolor-compositional/tube-example/README.md#a-joint-colouring-law-for-padded-cycle-caps)
replaces an `8m`-vertex padded cap by a `2m`-cycle for every even `m ≥ 2`.
The surrounding map keeps its class, and every smaller colouring reconstructs
with the exterior fixed. Exact graph-representation and GSLT consumers use
the same joint choices. The dependency audit excludes this classical package.
The [coupled physical repair](../../papers/benxiv/fourcolor-compositional/tube-example/README.md#repairing-a-constant-cap-boundary)
also handles odd widths in exactly recognized spherical shores with connected
exterior. [Actual face-trace recognition](../../papers/benxiv/fourcolor-compositional/tube-example/README.md#recognizing-caps-from-their-faces)
constructs the representation from face closures, vertex separation and short
seam faces, deriving boundary exposure by one width-independent law.
Vertex separation, exterior connectivity and global coverage remain explicit
obligations. These results add no certificate replacement to the complete
endpoints.

A [recursive capped-ladder family](../../papers/benxiv/fourcolor-compositional/README.md)
now supplies a complete construction from a two-vertex, three-edge source
base. Its end-removal operation preserves the actual parallel edge identities,
stays in the spherical map class and removes six expanded vertices per step.
Arbitrary smaller target witnesses admit the proved physical repair and
joint reconstruction; compatible reverse paths terminate by a width rank.
The [audit receipt](../../tools/fourcolor/classical/capped-ladder-measurements.json)
records this all-width recursive result. A further
[prism rung law](../../tools/fourcolor/classical/prism-rung-measurements.json)
proves that the actual spherical prism splice is exactly this smaller family
at every rim width at least three. Its arbitrary smaller target input repairs
and reconstructs through the shared law, without a new colour table.
Broader occurrence and complete-assembly integration remain open. These
results change neither the 633 coverage configurations nor the 629 original
certificate dependencies.

The source dependency is `../externals/fourcolor`, prepared by the repository's
`lean/bootstrap_local_repos.sh`. The reference uses the same Lean 4.36 and Mathlib
pins as the compositional package. Its original `Mathlib.Basic.Denumerable`
import is available on this toolchain.

```sh
python3 lean/fourcolor-classical/scripts/prepare_reference.py
```

The preparation verifies the source revision and the original import before
aligning the toolchain and dependency manifest. It preserves any unrelated
local changes.

If this package has already been configured on an earlier toolchain, refresh
the Lake configuration once from `lean/fourcolor-classical`.

```sh
lake --reconfigure env true
```

This loads the `classicalFourColor` option for the Mettapedia dependency.
The reference then supplies the `FourColor` modules for this package.
The companion curriculum remains available in the main project.

## Kernel build

On a fresh reference checkout, generate the certificate modules from the
633 configurations. Run the following commands from the repository root
after the preparation step above. The generator replaces previous copies
of the generated modules.

```sh
(cd lean/externals/fourcolor && bash scripts/gen_certificates.sh)
```

For a build with ordinary Lake traces, prepare both reference roots and the
seven Mettapedia imports needed by the adapter, presentation and completion
checks. The plane drawing adapter uses `FourColor.RealPlaneMathlib`.

```sh
cd lean/fourcolor-classical
lake build FourColor.Complete FourColor.RealPlaneMathlib
lake build Mettapedia.GSLT.Core.ProofRelevantPresentation \
  Mettapedia.GSLT.Core.RelationalRouteSemantics \
  Mettapedia.GraphTheory.FourColor.BoundaryTriangleAlternatives \
  Mettapedia.GraphTheory.FourColor.GoertzelV24BridgelessFaceTwoSided \
  Mettapedia.GraphTheory.FourColor.RotationConservedFacePotential \
  Mettapedia.GraphTheory.FourColor.SourceConstructionGSLT \
  Mettapedia.GraphTheory.FourColor.TwoDiamondBoundaryElimination
```

The [source and measurement record](../../tools/fourcolor/classical/README.md)
also describes the reference's `scripts/build_pool.py` approach. It avoids
native C output for the large certificates. Its artifacts lack ordinary
Lake traces, so a later `lake build` would repeat that work.

With the reference and Mettapedia imports built, start from the repository root.

```sh
cd lean/fourcolor-classical
lake build kernelAdapters
lake env lean MettapediaFourColor.lean
```

The target checks the pinned revision, compiles the adapter sources into this
package's ordinary Lean artifact directory, and audits the imported public
declarations against `propext`, `Classical.choice` and `Quot.sound`. It records
source and artifact hashes and exit statuses in
`.lake/adapter-audit/adapter-results.json`. The
[dependency replay measurements](../../tools/fourcolor/classical/dependency-artifact-measurements.json)
record the receipt upgrade for the adapters and the arity-ten presentation.
If reference artifacts live elsewhere, set `FOURCOLOR_REFERENCE_ARTIFACTS` to
that artifact directory.

To check the coverage proof that consumes shared certificates, also prepare
the reference checker modules `Present10Chk1` through `Present10Chk24`.
The nine modules reconstructed by the target need their source but do not
need their original proof artifacts. Then run:

```sh
lake build kernelOrbitPresentation
```

This target reconstructs fifteen presentation modules from exact, hashed
reference sources, in the namespace `FourColor.Orbit10`. It replaces the twenty
checks for `f10_128` and `f10_242` with the five representatives supplied by
`PeriodicHubcap` and `ReflectedHubcap`. It also removes 67 checks from 21 other
hubcaps, using semantic reflection and exchange of paired endpoints to
assemble each hubcap from retained representatives. The cover data and
split trees are preserved. Unaffected proof bodies are retained. Import names
and namespaces change so the original
and modified developments remain distinct. The generated sources,
including the reference licence and credits, are available in
`.lake/orbit-audit/src`; compilation receipts are in `orbit-results.json` in
the same audit directory.

`OrbitAssembly.fourColorTheorem_of_checks` consumes the resulting `exclude10`.
The audits verify that its dependency graph includes every semantic replacement
and the explicit colouring reconstruction, and that all 87 superseded check
declarations and the original arity-ten theorem are absent.

The next target composes this presentation with shared arity-eleven certificates:

```sh
lake build kernelOrbit11Presentation
```

It requires the reference's `Present11Defs` artifact and the shared arity-ten
package. It checks the semantic transfer cap and reconstructs all nine
arity-eleven presentation modules, followed
by `Orbit11Assembly` and `Orbit11Audit`. Its generated sources and receipts are
in `.lake/orbit11-audit`. Both the graph-colouring and exact source-construction
endpoints consume all 54 semantic hubcaps and the existing universal
five-unit transfer bound. The audit excludes all 337 replaced arity-eleven
checks, the 87 superseded arity-ten declarations and
both original arity coverage theorems.

Arity nine uses the same semantic transport and weighted-cover theorems:

```sh
lake build kernelOrbit9Presentation
```

Prepare the reference arity-nine artifacts and both earlier shared presentations
first. The target rebuilds 35 affected presentation modules and reuses 57
unchanged ones. `Orbit9Assembly` and its audit complete the 37-module gate.
The 32 selected hubcaps use 150 independent checks in place of 237, with
87 separate boundary-identity checks. Both colouring endpoints consume every
replacement. The original symmetry layer replaced 231 independent checks;
the universal transfer cap raises this to 506 across all three arities.
The configuration catalogue and discharging rules are unchanged.
The source pin is `orbit9-presentation-sources.json` in the measurement tools;
generated sources and receipts are in `.lake/orbit9-audit`.

## Complete assembly

After the reference, all four adapter/presentation targets above, and the
configuration-family target below succeed:

```sh
lake build kernelComplete
```

The target first audits the uncompressed reference in a separate Lean process.
It then builds `TwoDiamondConfigurations` and `TwoDiamondSplitRepair` for
`DiamondFamilyReducibility`. It checks the degree-seven and orbit-nine assemblies
and their audits before `Complete` and `CompleteAudit`.
The compositional theorem does
not import the original unconditional theorem or the superseded arity-nine,
arity-ten and arity-eleven presentations. Its audit follows the dependencies
of the graph, construction and sweep endpoints, requiring 629 reference
configuration certificates, the shared diamond profile repair, split transfer
from configuration 2 to configuration 1 and configuration 6 to configuration 3,
all seven arity proofs,
the 66 named shared hubcaps, the
periodic and reflected hubcap lemmas, and the actual geometric reconstruction.
It rejects the original configuration-1, configuration-2 and configuration-4
certificates and the earlier diamond repair bodies from each endpoint's dependency closure, rejects the 236 superseded checker declarations, and checks imported public
declarations against `propext`,
`Classical.choice` and `Quot.sound`.

The driver validates the source and artifact hashes of the 87 prepared adapter
and presentation modules and the 36 configuration-family modules.
Final source hashes, artifact hashes, exit statuses
and frontend times are recorded in `.lake/complete-audit/complete-results.json`.
The original assembly measurement record is
[`complete-assembly-measurements.json`](../../tools/fourcolor/classical/complete-assembly-measurements.json).
The [joint repair record](../../tools/fourcolor/classical/diamond-joint-repair-measurements.json)
records the later family and complete-assembly checks.
The [summary record](../../tools/fourcolor/classical/diamond-summary-measurements.json)
records the common elimination law and its integrated reconstruction.
The [split repair record](../../tools/fourcolor/classical/diamond-split-measurements.json)
records the subsequent configuration-2-to-1 transfer and dependency replacement.
The [degree-seven regional receipt](../../tools/fourcolor/classical/sector7-region-measurements.json)
records the earlier replacement of sixteen hubcap fits by one. `Sector7Region`
now combines six local checks with the shared run law on `p7_5836r`;
`Sector7Coverage` rebuilds eight ancestors while reusing unchanged branches.
The complete endpoint audit requires all seven bounds and additionally
excludes eight sibling member checks through the same law. In total, 120
original member checks become six local checks and one shared run check.
Sixteen regional fits become one semantic assembly; eight sibling Boolean
fits become eight semantic assemblies. The old declarations remain imported
by shared modules. This saves 113 recursive member-check dependencies;
part-inclusion checks and all catalogue soundness obligations remain.
`lake build kernelComplete` freshly replays the shared law, both branches
and their complete consumers.
The reference replay, shared-presentation builds and final adapter audit are
distinct measurements; imported dependencies are reused by the final gate.

## What is preserved

The separate configuration-family gate is:

```sh
lake build kernelConfigurationFamilies
```

Run `kernelAdapters` first. The adapter gate checks fifteen configuration-family
modules through `DiamondJointRepair` before `Config4Reconstruction` imports it.
The family gate checks the remaining twenty-five, including `DiamondSplitTransport`.
Both gates reuse prepared reference artifacts and disable native code generation.
`ExecutableConfiguration` proves its executable decoder equal
to the reference pointed map; `DiamondConfigurations` supplies exact finite
presentations of configurations 1, 2 and 4. `DiamondInsertion` proves both
boundary-triangle insertions, including cyclic order, ring order and all
colouring alternatives. `DiamondInsertionGSLT` composes those alternatives into
actual reference colourings. `DiamondInsertionAudit` checks their dependency
closures and excludes classical certificates and complete theorem endpoints.
`DiamondBoundarySummary` applies one witness-level interior-elimination law to
all three literal configuration graphs and their ordered rings. Its fan model
allows arbitrary lengths and colour alphabets; reducibility is a separate
property. The eleven-root summary audit checks the generic law, graph
correspondences, boundary semantics and reconstruction into the existing GSLT
history. `DiamondJointRepair` uses this same summary to construct its terminal
colourings. The newer shared profile solver also reconstructs through this
summary, and the complete endpoint audit requires its actual graph witnesses.
`ExecutableContract` retains the reference kernel-edge order for every program
in its fragment. `ConfigurationContract` preserves exact contract-colouring
witnesses; `DiamondContract` identifies the specified contract edges and their
boundary traces for all three configurations. `DiamondContractAudit` checks
this transport independently of the existing reducibility certificates.
`DiamondJointContract` eliminates the jointly contracted interior to an exact
six-colour boundary relation and reconstructs its witnesses.
`DiamondKempeBoundary` proves that either insertion's side-edge contraction
alone fails the required Kempe trace implication. Its nine-root audit excludes
existing configuration certificates and complete theorem endpoints.
`KempeAnswerComposition` composes finite chromogram answers using the reference's
proved cover specification. `DiamondBoundaryRepair` proves the coupled
eight-port law in ten steps, without any configuration dependency.
`DiamondJointRepair` supplies twenty-three actual terminal colourings and
combines the law with exact contract elimination. Its eight-root audit excludes
existing configuration certificates and global Kempe fixed-point computations.
The [worked example](../../papers/benxiv/fourcolor-compositional/diamond-example/README.md)
explains the repair and its remaining family-extension obligations.
`KempeBoundarySplit` proves that splitting an edge colour into two distinct
nonzero colours preserves Kempe closure of the joint boundary relation.
`DiamondSplitRepair` uses that law to transfer configuration 2's existing
D-repair to configuration 1, reconstructing actual graph colourings and
validating the specified contract. Its eight-root audit excludes configuration
1's certificate and the complete theorem, and requires the retained base.
The current complete assembly retains this split-transfer law with a new base.
`DiamondProfile` solves both tips against the same centre pair.
`DiamondProfileCertificate` checks 236 trace representatives using a shared
rank on 92 joint availability profiles, including boundary length; 291 answer
references establish at most six strict descent stages. The terminal solver
constructs real interior witnesses. `KempeChordExchange.answer_exists` proves
that exchanging a chosen chord's two ends preserves an arbitrary matching
exterior, with its partner drawn from the opposite-parity active ports. This
boundary-length-independent law handles 71 of the 100 nonterminal
representatives. `KempeChordMasks` reconstructs simultaneous exchanges through
the same exterior after eliminating fixed-colour ports. Its shared finite
two-ear fact for six active ports handles another 24 representatives, with
arbitrarily many intervening fixed ports. `KempeAnchorProjection` handles the
last five cases by retaining the joint masks observed by selected anchors.
Its reconstruction proof is independent of boundary length; the five consumers
retain 44 finite joint-signature classifications. There are no remaining calls
to the old `coversRec` checker in the local profile proof.
Partner ranks, target references and 216 local ear-pair classifications remain
checked finite data; `structural_counts` and `coupled_counts` verify the actual
consumers; `anchor_counts` checks the joint signatures and their uses.
The finite planar fact is checked once for all six-step Boolean
bracket words, independently of colours and configurations. No theorem for an
arbitrary number of active ports is claimed for this two-ear certificate.
`DiamondProfileFamilyRepair` supplies the
required inputs, and `DiamondProfileReducibility` connects the law to all three
actual configurations. Its twenty-five-root audit excludes the original three
certificates, the earlier repair bodies and `coversRec` with its soundness
theorem. The complete assembly therefore
replaces three original certificate dependencies. This remains a finite core
certificate; no uniform repair for longer fans or new geometric coverage is
asserted. See [profile measurements](../../tools/fourcolor/classical/diamond-profile-measurements.json).
Shared reference modules still load the old declarations; this is not a claimed
build-time or artifact-size saving. Receipts are saved in
`.lake/family-audit/family-results.json`.

`PentagonalLobePatch` supplies a separate boundary repair for the literal
twelve-vertex dual disk of a pentagon surrounded by an eleven-edge lobe.
Its six-port trace can be made compatible with any Kempe-closed exterior
containing a proper zero-sum input. The proof produces an actual graph
colouring, using 22 terminal witnesses and nine finite answer-cover checks.
`PentagonalLobePatchAudit` checks four roots and 3,347 dependency declarations,
requires witness construction and cover soundness, and excludes configuration
certificates and complete theorem endpoints. It is checked with:

```sh
lake build MettapediaFourColor.PentagonalLobePatchAudit
lake build MettapediaFourColor.PentagonalLobeTangleAudit
lake build MettapediaFourColor.PentagonalLobePhysicalRepairAudit
lake build MettapediaFourColor.PentagonalLobeTreeReductionAudit
lake build MettapediaFourColor.PentagonalLobeEmbeddedReductionAudit
lake build MettapediaFourColor.PentagonalLobeDistinctAttachmentsAudit
```

The [worked lobe example](../../papers/benxiv/fourcolor-compositional/tube-example/README.md#from-one-seam-to-a-joint-patch-repair)
separates these kernel theorems from the independent embedded-patch recognition
and seam tests. `PentagonalLobeTangle` maps every disk colouring to an actual
sixteen-vertex cubic open tangle, preserving the six ordered boundary colours.
It glues compatible witnesses into a closed rotation-system colouring.
`PhysicalKempeBoundary` now transports actual component switching to reference
Kempe closure, preserving the common noncrossing matching and reconstructing
every chromogram answer. Its embedded consumer uses the existing spherical
six-port cyclic-bond theorem. Cubic incidence supplies the proper zero-sum input.
`PentagonalLobePhysicalRepair` therefore needs one proper exterior colouring,
cubicity and physical noncrossing to colour the sewn map. Its seven-root audit
checks 21,333 dependency declarations and excludes catalogue certificates and
complete theorem endpoints.

`PentagonalLobeTreeGeometry` proves a contextual geometric replacement:
a particular four-vertex path-shaped cubic tree has the same ordered six-port
return and Euler contribution as the sixteen-vertex patch. In any connected
exterior where the original sewing is a connected bridgeless spherical cubic
map, the replacement stays in that class. Six faces disappear and all exterior
dart cofaciality is preserved. The whole map loses twelve vertices, with all
four introduced vertices included in the count.

`PentagonalLobeTreeReduction` connects this geometry to joint repair. Under
physical noncrossing, every colouring of the smaller map reconstructs to a
colouring of the original. Cubicity is inherited from the source; vertex
minimality can supply the smaller colouring. The audit excludes complete
Four Colour endpoints and catalogue reducibility certificates. The new
[measurement record](../../tools/fourcolor/classical/pentagonal-lobe-tree-measurements.json)
records these statements and their exact scope.

Independent tests cover all fourteen four-vertex trees in 29 supplied maps:
all 406 replacements preserve simple, connected, bridgeless spherical cubic
geometry. The theorem covers the specified path-shaped tree and permits
multigraph exteriors.

`PentagonalLobeEmbeddedReduction` applies it to an actual recognized vertex
shore of a spherical cubic simple graph. The recognition isomorphism preserves
vertices, internal darts, ports, edge pairing and rotation. With two-sided
faces and connected exterior, the theorem derives the exterior's opposite
cyclic order, physical noncrossing and dual connectedness. It proves the
patch connected and transports the repaired colouring to the original ambient
map. `Embedded.not_in_minimal_counterexample` excludes such an occurrence
without invoking the complete theorem. The
[embedded receipt](../../tools/fourcolor/classical/pentagonal-lobe-embedded-measurements.json)
records its dependency audit and exact hypotheses.

`PentagonalLobeDistinctAttachments` derives exterior connectedness from the
six distinct exterior attachment vertices and cyclic edge-connectivity at
least four. Minimality supplies the cut bound. The reusable
`MatchingBoundaryConnectivity` theorem covers every nonempty side of a finite
cubic graph under that cut bound, with fewer than eight outgoing darts and
distinct initial vertices: two components would each contain a cycle and
require at least four disjoint boundary edges. Its
[receipt](../../tools/fourcolor/classical/pentagonal-lobe-attachments-measurements.json)
records the actual strict-reduction consumer.

`PentagonalLobeMinimalExterior` now removes the distinct-attachment condition
for the minimal-counterexample application. A side with at most six ports,
more than two vertices, and a complementary cycle is connected in a cubic
graph with cyclic cuts of size at least four. Euler and minimum face size
leave at least four exterior vertices, and the patch's cycle follows from
cubic incidence. Minimality supplies both geometric bounds. The theorem
`Embedded.not_in_minimal_counterexample_of_recognition` therefore needs only
the exact local occurrence and minimality; an exterior root is also derived.
The [receipt](../../tools/fourcolor/classical/pentagonal-lobe-minimal-exterior-measurements.json)
records eleven audited roots, including the strict whole-map reduction and
colouring reconstruction. The two-cycle recognition bridge below now
constructs the local occurrence. Broader supply and coverage remain open.
The complete assembly and credited certificate savings are unchanged.

The [cycle-recognition component](../mettapedia/Mettapedia/GraphTheory/FourColor/CubicCycleIncidence.lean)
now derives all local rotations and exact port return from cycle vertices,
cycle edges and outward spokes in a spherical cubic source with connected
complement. It works at every length and retains one shared orientation
choice. The [audit receipt](../../tools/fourcolor/classical/cycle-boundary-recognition-measurements.json)
separates this uniform geometric law from the independent 3,840-case
pentagon-spoke experiment. The [spoke-order theorem](../mettapedia/Mettapedia/GraphTheory/FourColor/ElevenLobeSpokeOrder.lean)
now proves its order constraint in actual spherical sources: two disjoint
cycles with the five inner spokes at the inward lobe positions and the
stated outer turns force a cyclic or reflected matching, coupled to the
inner rotations. Complement connectivity is derived from the outer cycle;
the longer closing gap is included in the exact return. The
[receipt](../../tools/fourcolor/classical/eleven-lobe-spoke-order-measurements.json)
records the eight-root audit.

[PentagonalLobeRecognition](MettapediaFourColor/PentagonalLobeRecognition.lean)
now completes the family bridge. `recognized` constructs the full literal
patch isomorphism from that independently stated two-cycle geometry.
`strict_reduction_of_geometry` gives an actual smaller map in the same
bridgeless spherical cubic class, with twelve fewer vertices and genuine
colouring reconstruction, under minimum face size five and cyclic
edge-connectivity at least four. `not_in_minimal_counterexample` derives
those exterior conditions from minimality. Repeated attachment endpoints
are permitted. The [coordinate codec](MettapediaFourColor/PentagonalLobeCoordinates.lean)
preserves every vertex, edge reversal, rotation and exposed port. Its flat
permutation tables are kernel-checked. The [twelve-root audit](MettapediaFourColor/PentagonalLobeRecognitionAudit.lean)
checks 26,523 dependency declarations and excludes the complete theorem,
original catalogue certificates and diamond reducibility. The
[receipt](../../tools/fourcolor/classical/pentagonal-lobe-recognition-measurements.json)
records the exact scope and artifacts. General stopping-lobe supply,
broader families, coverage and further certificate replacement remain open.

[PentagonalCoronaFaceReduction](MettapediaFourColor/PentagonalCoronaFaceReduction.lean)
derives the two-cycle geometry from an actual pentagon surrounded by four
pentagons and one hexagon. Face traversal constructs the edges, turns and
spoke matching. A general dart-separation theorem, a finite check of 720
ordered collision/phase cases, and an exact actual-graph realization now
prove distinctness of the sixteen traced vertices. Cyclic-five connectivity
excludes outer chords: a chord leaves at most four outward edges, while the
central cycle and at least four exterior vertices would make this a forbidden
cyclic cut. Minimality supplies the ambient bounds. Neither distinctness nor
outer inducedness is required as a local input. The consumer gives the
twelve-vertex strict reduction and genuine reconstruction from the six face
lengths and ambient normal form.
Its [twelve-root audit](MettapediaFourColor/PentagonalCoronaFaceReductionAudit.lean)
checks 26,708 declarations, excluding complete theorems and catalogue
certificates. The [receipt](../../tools/fourcolor/classical/pentagonal-corona-noncollision-measurements.json)
records the theorem, artifact hashes and geometric checks. Original certificate
counts and finite colouring checks are unchanged. Broader family coverage
and integration of further complete-proof replacements remain open.

[PentagonalDiamondFaceReduction](MettapediaFourColor/PentagonalDiamondFaceReduction.lean)
now supplies a smaller shared core. A central pentagon with three consecutive
pentagonal neighbours suffices; the other two neighbouring face lengths are
unrestricted. Actual face traversal constructs twelve distinct vertices and
six genuine ports. The [shared replacement theorem](MettapediaFourColor/SixPortTreeReplacement.lean)
replaces this core by four vertices, preserves the ambient map class and
reconstructs a colouring jointly with the exterior. The colouring proof is
`DiamondProfileReducibility.repair001`, already used by the classical assembly.

The earlier six-face corona exclusion is a corollary. In this application,
the separate 22 terminal-colouring and nine answer-cover checks disappear
from the dependency closure. The old twelve-vertex decrease remains available
separately; the broader theorem decreases the whole map by eight. The
[eighteen-root audit](MettapediaFourColor/PentagonalDiamondFaceReductionAudit.lean)
checks 27,238 declarations and excludes those older checks, original catalogue
certificates and complete Four Colour endpoints. Its
[receipt](../../tools/fourcolor/classical/pentagonal-diamond-measurements.json)
separates this application-level sharing from catalogue compression: all 633
configurations and 629 original certificate dependencies remain.

The [independent replay](../../tools/fourcolor/classical/pentagonal-diamond-probe.json)
finds 318 matching central faces across 75 of the same 137 maps, compared
with 76 faces across 29 maps for the earlier pattern. It also records why
retaining the larger interface was too strong: the eight-port full-repair
test leaves an abstract closed obstruction, while the smaller diamond
reduction succeeds under the proved source hypotheses. No claim of universal
pattern occurrence follows from the census or the local reduction.

[MixedDiamondFaceRecognition](MettapediaFourColor/MixedDiamondFaceRecognition.lean)
now constructs configuration 2's thirteen-vertex, seven-port occurrence from
a central pentagon and consecutive neighbour lengths five, six, five.
The other two neighbours remain unrestricted. At this odd boundary width,
cyclic-five connectivity and degree parity alone allow a hidden five-cut;
cubic-dual internal-six connectivity excludes it. Minimality supplies that
stronger ambient hypothesis. Vertex distinctness, the complete dart map and
all seven outgoing ports are derived from the actual face pattern.

[OpenTangleKempeRepair](MettapediaFourColor/OpenTangleKempeRepair.lean) transports
whole colouring witnesses and their ordered boundary observation through
the constructed isomorphism. The actual region therefore inherits
`DiamondProfileReducibility.repair002`. The context theorem glues compatible
interior and exterior witnesses at arbitrary boundary width.
[MixedDiamondExteriorClosure](MettapediaFourColor/MixedDiamondExteriorClosure.lean)
now derives physical Kempe closure of the actual seven-port exterior from
its connected shores and cyclic boundary order. It allows repeated exterior
attachment vertices. [MixedDiamondFaceReduction](MettapediaFourColor/MixedDiamondFaceReduction.lean)
now supplies the smaller map: replace thirteen vertices by the five vertices
of [SevenPortTree](MettapediaFourColor/SevenPortTree.lean), with all seven seam
edges retained. The connected bridgeless spherical cubic class is preserved.
A colouring of this smaller map restricts to a genuine exterior witness;
the existing joint repair reconstructs the source colouring. The whole-map
decrease is eight, and minimality excludes the face pattern without assuming
an exterior colouring. Exact representation changes give a bijection of
colouring assignments; this reduction asserts colourability reconstruction,
with no counting or executable-history equivalence claimed.

The [strict-reduction audit](MettapediaFourColor/MixedDiamondFaceReductionAudit.lean)
checks fourteen roots and 28,102 dependency declarations. It requires the
actual recognition, seven-port exterior closure, whole-map count, shared
configuration-2 repair and the common map-preservation theorem now also used
by the six-port reductions. Its [receipt](../../tools/fourcolor/classical/mixed-diamond-reduction-measurements.json)
records the exact assumptions, artifact hashes and bounded geometry replay.
Broader-family coverage and the 633/629 catalogue counts are unchanged.

[DiamondCoupledWiring](MettapediaFourColor/DiamondCoupledWiring.lean) now gives
configuration 4's required joint contract an exact operational realization:
two free boundary wires and two cubic vertices sharing a central edge.
[DiamondCoupledWiringRotation](MettapediaFourColor/DiamondCoupledWiringRotation.lean)
constructs the actual closed graph, retaining the exterior's vertices and
rotations. [DiamondCoupledWiringWitness](MettapediaFourColor/DiamondCoupledWiringWitness.lean)
proves restriction and reconstruction of genuine colourings in every exterior
whose wire endpoints are distinct. The shared central colour is essential;
`forgetting_seam_fails` gives a kernel-checked incompatible pair of individually
valid insertion choices.

[JointDiamondTangle](MettapediaFourColor/JointDiamondTangle.lean) retains the
reference configuration's literal darts, edges, rotations and face labels.
Its `colorable_of_wiring` uses the existing shared `repair004` to reconstruct
the original fourteen-vertex piece, assuming the exterior's Kempe closure.
The two new vertices give a whole-map count difference of twelve.
[JointDiamondOccurrence](MettapediaFourColor/JointDiamondOccurrence.lean)
now transports an internal hexagon through an exact isomorphism with an
actual vertex shore. Euler counting forces more than twenty ambient vertices.
The new eight-port connectivity law and planar boundary order then supply
[physical exterior closure](MettapediaFourColor/JointDiamondExteriorClosure.lean).
[JointDiamondWiredOccurrence](MettapediaFourColor/JointDiamondWiredOccurrence.lean)
derives wire separation from triangle exclusion, builds the actual wiring,
and reconstructs the original graph from its colouring. No exterior closure
or wire-separation premise remains in `colorable_of_actual_wiring`.

[JointDiamondOccurrenceReduction](MettapediaFourColor/JointDiamondOccurrenceReduction.lean)
now proves preservation of the smaller map's bridgeless spherical cubic class,
strict decrease and exclusion from a vertex-minimal counterexample. Its cut
argument uses two old-shore extensions of the same four-port block; its complete
seam calculation removes twelve vertices, eighteen edges and six faces.
The [strict-reduction audit](MettapediaFourColor/JointDiamondReductionAudit.lean)
checks 28 roots and 28,002 dependency declarations, requiring both geometric
arguments and actual colouring reconstruction. The
[reduction receipt](../../tools/fourcolor/classical/joint-diamond-reduction-measurements.json)
records exact scope, kernel gates and the independent finite geometry replay.
No additional colouring certificate or catalogue saving is credited.

[JointDiamondFaceClearance](MettapediaFourColor/JointDiamondFaceClearance.lean)
constructs the complete ordered occurrence from the four face lengths and
spherical normal form. The fourteen vertices are distinct and all eight
candidate ports leave the core. A hidden internal chord would consume two
ports; cubic parity and cyclic connectivity force the other six to leave.
An invariant cyclic-interval label separates their actual capped face
orbits, contradicting the planar-bond theorem for the connected core and
exterior. The exact coordinate map commutes with both edge and vertex
operations, so the contradiction concerns the actual embedded graph.

The strict-reduction consumer removes fourteen vertices, introduces two,
preserves the connected bridgeless spherical cubic class, and reconstructs
colourings using the same coupled repair. Its minimal-counterexample
consumer obtains the smaller colouring from minimality. No occurrence
isomorphism, vertex-injectivity premise or outgoing-endpoint check is supplied.
The face pattern itself remains a hypothesis; broader supply and coverage
are separate tasks.

The [clearance audit](MettapediaFourColor/JointDiamondClearanceAudit.lean)
checks eighteen roots and 28,530 dependency declarations with standard
axioms only. Its [receipt](../../tools/fourcolor/classical/joint-diamond-clearance-measurements.json)
records the required geometric and reconstruction chains. The
[independent replay](../../tools/fourcolor/classical/joint-diamond-clearance-probe.json)
checks the interval law on 2,688 dart transitions and replays all 1,424
matching face patterns in 137 saved maps. The fixtures' internal-six
connectivity is not certified. No additional colouring certificate or
complete-assembly dependency saving is credited. The earlier
[conditional face audit](MettapediaFourColor/JointDiamondFaceAudit.lean)
and [receipt](../../tools/fourcolor/classical/joint-diamond-face-measurements.json)
remain historical checkpoints.

The earlier [occurrence audit](MettapediaFourColor/JointDiamondOccurrenceAudit.lean) checks twenty
roots and 23,910 dependency declarations. The
[receipt](../../tools/fourcolor/classical/joint-diamond-occurrence-measurements.json)
also records 1,424 rooted occurrences in 126 of 137 saved fullerene maps.
Every finite replacement passes the graph-class checks, while internal-six
connectivity of the fixture collection is not certified by that scan.

The [audit](MettapediaFourColor/DiamondCoupledWiringAudit.lean) checks fifteen
roots and excludes original configuration certificates, superseded repairs
and complete Four Colour endpoints. The [receipt](../../tools/fourcolor/classical/coupled-wiring-measurements.json)
records its exact scope, hashes and timings. The independent replay finds
108 joint boundary words, with 216 additional spurious words if the central
choice is forgotten. No additional catalogue dependency is replaced.

The [recognition audit](MettapediaFourColor/MixedDiamondFaceRecognitionAudit.lean)
checks 21 roots and 27,512 dependency declarations using only the standard
three axioms. The [receipt](../../tools/fourcolor/classical/mixed-diamond-measurements.json)
and [independent replay](../../tools/fourcolor/classical/mixed-diamond-probe.json)
record 468 geometric separation cases and 1,059 rooted occurrences across
130 of 137 existing fixtures. No new colour certificate, catalogue removal,
complete-proof dependency replacement or universal coverage is claimed.

[KempeMatchingChromogram](MettapediaFourColor/KempeMatchingChromogram.lean)
and [KempeMatchingReconstruction](MettapediaFourColor/KempeMatchingReconstruction.lean)
now work at every finite width. One noncrossing-stack proof replaces the
six-port matching enumeration and retains the original paired choices for
every answer. The physical separator's cyclic-arc witnesses are also uniform;
the earlier five-port enumeration is removed. The
[twenty-root audit](MettapediaFourColor/MixedDiamondExteriorClosureAudit.lean)
checks the complete chain through the actual mixed-diamond exterior, and the
[receipt](../../tools/fourcolor/classical/uniform-kempe-measurements.json)
records separate proof, classification and catalogue metrics. No additional
configuration certificate is removed by this boundary extension.

The hypermap dictionary preserves actual dart permutations, components and
planarity. Reconstruction retains compatible disk and exterior colourings as
GSLT witnesses and glues them into an explicit ambient colouring. The graph
bridge preserves every supplied dart colour while descending to a colouring
of the original simple graph; isolated vertices receive zero.

`HypermapTransport` relabels darts through an equivalence, preserving all
three permutations, components, planarity and face colourings. Relabelling
through a finite ordinal makes the catalogue theorem available for finite
dart carriers in any Lean universe.

`SourceTait` connects that theorem to the original spherical cubic map class.
The source Euler equation and connected cyclic rotations imply reference
planarity; the existing bridge theorem supplies two-sided faces. Adjacent
face colours determine nonzero edge differences, which descend through the
existing dart-colouring adapter to the original literal edges, including
parallel edges. The exact colour formula is proved at every dart.

`CompositionalComplete.supported_source_construction` supplies a closed
GSLT construction trace, an exact geometric model of the source, and
compatible colouring witnesses. All reducibility and presentation obligations
are supplied by the complete assembly. The dependency audit follows this
source-construction endpoint independently of the plane-drawing endpoint.

The reference's Kempe-closure argument selects compatible assignments using
classical choice. The adapter does not extract an executable Kempe-move path.

`PlaneDrawing` gives a second graph endpoint using actual noncrossing paths in
the real plane. Its data are distinct vertex positions, an injective continuous
path for each oriented edge, reversal of paths when edges are reversed, no
vertices in edge interiors, and disjoint interiors for different unoriented
edges. It has no rotation, Euler characteristic, or colourability field.

The proof cuts every edge at its midpoint. The closed half-edges incident to
each vertex form a compact site; deleting their outer midpoints gives its
connected, dense exclusive core. The regions strictly nearest to these sites
are open, connected and pairwise disjoint. An edge midpoint is a non-corner
contact of exactly its endpoint regions, so their map colours give different
vertex colours. Empty graphs, disconnected graphs and isolated vertices need
no extra assumptions. The region map can have extra adjacencies; the transfer
uses preservation of every original graph edge, rather than an isomorphism
of adjacency relations.

`NearestRegions.isConnected_region` proves the metric part in any real normed
space, without convexity of the sites. `CompactPlaneMap` proves the precise
contact-to-adjacency and colouring transfer. `PlaneDrawing.colorable` constructs
all their geometric inputs from the drawing and concludes Mathlib's
`SimpleGraph.Colorable 4`, assuming the plane-map Four Colour theorem.
`CompositionalComplete.colorable_of_planeDrawing` supplies that plane-map
theorem from the complete GSLT reconstruction and coverage proof. The dependency
audit checks that the graph endpoint consumes both the geometry and the shared
certificates. Its only graph-specific hypothesis is the supplied drawing.

## Compression baseline

The reference contains 633 configurations, rings up to size 14, and 32 published
discharging-rule labels. Its own packed-data and uniform checker techniques
belong to the baseline.

`HubcapOrbit.oneEntries_fit_periodic` assembles a hubcap from one certificate
per distinct rotated boundary input. Its consumer `PeriodicHubcap.succeeds`
closes the reference's part `p10_127r` with two representative checker
computations instead of the ten used for `f10_128`. A finite kernel check also
verifies the equalities of the rotated parts; the general lemma transports
the two certificates to all ten positions. The original ten check theorems
are not imported by this consumer. `HalfTurnHubcap.succeeds` applies the same
lemma to `p10_241r`: its period-five boundary reduces the ten checks for
`f10_242` to five representatives, again with a separate finite check of the
rotated-part equalities.

`ReflectedHubcap` further reduces those five representatives to three.
`ChargeBound` converts a checker result into a bound on the actual edge
charge. The reference's mirror-map and charge-invariance theorems transport
this bound through reflection; a general summation lemma combines bounds
around the hub to rule out a positive charge. This proof does not assume
that the Boolean checker commutes with reflection. The intermediate
`HalfTurnHubcap` remains available as a comparison, but the coverage proof
now consumes the stronger semantic certificate.

`HubcapCharges` separates the weighted-cover argument from its graph input.
Its arithmetic theorem applies to arbitrary integer charges constrained by
single-edge or paired-edge bounds. `PairChargeBound.of_check` supplies semantic
paired-edge bounds, and `Hubcap.successful` combines these with transported
single-edge bounds. `PairChargeTransport` proves that paired bounds also
transport through reflection and exchange of endpoints, with the part and
offset changed together. The combined symmetries remove 67 computations
across 21 hubcaps, reducing their 188 checks to 121. Every replacement is
verified as a dependency of both the graph-colouring and source-construction
endpoints.

The reduction of 82 independent discharging checks is consumed by the
complete arity-ten coverage proof and the conditional `OrbitAssembly` endpoint.
Its 2,580 explicit checker obligations become 2,498, with 69 separate finite
checks of boundary-input identities or classifications.

`Orbit11Assembly` composes that result with all 54 arity-eleven hubcaps.
The universal transfer cap and remaining reflection laws replace 337 of
571 independent checks, leaving 234. Thirty-one full-input reflection
identities remain; the 31 identities formerly transporting five-unit
bounds are also unnecessary. Both colouring endpoints consume the result.

The complete assembly additionally consumes the arity-nine sharing, where
8,212 independent checks become 8,125. Across arities nine through eleven,
11,363 checks become 10,857, with 187 separate finite identity or classification
checks. The unconditional endpoints consume all 506 replacements.

The degree-seven sharing changes 120 recursive member checks to seven,
bringing the complete proof's net saving to 619. Nine additional finite
part-inclusion checks remain. The earlier sixteen regional fits become
one; the eight new sibling fits are assembled semantically. These counts
do not establish a reduction in all primitive finite checks or a measured
whole-build speedup.

All 633 configurations and all 32 discharging-rule labels remain. The shared
joint-profile certificate supplies configuration 2 and configuration 4;
configuration 1 inherits repair from 2 through the general split law.
The same law transfers configuration 6's retained base repair to configuration 3.
There are 629 original reference certificate dependencies. The common finite
profile explanation retains cover data. A uniform broader core reduction and
new geometric coverage remain open.

`KempeBoundaryMerge`, `BoundaryEarRepair`, `BoundaryEarGSLT` and
`DiamondEarFamily` establish a common contextual family theorem. Adding a new
vertex to the ends of a retained boundary edge has the exact joint split
semantics. Repair survives arbitrary repetitions at the first boundary edge,
with genuine intermediate colouring witnesses and one extra vertex per step.
All three diamond cores consume the same law; configuration 4 retains its
coupled input. `DiamondEarFamilyAudit` checks twelve roots and excludes complete
theorem dependencies and additional configuration certificates. This result
removes no additional certificate and supplies no embedded-map recognition or
coverage theorem. See the [ear measurements](../../tools/fourcolor/classical/diamond-ear-measurements.json).
Exact counts
and measurement scope are recorded in the
[compression ledger](../../tools/fourcolor/classical/compression-ledger.json).
The small pilot shows no measured runtime or artifact-size improvement after
including the generic lemma; those savings are recorded as zero.

A compression result must identify the uniform lemma, the configurations or
checks it replaces, and the kernel-checked consumer. Removing configurations
from the unavoidable set additionally requires a new coverage proof. Certificate
sharing and a smaller unavoidable set are recorded separately.

## Near-linear catalogue family

The [near-linear source bridge](../../tools/fourcolor/near-linear/README.md)
now includes a five-entry family with a shared nine-vertex internal core.
`BoundaryTriangleRepair.repair` transfers repair through an actual boundary
triangle subdivision, using joint edge colours to reconstruct a proper
colouring after deleting the inserted vertex. Five exact source operations
consume this one law, with complete adjacency, cyclic orders and ordered
boundary correspondence checked in `NearLinearFiveData`.

`NearLinearFiveBase` retains configuration 225's rank certificate and checks
that its colour-permutation closure covers every proper fourteen-port trace.
This supplies `D0604`; `NearLinearFiveRepair` derives `D0464`, `D0465`, `D3202`
and `D0370` without further independent rank certificates. The two construction
paths from `D0370` to `D0604` commute on entire colourings, and
`NearLinearFiveGSLT.compatible_histories` constructs both histories from one
repaired witness. It does not assert confluence of independently chosen Kempe
repairs.

After preparing the reference and family artifacts described above,
`lake build kernelNearLinearFamily` replays all six new modules, ending with
the dependency and axiom audit. The audit forbids every other configuration
certificate and complete colouring endpoints. The
[measurement record](../../tools/fourcolor/near-linear/five-measurements.json)
separates this local family result from complete-assembly compression.
All 633 classical coverage entries and 629 original certificate dependencies
remain. Actual-source occurrence, geometric reduction and coverage for this
new family remain open.

`OverlappingPentagonalSectors` addresses local geometric recognition. Two
views across one actual edge have consecutive roots on a shared pentagon.
Its cyclic closure identifies their outer-corner darts. Three neighbouring
pentagon readings distributed across those views then feed the existing
physical diamond reduction, removing eight vertices with genuine colouring
reconstruction. The centre-face lengths and the remaining map are unrestricted;
the strict-reduction theorem retains the existing ambient normal-form conditions.

`lake build kernelOverlapSupply` checks this recognition theorem and its
dependency audit. It adds no reduction family or classical coverage saving:
classification of the newer paper's flat overlapping cartwheels remains open.
The [overlap explanation and measurements](../../tools/fourcolor/near-linear/README.md#recognizing-a-diamond-through-an-overlap)
state the exact scope and retained joint-profile certificate.

## Conditional flat-neighbourhood coverage assembly

`LocalCoverageAssembly.radius_twelve` proves the radius and case argument
of [Theorem 6.7(iii)](https://arxiv.org/html/2603.24880v1#S8), conditional on
three explicit local supply laws. These correspond to Lemmas 8.2, 8.7 and
8.4 of Inoue, Kawarabayashi, Miyashita, Mohar, Thomassen and Thorup.
Every outcome retains the same occurrence witness and its whole support
when a centre moves. Degrees are actual graph degrees; finite balls use
extended graph distance, including in disconnected graphs.

```text
all degrees in B2 at most 6 --------------------> local supply in B2
otherwise find degree 7 or 8 within distance 2
                   |
             degree 7 or 8
                   |
       local supply, or degree 8 within distance 5
                   |
             local supply within B5
                   |
      transport the same witness: 2 + 5 + 5 = 12
```

`EightOverlapSupply` exposes the harder degree-eight branch: local
classification gives a supported outcome or an exceptional occurrence;
that occurrence supplies a particular second centre within distance two.
Classification at that centre either succeeds directly or supplies a
second exceptional occurrence. The joint closing law must consume both
occurrences and their placement. `eight_of_overlap` proves that these
obligations imply degree-eight supply within radius five.

`FlatNeighborhoodCoverage` instantiates this assembly on the actual
quotient-face dual. An outcome is either an overlap seam with the proved
joint pentagon readings, or an explicitly retained residual occurrence.
`residual_in_minimal_from_overlap` uses the existing strict reduction and
colouring reconstruction to exclude the first alternative in a minimal
counterexample. The residual and its full supported observations remain.

The three local supply laws are still hypotheses. The source exceptional
pattern and its specified second centre are now formalized below; promotion
of its joint core reading to a certified reduction remains open.
The charge function is an explicit input whose
connection to the published discharging rules remains open, as does the
required correspondence between the source triangulation and the dual.
No complete coverage claim follows until these obligations and the
residual exclusions are discharged.

Run `lake build kernelFlatCoverage` after preparing the existing overlap
dependencies. The dependency audit requires the radius argument, exceptional
overlap argument and actual reduction consumer, and rejects complete theorem
and original rank-certificate dependencies. This result changes neither
the 633 coverage entries nor the 629 original certificate dependencies.
See the [coverage obligation record](../../tools/fourcolor/near-linear/coverage-obligations.json)
and [measurements](../../tools/fourcolor/near-linear/coverage-measurements.json).

## Exceptional-pattern overlap geometry

`ExceptionalPattern` decodes the pinned primary `getX` function into
seventeen vertices, cyclic neighbour lists with gaps, and prescribed
degrees. An occurrence preserves all listed edges and known rotation steps
in actual ambient graph darts. The theorem `next_centered` in
`ExceptionalOverlap` proves the source-specific next-centre obligation:
vertex 14 has degree eight and lies at distance at most two from vertex 0.

Two occurrences at that prescribed placement jointly force the extra
degree-five corner of Figure 13. The proof uses the second centre's full
degree-eight cyclic word, retaining the actual shared dart fixed by the
first occurrence. Triangular face closure gives the extra edge.
`ExceptionalCore.coreHom` and `core_degrees` identify all thirteen edges and
eight prescribed degrees of the source D1774 internal graph, with support
within radius three of the first centre. `JointReading` retains both source
occurrences, their alignment and the exact core realization for subsequent
boundary reconstruction. Its whole support includes both source occurrences
and lies within radius four; the core alone lies within radius three.

The theorem `ExceptionalCore.overlap_supply` fills the next-centre and
joint closing fields for **core readings**, conditional on classification.
The close field for **certified reductions** is still open. The results
below construct the actual dual rotation and exclude both core collisions
and extra ambient core edges in the minimal regime. The full eleven-port
cyclic boundary, colouring repair, source zero-charge classification and
transport of the published observations remain explicit obligations.
The ledger remains 633 coverage entries and 629 original certificate
dependencies.

Run `lake build kernelExceptionalOverlap` with the prepared dependencies.
Its dependency audit excludes complete Four Colour endpoints and original
catalogue rank certificates. See the
[source and proof explanation](../../tools/fourcolor/near-linear/README.md#the-exceptional-overlap-and-the-d1774-core),
[source check](../../tools/fourcolor/near-linear/exception-source-audit.json)
and [kernel measurements](../../tools/fourcolor/near-linear/exception-measurements.json).


## Exceptional core: orientation, injectivity and collisions

`ExceptionalCoreOrientation` transports every source core corner to an
actual facial corner. `ExceptionalCoreLocalInjectivity` derives local
injectivity from consecutive rotation powers and the actual ambient degree.
`ExceptionalCoreCollision.source_core_alternative` consumes two aligned
source occurrences and proves: the core reading is injective, or there is
an actual nonfacial triangle within radius two of the first centre. Its
three-edge walk is a cycle. Four possible unordered collisions are checked
against the decoded core; a common flanking-corner law handles the geometric
exclusions using the retained source context.

This supplies the collision alternative without assuming a full embedded
configuration. The minimal-map consumer below now excludes the collision
branch using the established singleton-cut theorem. Inducedness, eleven-port
boundary completion, repair and zero-charge classification remain open.
No coverage entry or certificate dependency is removed.

Replay with `lake build kernelExceptionalEmbedding`. The dependency audit
checks the actual source consumer, facial transport, local injectivity and
collision laws, allowing only the standard axioms and excluding complete
Four Colour endpoints and original catalogue rank certificates. See the
[mathematical account](../../tools/fourcolor/near-linear/README.md#facial-transport-and-the-collision-alternative)
and [measurements](../../tools/fourcolor/near-linear/embedding-measurements.json).

## Exceptional core: collisions excluded in the actual minimal dual

`ActualDualRotation` constructs the simple facial dual using the original
darts, edge reversal and face permutation. Unique shared primal edges give
its faithful simple-graph backing. The graph is exactly the quotient-face
dual used by the coverage scaffold, with cyclic vertex rotations and
triangular faces proved from the original cubic rotation.

`MinimalExceptionalEmbedding.triangle_facial` consumes the existing
singleton-cut classification: in a graph-backed vertex-minimal Tait
counterexample, a dual triangle crosses three edges incident with one primal
vertex. The new actual-rotation bridge makes that triangle facial in one of
its two orientations. This contradicts the explicit nonfacial triangle
produced by any exceptional core collision.

`MinimalExceptionalEmbedding.source_core_injective` therefore derives an
injective core homomorphism from two aligned actual exceptional occurrences.
It uses their joint rotation and degree information; injectivity is not an
input. The inducedness theorem below now excludes extra ambient core edges.
The eleven-port ring, source supply from final charge, and the complete
repair contract remain separate obligations. Counts stay 633/629.

Replay with `lake build kernelExceptionalDual`. Its twelve-root audit checks
the source consumer, the actual rotation bridge and the singleton-cut proof
chain, allowing only standard axioms and excluding complete Four Colour
endpoints and original catalogue rank certificates. See the
[account](../../tools/fourcolor/near-linear/README.md#collision-elimination-in-the-actual-minimal-dual)
and [measurements](../../tools/fourcolor/near-linear/minimal-embedding-measurements.json).

## Exceptional core: exact induced adjacency

`ExceptionalCoreInduced.source_core_induced` proves that two aligned actual
exceptional occurrences in the minimal facial dual preserve and reflect
every core edge. Together with the preceding injectivity theorem, this
gives an induced realization of the eight-vertex core in the actual map.

Two uniform laws do the work. `FacialPatchInduced.corner_chain_successor`
proves that a proper interval of a cyclic vertex rotation has no additional
facial corner between its entries. If all ambient triangles are facial,
the source star therefore reflects adjacency between its neighbours.
`FacialPatchInduced.reflects_of_short_paths` extends that local reflection
to any injective patch with paths of length at most three, provided ambient
four-cycles have a diagonal. The existing minimal four-cycle classification
supplies that last hypothesis for the same actual dual.

Kernel checks establish that all D1774 core stars are proper intervals and
that the core has diameter at most three. The source consumer then applies
the shared geometric laws; it does not enumerate ambient maps or use an
original rank certificate. The boundary construction and conditional
colouring reconstruction are supplied below. Compatible colouring repair,
strict reduction and supply from zero-charge classification remain open.
Counts stay 633 coverage entries and 629 original certificate dependencies.

Replay with `lake build kernelExceptionalInduced`. The nine-root audit
requires the interval, short-path, triangle and four-cycle arguments in the
source consumer's dependencies, allowing only standard axioms. See the
[account](../../tools/fourcolor/near-linear/README.md#induced-core-from-facial-intervals-and-short-paths)
and [measurements](../../tools/fourcolor/near-linear/induced-measurements.json).

## Exceptional boundary: shared ports and exact colouring reconstruction

`ExceptionalBoundaryOccurrence.sourceHom` constructs all nineteen vertices
and every edge of the eleven-port free completion in the actual minimal
facial dual, starting from the two aligned exceptional occurrences.
`FacialStarCompletion.across_edge` proves the uniform geometric seam law:
the neighbour preceding an edge at one endpoint is the neighbour following
its reverse at the other endpoint. Eight applications make all shared
boundary readings agree. Full cyclic core stars are preserved and cover
every ambient edge incident with the core.

Inducedness and rotation injectivity exclude boundary ports from the core.
Different boundary labels may have the same ambient image. Consequently
the colouring contract uses one exterior assignment for all eleven ports,
retaining every equality caused by those identifications.

`PatchBoundaryGluing.reconstruct` is a general graph-colouring gluing theorem.
`ExceptionalBoundaryReconstruction.reconstruct` consumes the actual geometry:
a proper completion colouring agreeing with a proper exterior assignment
gives a genuine colouring of the whole dual, fixing the entire exterior.
`extension_iff` proves the converse as well. This is exact boundary semantics
for a fixed exterior assignment; the statement allows any colour type.

Existence of a compatible completion colouring, or a justified Kempe repair
reaching one, is still open for this consumer. So are strict reduction,
zero-charge classification and the integrated coverage branch. The result
removes no additional certificate or coverage entry; counts remain 633/629.

Replay with `lake build kernelExceptionalBoundary`. The fourteen-root audit
checks actual source construction, inducedness, complete star coverage and
the generic reconstruction consumer, excluding complete Four Colour
endpoints and original rank certificates. See the
[account](../../tools/fourcolor/near-linear/README.md#eleven-port-completion-and-exact-reconstruction)
and [measurements](../../tools/fourcolor/near-linear/boundary-measurements.json).

## Exceptional boundary: complete finite repair

`ExceptionalRepairCertificate.repair` proves that every proper zero-sum
eleven-port trace admits compatible repair to an actual D1774 colouring.
The certificate checks 7,381 trace representatives and 93,665 unsigned
exterior-skeleton cases. Terminal witnesses satisfy all forty-three source
edges. Every other step retains whole exterior chords and strictly decreases
the repair rank. The reusable soundness theorem quantifies over every
Kempe-closed exterior predicate.

`GraphTraceAlignment.align` aligns the entire boundary by one colour
translation. `ExceptionalRepairReconstruction.reconstruct` then invokes the
proved actual graph gluing theorem. Actual exterior Kempe closure and an
initial proper exterior trace remain explicit hypotheses; coincident boundary
images must still receive equal colours.

This is a complete finite repair check, not a case-free reduction family or
a new coverage theorem. The full finite replay took 5,964 seconds. The
twelve-root audit found only standard axioms and no complete Four Colour or
original catalogue rank-certificate dependencies. Counts remain 633/629.

Replay with `lake build kernelExceptionalRepair`. With its finite artifacts
already prepared, `lake build kernelExceptionalRepairConsumer` replays the
alignment, actual reconstruction and dependency audit. See the
[account](../../tools/fourcolor/near-linear/README.md#complete-exceptional-boundary-repair)
and [measurements](../../tools/fourcolor/near-linear/exceptional-repair-measurements.json).

## Exceptional source: compositional construction and contraction

`ExceptionalConstruction` identifies D1774 with a program of nine Y and eight
H operations, preserving all dart permutations, cyclic stars and ordered
boundary traces. The established configuration compiler proves its source
embeddability and produces an exactly checked local degree query.

`KempeRepairContract.reducible_of_repair` converts all-proper-trace repair into
the repair contract of any valid contraction. The source has a checked
one-edge contract. `ExceptionalConstructionRepair.not_fitted` excludes its
compiled query in a reference minimal counterexample through actual contract
colouring, exterior closure and reconstruction.

`ExceptionalQueryReading.actual_fitted` now derives that query fit from the
retained exceptional overlap. `ActualDualContract.singleton_colorable` supplies
the initial one-edge contract colouring directly from graph-backed vertex
minimality, on the exact dual map used by the query. `ExceptionalLocalRepair`
now completes exterior embedding and reconstruction in that same domain using
local kernel faithfulness. Zero-charge classification and geometric supply
remain open. No additional coverage entry or certificate dependency is removed.

Replay with `lake build kernelExceptionalConstruction` using the prepared
repair artifacts. Its seventeen-root audit allows only standard axioms and
excludes complete Four Colour endpoints and original catalogue ranks. See the
[account](../../tools/fourcolor/near-linear/README.md#constructed-source-local-query-and-valid-contraction)
and [measurements](../../tools/fourcolor/near-linear/construction-measurements.json).

## Actual contract witnesses from a smaller planar map

`MinimalSingletonContract.one_zero` uses the existing strict two-vertex
adjacent-pair reduction. Vertex minimality colours its smaller planar cap;
the resulting deleted-graph colouring extends to a conserved field on the
original map, with exactly the selected edge zero.

`ConservedContract.of_conserved` integrates the field into a face assignment,
preserving its value on every edge. Its exact zero set is the contract, and
every other edge remains proper. `ContractTransport` carries both the actual
assignment and the contracted edge list through exact hypermap relabelling.
`ActualDualContract.map_eq_source_relabel` proves equality of all three
permutations between the original source map and the actual facial-dual query
map. Consequently every selected dual dart has a genuine initial singleton
contract colouring in the graph-backed minimality regime.

This is a starting witness for local repair, not a proper colouring of the
whole original map. The local embedding consumer below now supplies exterior
closure and applies the checked D1774 repair. Classification and geometric
coverage remain open. The reference and graph-backed minimality definitions
are not identified by this result.

Replay with `lake build kernelMinimalSingletonContract`. The twelve-root audit
requires the smaller-map, singleton-zero, face-potential and relabelling
dependencies. It excludes complete Four Colour endpoints, original catalogue
certificates, the D1774 finite repair and reference minimal contract-colouring
theorems. Only standard axioms occur. See the
[receipt](../../tools/fourcolor/near-linear/minimal-singleton-contract-measurements.json).

## Local embedding closes the actual exceptional overlap

`ExceptionalLocalRepair.aligned_not_in_minimal` excludes the two aligned
exceptional X occurrences in the actual vertex-minimal counterexample domain.
The proof derives one explicit preembedding from the completed cyclic stars,
proves its disk injective using local kernel identity and edge reflection,
supplies the singleton contract colouring, and reconstructs an ordinary
colouring with the checked D1774 repair. Boundary-face identifications remain
permitted and are retained throughout.

`FaithfulKernelEmbedding` and `InjectiveEmbeddedRepair` isolate the sufficient
local geometric contract from the reference embedding proof. The final
`overlap_supply` theorem fills the second-centre and closing fields of the
coverage scaffold while retaining zero-charge classification as an input.
The D1774 finite repair remains; no coverage entry or original configuration
certificate is removed.

Run `lake build kernelInjectiveEmbeddedRepair`, then
`lake build kernelExceptionalExterior`.
The 29-root audit checks only standard axioms and excludes complete Four Colour
endpoints, original rank certificates and the global embedding/minimality
shortcuts. See the
[account](../../tools/fourcolor/near-linear/README.md#actual-exceptional-closing-law-through-local-embedding)
and [measurements](../../tools/fourcolor/near-linear/exceptional-exterior-measurements.json).

## Actual discharging rules and flat-neighbourhood pruning

`NearLinearRuleData` decodes all 84 oriented rules at the pinned source
revision, preserving degree intervals and cyclic gaps. `NearLinearCharge`
interprets them as actual graph occurrences. Every observed vertex lies
within radius two of both endpoints, and each rule requires a degree-five
vertex. Thus any flat centre of degree above six has a degree-five vertex
within radius two. Two distinct flat degree-eight centres have combined
external net charge exactly forty; their mutual transfer cancels.

`ExceptionalFlatCharge.overlap_supply` consumes the five-free exclusion in
the actual minimal-map domain and retains classification of the surviving
cases as an explicit input. It reuses the completed exceptional closing law.
No new configuration or coverage dependency is removed.

Run `lake build kernelNearLinearRuleData`, then
`lake build kernelNearLinearCharge` with the exceptional exterior artifacts
prepared. Source fidelity is independently checked by
`tools/fourcolor/near-linear/audit_discharging_sources.py` from the repository
root. See the [source and charge account](../../tools/fourcolor/near-linear/README.md#actual-discharge-and-a-first-classification-prune).

## Exact matching of the discharging rules

`RuleTraversal` transports source flip/rotation programs through actual
occurrences. `RuleTraversalData` checks all 638 vertex traces for the 84
pinned rules, each of length at most seven. `RuleMatcher` proves rooted
uniqueness and soundness/completeness of the executable full candidate check.
Its computed charge agrees with `NearLinearCharge.finalCharge` and feeds the
exact shared boundary budget for two flat degree-eight centres.

With `kernelNearLinearRuleData` prepared, run `lake build kernelRuleTraversal`
once, then `lake build kernelRuleMatcher`. The latter replays the generic
matcher and its dependency audit without repeating the finite trace check.
The 42-vertex experiment’s flatness remains program evidence; a local
rule-pair witness in its rotation is certified by the next target. Neither
is complete classification or coverage. See the
[account](../../tools/fourcolor/near-linear/README.md#exact-rooted-matching-and-a-concrete-joint-view-test)
and [measurements](../../tools/fourcolor/near-linear/rule-matcher-measurements.json).


## Shared charge-rule geometry

`RulePairDiamond` combines two actual pinned-rule readings around the same
six-valent vertex. Their five prescribed turns force a sixth; triangular
closure exposes the mixed-diamond face pattern. `ActualRulePairDiamond`
transports it to the original cubic map and consumes the existing strict
thirteen-to-five replacement and colouring reconstruction. Its
`right_check_false` excludes this joint rule combination in graph-backed
vertex minimality under explicit degree-five/six guards.

The same five-turn construction at a degree-five shared vertex identifies
its endpoint corners. `identified_corner` preserves that equality and
`pentagonal_of_checks` exposes the all-pentagonal diamond when the remaining
outer corner has degree five. The actual consumer invokes the twelve-to-four
replacement. `surviving_pair_degrees` combines both branches: in vertex
minimality a surviving pair with a degree-five first sender must have shared
degree five and remaining-corner degree six. No global classification premise
is assumed. `RulePairCollisionExample` certifies this second branch's local
hypotheses in the same finite rotation and consumes the uniform theorem.

`RulePairExample` certifies a nonempty instance in the saved finite rotation;
its flat charge and spherical construction remain separate program evidence.
`RulePairDiamondAudit` requires actual reconstruction dependencies and rejects
original catalogue certificates, the D1774 certificate and complete Four
Colour endpoints. The shared diamond profile remains.

Prepare the finite example with `lake build kernelRulePairExampleData`, then
run `lake build kernelRulePairDiamond` with the existing rule data, traversal
data and both diamond artifacts prepared. The
[account](../../tools/fourcolor/near-linear/README.md#two-charge-rules-force-a-shared-geometric-reduction)
and [measurement](../../tools/fourcolor/near-linear/rule-pair-diamond-measurements.json)
state the exact scope. Full surviving-profile classification remains open.

## Shared rule readings constrain the remaining charge

`RulePairCharge` handles part of the shared-five/outer-six residual. When
the second sender has degree six and the receiver has degree at least seven,
the two readings glue into the complete oriented rule `006_1`. All twenty
directed edges and fifteen turns come from the two original readings; the
identified corner is retained. `GeometryCover` separates this finite pattern
cover from agreement of the actual vertex readings and their degree bounds.

The larger rule also contains `002_2` at the same marked edge. Together with
the original `004_1`, these are three distinct one-unit contributions. A
separate endpoint lemma for the pinned rules excludes reverse transfer from
degree at least seven to degree at most six, so the three-unit bound is net.

`ActualRulePairCharge.third_and_charge` first uses the two existing diamond
reductions to obtain the residual degree profile in actual vertex minimality.
Its `flat_remainder` consumer shows that a flat degree-eight receiver has at
most seventeen units of net supply from the rest of the graph, since its
total required supply is twenty. Other incoming and outgoing transfers are
retained in this exact remainder. No independent-spoke assumption is made.

`RulePairChargeExample` supplies a nonempty instance in the saved 42-vertex
rotation. The third rule and net bound are derived from the general theorem.
Its zero final charge and exact seventeen-unit remainder remain independent
program checks. Build `kernelRulePairCharge` after the preceding rule-pair
artifacts. The dependency audit requires both actual reduction consumers and
excludes the original catalogue certificates and full Four Colour endpoints.

This adds a joint constraint for classification; it does not prove that all
flat centres contain this pair. The complete proof retains 633 coverage
entries and 629 original configuration certificate dependencies. See the
[measurements](../../tools/fourcolor/near-linear/rule-pair-charge-measurements.json).

## A paired budget retains both sender choices

`RulePairBudget.joint_bound` covers both degrees allowed for the second
sender. The first edge supplies at least four net units. A degree-six second
sender supplies at least three through the glued rule; a degree-five sender
supplies at least four through the two-unit rule `001` and its triangle
subpattern. The joint bound is therefore seven or eight, respectively.
Actual cyclic order proves the senders distinct before the contributions
are added. `Subpattern` transports complete edges and turns to the smaller
rules while retaining their actual vertex readings and degree requirements.

`ActualRulePairBudget` obtains the surviving profile through the two diamond
reductions, then applies the common seven-unit bound. Its `flat_remainder`
shows that at most thirteen net units remain outside the pair at a flat
degree-eight centre. Every other signed transfer remains in the sum.
The supplied pair is still a hypothesis; no global occurrence supply is
assumed or proved here.

`RulePairBudgetExample` checks both sender branches in the same finite
rotation and consumes the uniform theorem. Total flat charge for the
degree-six example is independently computed, not certified by this example
module; the degree-five example is not flat. Run `lake build kernelRulePairBudget`
after the preceding rule-pair artifacts. The twenty-root audit requires both
diamond reconstructions and excludes original catalogue certificates, D1774
repair and complete Four Colour endpoints. Coverage remains 633 entries and
629 original certificate dependencies. See the
[paired-budget measurements](../../tools/fourcolor/near-linear/rule-pair-budget-measurements.json).

## Changing the reduction edge removes a residual branch

`RulePairResidual.right_mixed` reads a different edge of `rule004_1`:
from its shared vertex to the remaining outer corner. If these have degrees
five and six and the sender has degree five, the two prescribed turns give
a degree-five vertex on each flank. This is precisely the existing mixed
diamond pattern. No new finite colouring certificate is introduced.

`ActualRulePairResidual.not_second_five` combines this observation with the
previous surviving-profile theorem and the strict thirteen-to-five
replacement. Consequently `second_degree_six` determines the remaining
sender degree. `forced_third` now obtains the larger `006_1` occurrence and
its net charge without requiring that degree as an input. The generic
eight-unit budget is still valid, but its degree-five branch is excluded
in the actual minimal-map consumer.

The finite degree-five budget instance also consumes this geometric law.
Build `kernelRulePairResidual` after the paired-budget artifacts. The
seven-root audit requires the actual reconstruction and excludes the full
Four Colour theorem, original configuration certificates and D1774 repair.
This closes one local degree branch; it does not supply an aligned pair
at every flat centre. Catalogue counts remain 633/629. See the
[residual measurements](../../tools/fourcolor/near-linear/rule-pair-residual-measurements.json).

## A chain repair selected by a surviving whole neighbourhood

`NearLinearChainData` identifies `D0006` with classical configuration 7, including
the whole reference construction map, every cyclic star and its ordered ring.
It proves that one actual boundary-triangle subdivision turns `D0004` into
`D0006`. `NearLinearChainRepair` then reuses `BoundaryTriangleRepair.repair`:
the retained configuration-7 certificate covers all proper nine-port traces,
and the same joint split law supplies every proper eight-port input for D0004.
No new rank or terminal-colouring table is needed for the smaller source piece.

The concrete `NearLinearChainExample` retains all thirteen source vertices in
a 42-vertex graph. All five internal cyclic stars are complete. The checked
occurrence covers every ambient edge touching the interior, so
`PatchBoundaryGluing.reconstruct` applies. `repair_actual` consumes the new
repair and reconstructs an actual graph colouring, with exterior Kempe closure
and a proper initial exterior trace left explicit. It is not an unconditional
colouring or strict-reduction theorem for arbitrary occurrences.

The motivating finite experiment has adjacent flat centres of degrees eight
and seven, no obstructing short cycle, and no mixed or pentagonal diamond core
in their radius-two union. Those whole-map properties remain independent
program checks. The Lean proofs certify source geometry, the repair transfer
and its concrete reconstruction consumer.

Replay with `lake build kernelNearLinearChain`; the
[measurement record](../../tools/fourcolor/near-linear/chain-measurements.json)
includes source pins, independent replay and the dependency audit. Only classical
configuration 7 supplies a rank certificate. The complete assembly retains
633 coverage entries and 629 original certificate dependencies. The next
obligations at that checkpoint were general recognition, the actual
exterior/strict-reduction bridge, and coverage of remaining neighbourhood profiles.

## The chain as an actual local reduction

`NearLinearChainConstruction` builds the exact D0004 disk with six Y steps
and five H steps. Its 56 darts, cyclic stars and eight ordered boundary ports
are checked against the source. `NearLinearChainContract` transports the
shared repair onto that disk and proves a concrete internal singleton
contract valid.

`NearLinearChainOccurrence` turns a graph homomorphism with five complete
core rotations and degrees into a preembedding. Core vertices must be distinct,
and boundary vertices must stay outside the core. Boundary vertices may
identify with each other. Facewise injectivity supplies a faithful kernel;
the shared kernel-to-disk theorem gives the disk injection.

`ActualChainReduction.colorable` consumes this occurrence in the graph-backed
vertex-minimal domain. The existing strict two-vertex reduction supplies a
contract colouring. The actual planar exterior supplies Kempe closure, and
`InjectiveEmbeddedRepair.colorable` reconstructs the complete colouring.
`not_in_minimal` excludes the occurrence. The caller supplies geometry alone,
with no initial-colouring or exterior-closure assumption.

`ChainReductionExample` certifies this geometric contract on the retained
42-vertex example, including a cyclic triangular rotation. It does not assert
minimality or kernel-certified global planarity of that example.

Replay with `lake build kernelChainReduction`. The
[receipt](../../tools/fourcolor/near-linear/chain-reduction-measurements.json)
and `ChainReductionAudit` distinguish this completed local consumer from the
remaining occurrence-supply theorem. The only original rank certificate is
configuration 7. No new table or uniform repair scheme is introduced, and the
complete assembly still retains 633 coverage entries and 629 original
configuration certificate dependencies.

## Recognizing the chain from a degree word

`ChainFanRecognition.not_in_minimal` recognizes the chain on the actual dual
from a degree-six centre with four consecutive neighbour degrees `5,6,5,5`.
The rotation walk supplies its three core triangles. `ChainCoreReading`
derives core injectivity and excludes extra core edges using the facial
triangle property of the minimal domain. `ChainCoreCompletion` extends the
five core stars and identifies both readings of every shared outer corner.
Its thirteen source images, including the eight boundary ports, lie within
radius two of the original centre.

`ChainCoreOccurrence` derives the full occurrence contract, allowing boundary
ports to coincide outside the core. `ActualChainRecognition` passes this
constructed occurrence to `ActualChainReduction`, which supplies the initial
colouring from strict two-vertex descent and reconstructs the original
colouring through the shared repair. No caller-supplied injectivity,
boundary completion, starting colouring or exterior closure is needed.

`ChainRecognitionExample` starts at directed edge `(39,28)` of the retained
42-vertex graph. The degree word, all five core images and all thirteen
reconstructed source images are checked. Replay with
`lake build kernelChainRecognition`; its 26-root audit retains only classical
configuration 7 as a rank certificate and excludes complete Four Colour
endpoints. The [receipt](../../tools/fourcolor/near-linear/chain-recognition-measurements.json)
records the exact hypotheses. Deriving this degree word or another reduction
from every surviving joint charge profile remains open. This recognition
result removes no catalogue entry or additional original certificate.

The continued charge-rule recognizer in
[RuleChainRecognition.lean](MettapediaFourColor/RuleChainRecognition.lean)
completes a chain from the retained degree prefix `5,6,5` and one further
five-valent neighbour. The actual minimal-map consumer uses the established
strict reduction and reconstruction; the whole patch stays within radius four
of the rule receiver. `lake build kernelChainBoundary` checks the general law,
a concrete example crossing the original radius-two view, and its dependency
audit; see the [kernel receipt](../../tools/fourcolor/near-linear/chain-boundary-measurements.json).
The [program receipt](../../tools/fourcolor/near-linear/chain-boundary-audit.json)
separates the example's flatness and global geometry checks from its Lean
recognition theorem. This is a new profile exclusion, with no coverage-count
or configuration-certificate saving.

## One fan-completion law for two degree profiles

[ThreeTriangleFan](MettapediaFourColor/ThreeTriangleFan.lean) separates the
three-triangle geometry from its prescribed degrees. A proper cyclic interval
makes the five core vertices distinct; the facial-triangle property excludes
extra core edges. [FanBoundaryScheme](MettapediaFourColor/FanBoundaryScheme.lean)
then completes full stars with a parameterized number of ports. Each port has
one defining observation, and the triangular rotation law identifies its
other reading across a shared edge. This constructs one joint boundary map,
including every source edge and full core rotation.

Both `ChainCoreCompletion` and `ExtendedChainCompletion` consume this law.
At a degree-six centre their consecutive neighbour words are respectively
`5,6,5,5` and `5,6,6,5`. The first constructs D0004's eight-port interface;
the second constructs D0006's nine-port interface. The source bridges retain
all edges, prescribed core degrees, ordered ports and cyclic turns. Boundary labels may
coincide outside the induced core.

[ActualExtendedChainReduction.not_degree_word](MettapediaFourColor/ActualExtendedChainReduction.lean)
excludes the second word in an actual graph-backed vertex-minimal
counterexample. The proof constructs the occurrence, obtains a singleton
contract colouring by strict two-vertex descent, and reconstructs through the
existing configuration-7 repair and the same planar exterior. No initial
colouring or boundary-completion assumption is supplied by the caller.
`ExtendedChainExample` checks all fourteen reconstructed images in the
retained 162-vertex rotation, within radius two of centre 48.

With the existing chain and finite-geometry artifacts prepared, replay
`lake build kernelChainRecognition`, then `lake build kernelExtendedChain`.
The latter audit checks both actual reduction consumers and their common
completion dependency; see the [receipt](../../tools/fourcolor/near-linear/extended-chain-measurements.json).
This shares the geometric argument and adds a usable recognition pattern.
It proves neither reducibility for every degree profile admitted by a scheme
nor supply of one of these two profiles in every flat neighbourhood. The
complete assembly remains at 633 coverage entries and 629 original
configuration certificate dependencies.

## A joint rule fan supplies a second centre

[RuleFanSupply](MettapediaFourColor/RuleFanSupply.lean) reads source rules
`002_2` and `003_2` on the same directed edge. At a degree-six sender, with
the next neighbour after the receiver of degree five, cyclic closure fixes
the neighbour word
`[receiver,5,5,a,b,5]`. One argument gives three alternatives:

- `a=5` exposes the mixed diamond, independently of `b`;
- `a=6,b=5` supplies the eight-port chain;
- `a=6,b=6` supplies the nine-port chain.

[ActualRuleFanSupply](MettapediaFourColor/ActualRuleFanSupply.lean) consumes
all three actual reductions and their colouring reconstructions. Minimum
face size supplies the lower degree bounds. A surviving fan must therefore
have `a>=6` and (`a>=7` or `b>=7`). Cyclic injectivity proves that this higher-degree
vertex differs from the receiver; it is within radius two of the receiver.
If that ball is flat with degrees at most eight, the second centre is flat
and has degree seven or eight.

`RuleFanSupplyExample` checks both complete source-rule matches in three
places of the retained 162-vertex triangulation, exercising all alternatives
and constructing both complete chain interfaces. Replay with
`lake build kernelRuleFanSupply`, after preparing the preceding rule, chain
and finite-geometry artifacts. The
[receipt](../../tools/fourcolor/near-linear/rule-fan-supply-measurements.json)
records the dependency audit and independent program checks.

This is a geometric supply theorem for a guarded rule profile. Initial
supply of that profile and closure of all subsequent overlaps remain open;
following higher-degree centres is not a terminating reduction by itself.
The shared diamond profile and classical configuration-7 certificate remain.
No coverage entry or additional complete-assembly certificate disappears.

## Exact wheel colourings and their cyclic histories

[D3009Construction](MettapediaFourColor/D3009Construction.lean) certifies the
complete source as eleven Y and eight H operations, including all cyclic
stars and the ordered thirteen-port interface.
[WheelColouring](MettapediaFourColor/WheelColouring.lean) gives an exact witness
equivalence: boundary colouring, shared centre colour and cyclic rim choices.
[WheelColouringGSLT](MettapediaFourColor/WheelColouringGSLT.lean) proves that
these choices are exactly closed operational routes, at every width at least
two. Its splitting law retains the shared centre and both endpoint colours.

[D3009Colouring](MettapediaFourColor/D3009Colouring.lean) consumes the uniform
law through an exact graph isomorphism and preserves the construction's full
boundary trace. The accompanying example has compatible sectors that produce
an actual colouring, and a proper boundary assignment where each sector is
inhabited but cyclic closure fails. This isolates the need for joint choices.

Replay `lake build kernelWheelColouring`. The
[receipt](../../tools/fourcolor/near-linear/wheel-colouring-measurements.json)
separates the nineteen audited roots from the
[finite exploration](../../tools/fourcolor/near-linear/wheel-repair-probe.json):
widths five, six and seven have no survivors in the independent full-pairing
repair computation. The latter is not a kernel certificate. Compatible
exterior repair, strict reduction and wider geometric coverage remain open;
the complete assembly stays at 633 coverage entries /629 original certificates.


## A checked repair of the failed wheel closure

[WheelSeedRepairChecked](MettapediaFourColor/WheelSeedRepairChecked.lean)
repairs the specific boundary `0101010101013` from `D3009ColouringExample`.
For every Kempe-closed exterior containing its trace, it produces an accepted
trace with a genuine D3009 colouring. The same witness closes the two GSLT
sectors and is realized by the exact Y/H construction.

The retained certificate has one repair state and eight terminal colourings,
with a supplied answer for each of the 132 unsigned exterior pairings.
Three-chord exchanges are allowed and checked; necessity of those moves is
not asserted. `KempeMaskCertificate.entries_eq` also now certifies the cached
enumeration through twelve active ports once for all its consumers.

Replay `lake build kernelWheelSeedRepair`. The
[receipt](../../tools/fourcolor/near-linear/wheel-seed-repair-measurements.json)
separates this checked trace from the complete finite discovery computation.
The complete thirteen-port certification is now supplied by
`WheelRepairChecked`. `WheelFamilyChecked` connects it to the existing disk
geometry, actual exterior closure and strict-reduction consumer.
Coverage and original certificate counts remain 633 /629.

## Alternating-cap entry and actual reconstruction

[StripAlternatingEntry](MettapediaFourColor/StripAlternatingEntry.lean)
repairs the three R0 inputs by the same joint-anchor selector.
[StripAlternatingGate](MettapediaFourColor/StripAlternatingGate.lean) supplies
two shared continuations. The computed sixteen-entry source relations in
[StripSourceDecision](MettapediaFourColor/StripSourceDecision.lean) have a
uniform interpretation theorem preserving the common colouring witnesses.

[StripAlternatingReconstruction](MettapediaFourColor/StripAlternatingReconstruction.lean)
reconstructs the whole ambient graph under exact occurrence, full-star,
exterior-embedding and admitted initial-colouring hypotheses. It proves that
the exterior is strictly smaller. Automatic input supply, preservation of
the intended embedded-map class and independent geometric supply remain open.
Together with the earlier cap repairs, twelve of the fifteen displayed
inputs are repaired; three R3 inputs remain.

Replay the entry and its eighteen-root audit with:

```sh
lake build kernelAlternatingEntry
lake build kernelAlternatingWitnesses
```

The [receipt](../../tools/fourcolor/near-linear/alternating-cap-measurements.json)
records 141.160 frontend seconds with prebuilt dependencies and 24,398 source
bytes. No matching, strategy or colouring-witness table is added. Coverage
and original-certificate counts remain 633 and 629.


## A hole move can split the correction into two components (29 October)

`HoleComponentSurgeryExample.lean` uses the existing fifteen-vertex straight
strip sphere and one complete partial colouring. Move the hole from the
pentagonal cap to its degree-six neighbour, then switch the zero/one
component through the old hole. The same final field is obtained by two
old-star component switches, the same hole exchange, and two correction
switches at the new star. The correction components are
`{0,6,7,11}` and `{2}` in native vertex numbers. Lean proves that one
zero/one component switch cannot replace these last two switches.

This rejects a one-correction bound for that exact surgery rule. It does
not exclude other factorizations, colour pairs or successful strip repair.
The exterior has degree-four vertices and is not a minimal-counterexample
obstruction. The graph, degree profile, both compatible physical paths and
actual components are checked together. The audit has ten roots and
11,503 declarations, uses standard axioms and no original repair
certificates or completed Four Colour theorem. The
[independent replay and kernel receipt](../../tools/fourcolor/classical/hole-component-surgery-measurements.json)
record five actual component switches and two hole exchanges.
The complete ledger remains **633 / 533 / 32**; uniform strip finishing is open.

## A partial-wheel quotient can exclude every reconstructible colouring (29 October)

[PartialWheelSourceObstruction](MettapediaFourColor/PartialWheelSourceObstruction.lean)
gives an actual sixteen-vertex spherical triangulation containing a
degree-seven hub with four consecutive degree-five petals. The other
three hub neighbours have degrees five, eight and six. Collapse the fan
core together with four independent exterior hats into one connected
cluster. Its exact eight-vertex quotient is a subgraph of an explicitly
embedded smaller spherical triangulation, with 36 rather than 84 darts.

Every colouring of the quotient forces two retained ports equal. The
target fan requires them different if the collapsed hats stay equal.
Thus **no choice of source colouring** reconstructs the target while
retaining that exterior. Both graphs have explicit proper colourings;
neither the Four Colour theorem nor original repair certificates are used.

This rejects that quotient operation with its imposed exterior equality.
It does not reject fan repair allowing exterior changes which split the
hats, or a different smaller source. The exterior has minimum degree
three, so this is not a minimal-counterexample obstruction. The
[kernel and independent replay receipt](../../tools/fourcolor/classical/partial-wheel-source-measurements.json)
checks the rotations, exact quotient, connected fibres, native degrees
and universal source-colouring contradiction. The audit has 26 roots
and 11,432 declarations. The complete ledger remains **633 / 533 / 32**.

## A facial five-star permits at most one correction (29 October)

[HoleBatchTransport](MettapediaFourColor/HoleBatchTransport.lean) proves a
uniform identity for arbitrary batches of actual Kempe components of a
pair containing the moved colour, across a valid unique-colour hole
exchange. The source batch is constructed from
the target batch, and preserves the same exchange. A correction batch then
gives exactly the target's complete partial field, including its exterior.
Every batch has a history of ordinary component switches on a finite graph.

If the new hole has a complete facial degree-five star, the correction is
empty or one actual component. The proof uses its cyclic geometry: the
possible attachment vertices away from the old hole are adjacent, so
proper colouring allows at most one attachment of the required colour.
The earlier degree-six example shows why that hypothesis matters.

[FiveStarBatchExamples](MettapediaFourColor/FiveStarBatchExamples.lean)
applies the law to the existing strip cap and fan petal, for every admitted
old field and target batch. A saved strip field requires a nonempty
correction. The audit checks 23 roots and 5,831 declarations, with standard
axioms and no original certificates or completed Four Colour theorem.
The [kernel and independent replay receipt](../../tools/fourcolor/classical/five-star-batch-measurements.json)
records all 26 batches in two physical fields and the degree-six negative
control. Replay the program check from the repository root with
`python3 tools/fourcolor/classical/audit_five_star_batch_transport.py`.

This is a transport law, not uniform family finishing or a termination
theorem. No additional repair dependency is removed; the complete ledger
remains **633 / 533 / 32**.

## Joint reconstruction for a paired fan (29 October)

[FanDominoRepair](MettapediaFourColor/FanDominoRepair.lean) and
[PairedFanReconstruction](MettapediaFourColor/PairedFanReconstruction.lean)
generalize the direct-colouring step of
[Winn's degree-seven reducer](https://doi.org/10.1002/sapm1937161159), Fig. 1.
There are `2m` consecutive petals, paired free ports and alternating hats.
The hub also meets three retained exterior vertices. All hats initially
have colour `U`; the end colours and every free-port colour differ from `U`.
The entire exterior field extends exactly when the two end colours differ
or their common colour occurs at a free port. Necessity allows every new
hub colour. Sufficiency constructs all petals jointly by an induction on
the path, without a table of colouring answers.

[FanSingleHatRepair](MettapediaFourColor/FanSingleHatRepair.lean) supplies a
second explicit reconstruction: when the free ports all have the fourth
colour, changing one hat breaks the forced alternation. The proof works
for any positive number of pairs, including either end hat.

For any positive number of pairs,
[FanMajorityBranch](MettapediaFourColor/FanMajorityBranch.lean) proves one
uniform repair branch. Including the two end-hat updates gives a block of
`2m+2` of the `2m+4` active ports, a strict majority. The existing
noncrossing-matching theorem therefore supplies an adjacent
whole component. Its update changes a free port or a hat, and the two joint
reconstructions apply. Exact trace alignment transports the complete witness
to an arbitrary exterior. A triangulated exterior disk supplies the closure
premise through `PlanarGraphBoundaryClosure.rotation_closed`.
This argument concerns direct reconstruction and one repair branch; it does
not reproduce the intermediate live sets of the D-closure computation.

[FanReconstructionNative](MettapediaFourColor/FanReconstructionNative.lean)
has degree-nine and degree-eleven consumers on spherical triangulations
with 17 and 22 vertices. Their exterior disk geometry supplies the majority
theorem's hypotheses. Separate explicit component switches change a free
port and a hat. Both original exterior fields fail direct extension, and
the changed complete fields reconstruct. The examples have minimum degree
four and are not minimal-counterexample exclusions. The planar-disk existence
consumer uses the complete graph-colouring relation; a claim about a specified
Kempe class requires its own closed reachable observation. The two explicit
consumer histories are proved.

[FanReconstructionAudit](MettapediaFourColor/FanReconstructionAudit.lean)
checks the load-bearing declarations against standard axioms and excludes
the completed theorem and original configuration certificates.
The [replay receipt](../../tools/fourcolor/classical/winn-fan-reconstruction-measurements.json)
also records an independent program check and three independently hostile
pair matchings for a proposed single-batch preparation of one mixed source.
There is also a separate program-checked spherical fixture where all 64
single-phase component updates miss direct extension and the proved branch.
Neither result is a trapped-class or fan-irreducibility claim. Replay it with
`python3 tools/fourcolor/classical/audit_winn_fan_reconstruction.py`.

Mixed free-port colours, the middle-colour branch, even-degree and one-six
variants, ambient quotient admissibility and a full fan oracle remain open.
No additional certificate dependency is removed. The complete assembly
remains **633 / 533 / 32**.

## Adaptive repair of a mixed fan source (29 October)

[FanMixedPairRepair](MettapediaFourColor/FanMixedPairRepair.lean) proves
case A(3) of [Winn's 1937 reduction](https://doi.org/10.1002/sapm1937161159)
through actual current components. For the ordered degree-seven source
`(2,1,2,0,1,0,3,0)`, an arbitrary exterior with a supplied spherical collar
reaches compatible reconstruction in at most three exchanges. Each later
component belongs to the updated entire colouring. Complementary-path
separation supplies the choices; no successful connection or independent
marginal field is assumed.

The argument either changes a separated free port immediately, or changes
one hat, then tests a new pair of components. A second separation permits
changing the other free port and restoring the first hat. Uniform terminal
path constructors reconstruct all five core vertices jointly. The result retains
both the actual history and equality with the entire final exterior.

[FanMixedPairNative](MettapediaFourColor/FanMixedPairNative.lean) supplies
three actual consumers. Two thirteen-vertex spheres exercise the two- and
three-exchange branches in the program replay. A twenty-six-vertex sphere
has minimum degree five. Their cone rotations supply ordered spherical
collars, and their exact graph isomorphisms transport reconstructed fields
to the original native graphs.

[FanMixedPairAudit](MettapediaFourColor/FanMixedPairAudit.lean) excludes
original configuration certificates, the complete theorem and nonstandard
axioms. The [independent replay receipt](../../tools/fourcolor/classical/winn-mixed-pair-repair-measurements.json)
checks the displayed rotations, complete fields, actual components and
whole-field reconstruction. Run
`python3 tools/fourcolor/classical/audit_winn_mixed_pair_repair.py`.

[FanEndMixedReconstruction](MettapediaFourColor/FanEndMixedReconstruction.lean)
contains the two shared terminal constructors, both consumed by the adaptive
proof. One permits arbitrarily many correlated tail hats after the changed
hat. The other prefixes a reset pair to any paired suffix once the first
free port has the end colour; the suffix free colours are unrestricted.
The restored-hat branch consumes the exact direct criterion. These replace
the finite terminal colouring templates. The corresponding tail invariants
and exchange selection at arbitrary widths are proved below.

This result closes one mixed source branch at degree seven. The later
source-assembly theorem below supplies its reflection and the remaining
degree-seven sources. Higher-degree and one-six sources, ambient quotient
admissibility and strict native reduction remain separate obligations.
There is no complete fan oracle or additional certificate credit. The
complete assembly remains **633 / 533 / 32**.

## Arbitrary-width end-mixed repair (29 October)

[FanEndMixedRepair](MettapediaFourColor/FanEndMixedRepair.lean) extends the
adaptive selection argument to every number of petal pairs `m ≥ 2`.
The exact source has equal end colours two, middle neighbour colour one,
all hats colour zero, first free port colour one, and every later free
port colour three. An actual spherical collar supplies a history of at
most three current-component exchanges and a complete reconstructed field
retaining the entire final exterior.

The width does not enter the exchange bound. Complementary-path separation
isolates the first hat and then the second free port from **all** other
boundary ports. In the separated-hat branch, distant hats may change
together; their actual correlated colours are accepted by the uniform
terminal constructor. The separated-free-port branch reconstructs an
arbitrary suffix. No fixed-width boundary table or favourable component
connection is assumed.

[FanEndMixedNative](MettapediaFourColor/FanEndMixedNative.lean) consumes this
same theorem on two native spheres: the prior twenty-six-vertex,
minimum-degree-five degree-seven example, and a seventeen-vertex
degree-nine example with six petals. The latter has minimum degree three;
it is a native geometric consumer, not a minimal-counterexample occurrence.
Both native graphs and their ordered collars have checked spherical
rotations and exact graph isomorphisms. The independent replay exercises
two and three exchanges respectively.

[FanEndMixedAudit](MettapediaFourColor/FanEndMixedAudit.lean) checks nine
roots and 20,729 declarations, excludes original configuration
certificates and the complete theorem, and permits only the standard
axioms. The [replay receipt](../../tools/fourcolor/classical/winn-end-mixed-repair-measurements.json)
records fresh compilation of all three modules in 20.021 seconds, source
and object hashes, and the independent whole-field replay. Run
`python3 tools/fourcolor/classical/audit_winn_end_mixed_repair.py`.

This is one source branch at unbounded width. Other binary free-port
words, even-degree and one-six variants, generic native quotient
admissibility, strict dart descent and the full fan oracle remain open.
It removes no further original certificate. The complete assembly remains
**633 coverage entries / 533 original certificates / 32 rules**.


## All-middle degree-seven repair (29 October)

[FanAllMiddleRepair](MettapediaFourColor/FanAllMiddleRepair.lean) proves
Winn's case A(5): the source `(2,1,2,0,1,0,1,0)` reaches compatible
four-petal fan reconstruction in at most six actual component switches.
The exterior is arbitrary subject to an actual ordered spherical collar
and the retained boundary-cycle edges. Each subsequent component belongs
to the current whole colouring. There is no successful-choice premise.

The proof first tests the connection between the two free ports. The
connected case changes the middle hat, then considers the two possible
connections from that hat. Each connection isolates a complementary
component by planarity. The separated case restores the middle hat and
uses the exact paired-path criterion. The nested alternatives are an
explicit forward reading of [Winn's reduction](https://doi.org/10.1002/sapm1937161159),
using his explanation of the bracket notation in *A Case of Coloration in
the Four Color Problem*, American Journal of Mathematics 59 (1937),
515–528. Twelve direct terminal constructions remain as finite base work;
this is a source law at degree seven, not an unbounded all-middle law.

[KempeComplementaryTransport](MettapediaFourColor/KempeComplementaryTransport.lean)
proves the joint transport used in one two-exchange branch. Swapping a
colour pair leaves the entire induced graph on a disjoint pair unchanged,
even when edges join the two supports. The identity on vertices transports
the actual connected component and preserves its full support. The repair
uses this theorem for the second exchange rather than assuming that an old
component remains available.

[FanAllMiddleNative](MettapediaFourColor/FanAllMiddleNative.lean) supplies
two native consumers: a fourteen-vertex pole cap of minimum degree four,
and the twenty-six-vertex sphere of minimum degree five. Their ordered
collars, spherical rotations and exact graph isomorphisms transport the
same complete final exterior to the native target. The smaller consumer
is not an admitted minimal-counterexample occurrence. Independent replay
uses one and five exchanges respectively, and a separate thirteen-vertex
internal-stage control checks the complementary two-exchange branch.

[FanAllMiddleAudit](MettapediaFourColor/FanAllMiddleAudit.lean) audits
twelve roots and 20,777 declarations. It requires the actual geometric
separation, complementary-component transport and joint reconstruction
in the dependency chain. It excludes original configuration certificates,
the complete theorem and a call to the earlier mixed-source repair.
Only the standard axioms occur. The
[replay receipt](../../tools/fourcolor/classical/winn-all-middle-repair-measurements.json)
records fresh compilation of all four modules in 31.114 seconds, source
and object hashes, and the physical whole-field controls. Run
`python3 tools/fourcolor/classical/audit_winn_all_middle_repair.py`.

The all-middle source is now closed at degree seven. Other source words
at larger widths, even-degree and one-six variants, generic native planar
quotients, strict dart descent and the complete fan oracle remain open.
There is no additional certificate credit. The complete assembly remains
**633 coverage entries / 533 original certificates / 32 rules**.

## One physical exchange for the constant-fourth source (29 October)

[FanConstantFourthRepair](MettapediaFourColor/FanConstantFourthRepair.lean)
proves an actual one-exchange repair for every positive number of petal
pairs. Its source has equal end colours two, middle neighbour colour one,
all hats colour zero and all free ports colour three. The conclusion
retains the entire final exterior and supplies a complete fan colouring.
It strengthens the earlier existence result to a physical history from
each specified source field.

The original spherical collar supplies both alternatives. If the
zero/one component of the first hat contains every hat, its path between
the first two hats separates the first free port from both ends in the
complementary colour pair. Otherwise, switching that hat component creates
a nonconstant binary hat sequence.
[FanHatTransitionRepair](MettapediaFourColor/FanHatTransitionRepair.lean)
uses one adjacent change to reset the whole paired path, at arbitrary
width. Both constructors read the correlated hats and free ports from
one complete field; no independent boundary choices are assumed.

[FanConstantFourthNative](MettapediaFourColor/FanConstantFourthNative.lean)
supplies degree-nine and degree-eleven consumers on seventeen- and
twenty-two-vertex native spheres. Their checked cone rotations supply
ordered collars. The independent replay exercises the two alternatives
and reconstructs by explicit formulas, without colouring search. These
examples have minimum degree four and are not minimal-counterexample
occurrences.

[FanConstantFourthAudit](MettapediaFourColor/FanConstantFourthAudit.lean)
checks fifteen roots and 20,585 declarations, with only standard axioms.
It excludes original configuration certificates, the complete theorem
and the earlier existence-based fan repairs. The
[receipt](../../tools/fourcolor/classical/winn-constant-fourth-repair-measurements.json)
records fresh compilation of all four modules in 20.258 seconds and
their source and object hashes. Run
`python3 tools/fourcolor/classical/audit_winn_constant_fourth_repair.py`.

This is one arbitrary-width source branch. Complete source coverage,
native planar quotient admissibility, strict dart descent and the full
fan oracle remain separate obligations. No additional original
certificate is removed; the complete assembly remains **633 / 533 / 32**.

## Complete degree-seven source coverage (29 October)

[FanSevenSourceRepair.repair](MettapediaFourColor/FanSevenSourceRepair.lean)
closes every source field for the degree-seven four-petal fan. The exterior
is arbitrary subject to an actual ordered spherical collar and the
retained boundary-cycle edges. All hats have one colour; the two ends,
middle neighbour and two free ports differ from it. In at most six actual
component switches, the theorem reconstructs a complete fan colouring
retaining the entire final exterior.

Different end colours, or a free port carrying the common end colour,
permit direct reconstruction. Otherwise three swaps normalize the hat,
middle and end colours. The two free ports then have four symbolic source
possibilities: middle/middle, middle/fourth, fourth/middle and fourth/fourth.
The earlier all-middle, mixed and constant-fourth arguments handle three;
[FanReflectedMixedRepair](MettapediaFourColor/FanReflectedMixedRepair.lean)
handles the remaining orientation by an exact graph isomorphism fixing
every exterior vertex.

[KempeBoundaryOrder](MettapediaFourColor/KempeBoundaryOrder.lean) proves
reflected separation directly for the same whole components. The original
collar's type does not promise its closing turn, so a reflected collar is
not assumed. [KempePaletteTransport](MettapediaFourColor/KempePaletteTransport.lean)
uses the existing colouring equivalence to transport full component
supports and physical histories, preserving their exact lengths.

[FanSevenSourceNative](MettapediaFourColor/FanSevenSourceNative.lean)
consumes the entire source relation on the existing thirteen-, fourteen-
and twenty-six-vertex spheres. These consumers quantify over the whole
starting field; they are not restricted to a selected successful colouring.
The twenty-six-vertex example has minimum degree five. The other examples
are geometric consumers, not minimal-counterexample occurrences.

[FanSevenSourceAudit](MettapediaFourColor/FanSevenSourceAudit.lean) audits
eighteen roots and 20,979 declarations, excluding original configuration
certificates, the complete theorem and the earlier existence-based repair.
Only standard axioms occur. The
[receipt](../../tools/fourcolor/classical/winn-seven-source-repair-measurements.json)
records fresh compilation of the seven source-assembly modules in 36.706
seconds, source and object hashes, and independent whole-field controls
including colour renaming and reflection. Run
`python3 tools/fourcolor/classical/audit_winn_seven_source_repair.py`.
The existing mixed-source native consumers and audit were also freshly
replayed after factoring their separation interface.

Complete source repair is now proved at degree seven. An ambient planar
smaller quotient, geometric source admission, strict dart descent and
integration into the classical assembly remain open. Higher-degree and
one-six sources are not covered by this theorem. No additional certificate
removal is credited: the complete assembly remains **633 / 533 / 32**.

## The original fan sphere supplies separation (29 October)

[FanSevenNativeSeparation](MettapediaFourColor/FanSevenNativeSeparation.lean)
derives eight-port separation from the original seven-neighbour hub star.
Any four ordered boundary ports leave one of the five inner ports unused.
Omitting it matches the selected ports monotonically to distinct hub
neighbours. Each added arm is an identity or one core edge. The two actual
exterior component paths therefore extend to disjoint paths with
alternating endpoints at the original hub, contradicting spherical
separation. The argument retains their full supports.

[FanSevenNativeRepair](MettapediaFourColor/FanSevenNativeRepair.lean)
feeds this supplied relation into complete source repair. The source
strategies also expose separation-based entry points; their earlier
collar-based statements remain available. No separately constructed
eight-port cone is needed by the native entry point.

[FanSevenOriginalConsumers](MettapediaFourColor/FanSevenOriginalConsumers.lean)
applies the law on the original thirteen- and twenty-six-vertex fan
spheres. Their rows are transported by the exact graph isomorphisms, and
the original hub turns, triangularity and spherical balance are checked.
The consumers quantify over the complete source relation and retain the
whole final exterior.

[FanSevenHatIndependence](MettapediaFourColor/FanSevenHatIndependence.lean)
proves a guard for the proposed quotient in the native reference-minimal
setting. Hats at wheel edges two, four and six have disjoint rim endpoint
pairs. An extra hat edge would give an induced five-cycle whose native
Birkhoff filling forces a common rim neighbour, contradicting those
disjoint pairs. The other three rim degrees need only be at least five;
they are not assumed to be six. This guard still needs the occurrence
identification connecting these wheel hats to the quotient's ports.

[FanSevenNativeAudit](MettapediaFourColor/FanSevenNativeAudit.lean) checks
eighteen roots and 27,792 declarations. It excludes auxiliary cone data
and the earlier collar-entry repairs, original configuration certificates
and the complete theorem. Only standard axioms occur. The
[receipt](../../tools/fourcolor/classical/winn-native-fan-geometry-measurements.json)
records fresh checks of the five geometry modules totalling 56.695 seconds,
their source and object hashes, and independent native arm and whole-field
replays. Run `python3 tools/fourcolor/classical/audit_winn_native_fan_geometry.py`.

The planar smaller quotient, connected retained exterior, strict actual
dart descent and occurrence-to-model transport remain open. These results
remove no additional certificate: the complete assembly is **633 / 533 / 32**.
