# What a five-ring remembers

Think of the colours as 0, 1, 2 and 3. Read the five vertices in cyclic
order. Find a run of the form `x y x`, allowing it to cross the seam.
Group x and y together and the other two colours together. The choice
of run makes no difference. For instance `01012` and `20323` both give
**01|23**.

In a band, vertex i of the next row touches vertices i and i+1 of the
current row. **Seven or more bands join two prescribed proper rings
exactly when their pairings agree.** The three pairings are necessary
even if a decision procedure can still inspect the entire other end.
This concerns existence of a joint colouring. Counting colourings,
minimizing a colour class and reaching a colouring by exchanges are
different questions.

The [contact and role proofs](selection/README.md) test geometric
selection on four, five and six centres, count positions around a
seven, reuse six inequalities across 96 incidences, and compose a
seam test on six-column cylinders.

[Ten ways to extend one shared colouring](embedded/README.md) gives
a separate Micromath construction for every five/six spherical triangulation
through eighteen vertices in discovery order. It includes a Dedukti proof
consumer, the replay commands and an executable nineteen-vertex limit.

[Paired triangles on the sphere](embedded/README.md#can-a-short-rule-choose-the-colours-on-a-large-map)
uses two blocks to build compatible signs on capped cylinders of
arbitrary height and width at least five. Micromath checks the local
transfer. Lean proves the geometric construction, the exact cut
criterion for a fixed pairing, and reconstruction.

[One repair proves two exclusions](triangle/stock/) derives cf027
from cf035 in the complete Micromath proof of Mirek Olšák’s unchanged
challenge. It retains Josef Urban’s coverage. The [comparison](full/)
separates three costs. The original proves both repairs independently.
Projection reuses the successful choices. Direct application of the
triangle theorem removes the individual cf027 repair moves altogether.
[Sharing the guard, rescheduling and moving symmetries to shared laws](full/#sharing-symmetries-across-all-applications)
brings the complete joint proof to 567,596,656 instructions. The
same optimization on Urban’s proof gives 566,603,817. The new
argument reuses a repair across two exclusions at a net cost
of 992,839 instructions under this comparison.

[Distance layers and shared choices](embedded/README.md#distance-layers-and-shared-choices)
give an exact test for completing one bit of a colouring. At width
five, any pair of starting vertices fails on sufficiently long tubes.
One marked column and a repeating rule supply the starts instead.
The [hand argument](../../../papers/benxiv/goertzel_4cp.pdf#page=46)
also explains the six saved applications and their verification boundaries.

## Try the constructive proof

From this directory, with Python 3 and the standard library, run

```sh
python3 route.py 01012 20323 7
python3 route.py 01012 02021 7
python3 test_route.py
```

The first command produces a complete strip.

```text
01012
32301
01232
20103
12320
31012
03201
20323
```

The second pair disagrees on the partition. No length works.
The test compares every ordered pair of the 240 proper words with a
direct seven-step graph calculation. It also checks the sharp six-band
failure, a wraparound error and a thousand-band witness.

### Why these three states?

A repeated colour must occur at distance two on a five-cycle.
Two overlapping echoes give the same partition. Two echoes starting
two positions apart would force equal colours at adjacent vertices.
Thus the partition is well defined.

Shade each vertex by its side of the partition. A triangle must see
both shades. The three equal shades in the echo force two opposite
shades in the next row. If neither adjacent shade continues this pair,
the remaining two vertices in the first row both have the opposite
shade from the echo. Their edge completes a triple in the next row.
A same-shade triple on a proper ring necessarily reads as an echo.

The converse uses two forms, up to rotation. Each frame lists the four
colours in an order that respects the partition. From a four-colour
row `xyxzw` use the four moves below. From a three-colour row `xyxyz`
use either of the last two. The next ring always reads as a four-colour
row in its new frame.

| Input | Offset of new start | New frame |
|---|---:|---|
| xyxzw | 0 | wzxy |
| xyxzw | 2 | yxzw |
| xyxzw | 2 | yxwz |
| xyxzw | 4 | zwyx |
| xyxyz | 0 | zwxy |
| xyxyz | 0 | wzxy |

After six steps both starts reach all 40 four-colour positions, five
offsets times eight frame orders. For the last step, start at the
requested exit, make any allowed forward move and rotate that result
one place right. This gives a four-colour predecessor in the same class.
Repeat backwards until six bands remain, then join the two paths.

Six can fail. The two displayed end words have opposite runs of four
equal shades starting at columns 0 and 2. In three steps from each
end each run shrinks to one, changing shade at every step. Both reach
column zero in the middle and force opposite answers.

### Three reduction contracts

* With two separate disk caps and at least one interior row, close
  the two pentagons by fans at ports 0 and 4. [One periodic row](embedded/README.md#two-fans-and-one-periodic-row)
  joins any two child colourings after a whole-disk palette change.
* With both boundaries in one arbitrary exterior, any two lengths at
  least seven have exactly the same extendible exterior colourings.
  With separate already coloured pieces, at most one colour transposition
  on the far piece aligns the pairings.
* For a spherical map with an injective chart of these triangular cells,
  minimum degree at least four and n ≥ 4 interior rows, keep the two
  indexed disks and replace the strip by a **single band**. Every
  colouring of this smaller sphere lifts with all cap colours fixed.
  The reduction removes 30n darts. A single band can restrict the
  available end words. Only the lift is needed in this direction.

The separate minimum-colour law has stronger hypotheses. When both ends
of two consecutive bands omit the same colour, the exit is forced to be
the left shift of the entrance. On an odd-height capped cylinder with
both poles coloured 3, a minimum use of 3 forces every even-indexed row
to omit it. The first ring then fixes every vertex.

## Lean proofs

The [Lean modules](../../../lean/fourcolor-classical/MettapediaFourColor/)
are in the namespace `FourColor.FiveRingReturn` and the encoding is
in `FourColor.FiveRingCodes`.

| Module | Checked result |
|---|---|
| FiveRingReturn, FiveRingRelay, FiveRingChain | Forced shift, minimum relay, rigidity on actual capped cylinders and the seven-column exception |
| FiveRingPairing, FiveRingFrames | Unique partition, conservation and the two forms |
| FiveRingTurns, FiveRingTransport | Every move respects contacts, six-step coverage, arbitrary-length construction and exact classification |
| FiveRingThreshold | One complete sequence of rings with all contacts, sharp six-band failure |
| FiveRingExterior, FiveRingComposition | Actual simple graph gluing, strict vertex decrease, three-state lower bound and separate-piece swap |
| HingeFanWord, HingeFanDisk, HingeFanCaps, HingeFanNative | Two strictly smaller fan fillings and one periodic row at every positive height |
| HingeReturn | Fixed exterior insertion of four or more rows and a capped obstruction at three |
| FiveRingCapped, FiveRingNative | Embedded reduction from actual cells, spherical output, strict dart count and reconstruction from any smaller colouring |
| FiveRingCodes, FiveRingChallenges, FiveRingConstruction, FiveRingRoutingCodes | Boolean semantics, challenge statements and proofs |
| FiveRingAudit | Axioms, forbidden dependencies and required consumers |

The constructive proofs are independent of the complete Four Colour
theorem, classical configuration certificates and discharging. They
require a geometric occurrence. Universal supply remains open. See
[the living paper, Section 9.3](../../../papers/benxiv/goertzel_4cp.pdf#page=40).

## Micromath proofs

The replay uses the Boolean fragment of
[Mirek Olšák's Micromath](https://git.olsak.net/mirek/Micromath.git)
at `a0be60c64bb4f63d30dc090b81d2820c3cb2d764` and
[CaDiCaL](https://github.com/arminbiere/cadical)
at `c60730422e758ef1cebe7aeddf2dda31c996bf04`. Build the stock tools
in the Micromath checkout with that CaDiCaL checkout at `sat/cadical`.

```sh
make build-axioms sat/build-challenge sat/prove-lrat sat/disprove-model \
  check-solution build/four-color/independent-check sat/cadical/build/cadical
```

Set `UM` to the built Micromath directory. From this directory use a
fresh output path. The default uses the checked-in DIMACS files and
requires no Lean installation.

```sh
python3 replay.py "$UM" proofs
```

To regenerate the first eight inputs from Lean, start in this directory
with the repository's Lean dependencies prepared.

```sh
here=$(pwd)
mkdir -p exported
(
  cd ../../../lean/fourcolor-classical
  lake build MettapediaFourColor.FiveRingAudit
  lake env lean --run "$here/Export.lean" "$here/exported"
)
python3 replay.py "$UM" rebuilt --inputs exported
```

The exporter serializes the Lean clause lists. The replay compares
these files byte for byte with the reference inputs. CaDiCaL supplies
LRAT traces. Micromath produces proof streams, each checked by
`check-solution` and by the separate C implementation reading the matching
`challenge.umd` in the same directory. The [receipt](receipt.json)
records verdicts and file digests. The width-seven challenge is deliberately
false and both checkers verify its countermodel.

| Challenge | Meaning |
|---|---|
| clash | Adjacent five-rings cannot both omit 3 |
| drift | Ends omitting 3 cannot violate the shift at column zero |
| fork | Two successors with at most one 3 cannot disagree there for the same input omitting 3 |
| frame | Every proper ring omitting 3 has a cyclic xyxy |
| build | No contact of the symbolic middle z3zxy can fail on the frame xyxyz, with 3 denoting the fourth palette slot |
| pairing | The input echo at zero has pairing 01\|23 and the next ring cannot lose it |
| short, long | The two sets of initial moves both force all 40 positions by step six |
| six_bands | The projected triangles with the displayed ends are inconsistent at six bands |
| seven | The analogous two-band shift on **seven columns** fails even with the same omitted colour |

For the first six challenges a slot has at least one of four colours.
All remaining clauses forbid simultaneous choices. Thinning any model
to one choice per slot preserves every ban. Lean proves both directions
of this encoding. The two routing challenges have 40 flags per layer,
six layers, positive seeds, forward implications for the four moves and
a final clause requiring a missing exit. Lean proves closure, numbering
and coverage. The six-band and width-seven controls are generated directly in Python.

The Micromath streams prove these finite Boolean claims. The graph
interpretation, the proof for arbitrary lengths, and the spherical
reconstruction are currently in Lean. The text exporter and external
challenge builder are outside the Lean kernel. Neither checker is used
as an axiom in the other system.

## Which spokes matter for geometric coverage?

At a vertex of a closed patch, two triangles meet along each spoke.
If these triangles are facial in the ambient map, their two distinct
third vertices must occupy the two neighbouring slots. Mark the slots
occupied by the patch. A mark forces the next mark. Starting anywhere
in the patch, this spreads around the vertex, then across the connected
map. The [Lean proof](../../../lean/fourcolor-classical/MettapediaFourColor/FaceSaturation.lean)
works at arbitrary degree. It rules out extra vertices behind a filled
pentagonal cap in the [size-fifteen base](../../../lean/fourcolor-classical/MettapediaFourColor/FiveSixFifteen.lean).

A small way to measure the effect is to try fitting a cycle of five
spokes into a cyclic list of six slots. [The inputs](link.py) present
the contradiction twice. The first places each label exactly once with
no collisions and preserves consecutive edges. The second keeps just
six occupancy bits, with at least one mark, at least one gap, and a
clockwise implication at every slot. [SpokeProjection.project](../../../lean/fourcolor-classical/MettapediaFourColor/SpokeProjection.lean)
proves that every proposed placement would meet these weaker conditions.
The marked test forgets which labels occupied each slot.

| MiPROOF instructions before END | All labels | Occupancy |
|---|---:|---:|
| Unrooted | 14,419 | 6,521 |
| First spoke fixed at slot zero | 1,695 | 971 |

Choosing a starting spoke removes much of the search in both presentations.
The geometric proof always has a starting spoke. The counts describe these
local Boolean proofs with the pinned tools. They give no estimate of savings
for the full classical proof. Both checkers also accept the open controls.
Five labels fit in slots 0 through 4 when their return edge is omitted.
The corresponding marks 111110 fit when the implication from 4 to 5 is
omitted. This last control checks that particular cut.

The replay command above regenerates all six inputs and checks the streams.
The Python serializer and instruction counter are external to Lean.

## Sharp at sixteen and a second use of the three pairings

Why stop the all-five rim theorem at fifteen? In the [sixteen-vertex
sphere](../../../lean/fourcolor-classical/MettapediaFourColor/SixteenContact.lean)
every vertex has a neighbour of degree six. The four sixes form two
edges, ordered here as (1,5) and (10,14). Fix the first edge to 01.

| Second edge | Can both assignments extend to the whole sphere? |
|---|---|
| 10 | Yes, for example 2030313212120103 |
| 23 or 32 | Yes, for example 2030312121203031 for 23 |
| 01 or exactly one colour shared | No |

The words list vertex colours starting at vertex 0. The order of the
two edges matters. The unordered set {0,1} cannot distinguish the
first and third rows. Lean proves [the exact rule](../../../lean/fourcolor-classical/MettapediaFourColor/ContactPairLaw.lean)
for all colour names by composing two arms. Each arm keeps both exposed
tip colours. Joining them checks both contact edges at once.

Glue copies in sequence along the two ordered vertices of each interface.
[Two or more copies](../../../lean/fourcolor-classical/MettapediaFourColor/ContactPairChain.lean)
allow 01 as well as 10, 23 and 32. Two reversals explain the new option.
Thus the three pairings from the pentagonal strip are exactly the right
test again. This theorem supplies compatible full fields on the copies.
The existence of a chain in an arbitrary sphere is a separate question.

[The companion](contact.py) reads the cyclic lists in the Lean source,
checks their triangular returns and builds three Boolean challenges.
The first bans the three permitted exits and has no solution. The two
others check explicit models, so the stream verdict is “challenge
disproven” for each. The finite inputs come from Gunnar Brinkmann's
fullgen in [plantri 5.8](https://users.cecs.anu.edu.au/~bdm/plantri/),
using the second dual rotation from `fullgen 28 code 7 stdout`.
No exhaustiveness assumption is needed.
