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

### Two distinct reduction contracts

* With both boundaries in one arbitrary exterior, any two lengths at
  least seven have exactly the same extendible exterior colourings.
  With separate already coloured pieces, at most one colour transposition
  on the far piece aligns the pairings.
* For a spherical map with an injective chart of these triangular cells,
  minimum degree at least four and n ≥ 6 interior rows, keep the two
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
| FiveRingCapped, FiveRingNative | Embedded reduction from actual cells, spherical output, strict dart count and reconstruction from any smaller colouring |
| FiveRingCodes, FiveRingChallenges, FiveRingConstruction, FiveRingRoutingCodes | Boolean semantics, challenge statements and proofs |
| FiveRingAudit | Axioms, forbidden dependencies and required consumers |

The constructive proofs are independent of the complete Four Colour
theorem, classical configuration certificates and discharging. They
require a geometric occurrence. Universal supply remains open. See
[the living paper, Section 9.3](../../../papers/benxiv/goertzel_4cp.pdf#page=22).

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
and coverage. The last two controls are generated directly in Python.

The Micromath streams prove these finite Boolean claims. The graph
interpretation, the proof for arbitrary lengths, and the spherical
reconstruction are currently in Lean. The text exporter and external
challenge builder are outside the Lean kernel. Neither checker is used
as an axiom in the other system.
