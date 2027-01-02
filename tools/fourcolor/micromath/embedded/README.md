# A colouring from ten short schedules

[Sliding a pentagon seam](#sliding-a-pentagon-seam) checks all five
cuts of a decagon using one shared proof.

[Paired changes on a wheel](#paired-changes-on-a-wheel) uses the same
parity argument for all three ways to split the four colours.

[Adding three opening counts](#adding-three-opening-counts) compares
their sum with each summand using a common digit law.

[Three arms at a triangle](#three-arms-at-a-triangle) select
a joint colouring from the three arm lists in any order.

[Two opposite openings](#two-opposite-openings)
use one colour pair per reply. Exchanging the two arms and renaming
colours leaves just 90 support variables.

[Choosing a short arc](#choosing-a-short-arc)
gives an explicit position and direction for the local counting argument.

[Clockwise assignment on a triangle](#clockwise-assignment-on-a-triangle)
checks a rule for choosing together and the converse for every proposed assignment.

[One proof around a seven](#one-proof-around-a-seven)
uses a single origin and six checked substitutions to cover all 21 pairs.

[Two laws on one sector](#two-laws-on-one-sector)
shares arithmetic between the growth and pivot arguments and checks the local choice of colour.

[Whole Kempe orbits](#whole-kempe-orbits)
checks the signed sums for a strict increase across a seven-wheel.

[Two accounts on one rim](#two-accounts-on-one-rim)
checks the joint charge bound for arbitrary high neighbours.

[Starting at a high neighbour](#starting-at-a-high-neighbour)
composes two successive charges through the same intermediate state.

[The price of an odd return](#the-price-of-an-odd-return) checks
the four inequalities used to bound odd circuits of arbitrary length.

[Two switches and three marks](#two-switches-and-three-marks)
connects joint choices to the recognition of a nonagon.

[Two choices at one six-spoke neighbourhood](#two-choices-at-one-six-spoke-neighbourhood)
shows why a single clipped record can lose information on three actual
spheres. A common rule on the pair of endpoint records restores it.

Start at any vertex of degree five. Colour it and its five neighbours.
For each subsequent vertex, cross off the colours of all earlier neighbours
in this same attempt. **L** picks the lowest available colour and **H** the
highest. Repeat the five letters until the map is coloured or a vertex
has no choice. A failed attempt can be discarded in full.

| Attempt | Centre and rim | Repeat | Attempt | Centre and rim | Repeat |
|---:|:---:|:---:|---:|:---:|:---:|
| 1 | 012123 | LLHLL | 6 | 012132 | HHHHL |
| 2 | 012323 | LHHLH | 7 | 012312 | LLLHL |
| 3 | 012123 | HLLLL | 8 | 012123 | HLHLH |
| 4 | 012312 | LLHLH | 9 | 012132 | HLLLH |
| 5 | 012323 | LLLHL | 10 | 012132 | LHHLH |

**Bounded theorem.** On a finite connected simple spherical triangulation
with degrees in {5,6} and at most eighteen vertices, one attempt always
finishes in the discovery order below. Every choice of the initial five,
first spoke and direction works. The ten attempts are sufficient. Minimality
of this set has not been investigated.

The [one-page explanation](../../../../papers/benxiv/goertzel_4cp.pdf#page=20)
gives the argument. [Lean](../../../../lean/fourcolor-classical/MettapediaFourColor/FiveSixEighteen.lean)
obtains colourability independently by geometric reductions and a simultaneous
induction on smaller spherical maps. Here the induction extends colourings
of induced prefixes, whose boundaries can have arbitrary shape.

## Try changing just one spoke

Run these commands in this directory with Python 3.10 or later.

```sh
python3 sphere.py turn19.json 0 1
python3 sphere.py turn19.json 0 2
```

The [nineteen-vertex rotation](turn19.json) is a counterexample to the
same fixed-start guarantee one vertex later. It has 51 edges and 34
triangular faces. At spoke 1 the ten proper prefix lengths are
18, 17, 18, 15, 18, 18, 18, 18, 18 and 15. At spoke 2 the first attempt
gives **0312120120330102321** in the original names. Micromath checks
both evaluations in one closed statement. [The executable](sphere.py)
checks the rotation, changes coordinates, and checks every edge in
the original names.

## What survives when every start fails?

Split every face of an icosahedron into four triangles. Do it again.
Run `python3 refinement.py` to test all 120 proper colourings of the
centre and rim, each followed by all 32 repeating five-letter L/H rules.
All 120 oriented starts give the same numbered graph at each size,
without ties. The last column counts vertices.

| Vertices | Successes among the ten | Successes among all 3,840 | Longest prefix |
|---:|---:|---:|---:|
| 12 | 5 | 1,632 | 12 |
| 42 | 0 | 328 | 42 |
| 162 | 0 | 0 | 160 |

This is a finite Python test of the specified policies. It says nothing
about longer schedules or recolouring. A hand construction works at every
refinement. Write the colours as two bits. Give all old corners 00 and
give the midpoint of edge AB the colour `a XOR b` from the old colouring.
This is nonzero. Two midpoints of the same triangle have different colours
because their difference is the difference on the third edge.

### Recognizing the construction

On a five/six spherical triangulation mark the fives. From any mark go
through any neighbouring six and mark its opposite neighbour. Continue
until nothing changes. The [Lean test](../../../../lean/fourcolor-classical/MettapediaFourColor/MidpointForced.lean)
says that a midpoint subdivision exists exactly when no two marks touch.

To see why, go around a six touching a mark. The opposite slot must be
marked. The other four slots touch one of these two marks and must be
unmarked. Every neighbour of this six is therefore marked or touches a
mark. Connectivity propagates this property from the twelve fives.
The [coarse sphere](../../../../lean/fourcolor-classical/MettapediaFourColor/MidpointCoarseSphere.lean)
has (n + 6)/4 corners. Thus the independent Lean theorem through eighteen
colours conflict-free inputs through 66 vertices.

Suppose no six has six neighbours of degree six. Then the first step
from a five that would mark a six already puts a mark next to a five.
Either two fives touch, there is a path 5–6–6–5 straight through the
first six, or only the twelve fives are marked and the sphere has 42
vertices. The last case lifts a colouring from twelve vertices. The
first two patterns locate a conflict. They still need a repair.

### How much must two patches agree on?

Suppose they use endpoint colours (a,b) and (c,d) for the same edge.
Adding a constant pair of bits throughout a patch preserves every
edge difference. To align the first endpoints we must shift by
`a XOR c`. This also aligns the second endpoints exactly when
`a XOR b = c XOR d`. Two identities explain the calculation, one
bit at a time. Here + denotes XOR.

```text
(a+b) + (a+c) = b+c
(a+b) + (c+d) = (a+c) + (b+d)
```

With the dependencies from **Reproduce** below and a fresh output directory,
run the following command.

```sh
python3 midpoint.py "$UM" upstream/MettaKernel/Curriculum/Micromath "$DK" midpoint-run
```

[The replay](midpoint.py) reads back both equation trees, tests their
operands on all 16 bit assignments and proves the identities in Micromath.
Dedukti joins the two results. Both checkers accepted the combined
27,820 instructions (263,956 bytes) and rejected a false target.

For [general patch networks](../../../../lean/fourcolor-classical/MettapediaFourColor/MidpointSeams.lean),
the relative shifts must also sum to zero around each circuit. Lean
proves a [stronger spherical result](../../../../lean/fourcolor-classical/MettapediaFourColor/SphericalPatchAssembly.lean).
Let connected induced patches cover every triangular face of a spherical
triangulation, at any vertex degrees. Give each patch a proper colouring.
They can all be translated into one proper colouring **if and only if**
the differences agree on every shared edge.

Indeed each edge acquires one difference. Around each face they sum to
zero since one patch sees all its edges. On the sphere facial boundaries
span the cycle space, so summing differences along a path from a root
gives a well-defined colour. Every edge difference is nonzero. On each
connected patch this field differs from the original by one constant.
This uses the Klein palette from Gonthier and Werner via Emery's port.
The spherical argument is in Lean. Choosing local fields whose differences
match remains open in the general construction.

## A first proof in 167 bytes

The [small proof](neighbours.py) can be read independently of the size
bound. Fix a proposed colour and one already coloured prefix. Let C say
that the new vertex uses this colour. Let A and B say that this colour
occurs among the earlier neighbours in two groups. We can check conflicts
against their union or check each group separately.

```text
    NOT (C AND (A OR B))
  = NOT ((C AND A) OR (C AND B))        distributivity
  = NOT (C AND A) AND NOT (C AND B)     De Morgan
```

The same C occurs twice. Apply the equation once per colour. Repeating
it splits a check into as many groups as needed, preserving the exact
set of acceptable choices. Testing only whether each group has *some*
acceptable colour discards essential information.

Here is a real example at the last vertex of attempt 1 on the
nineteen-vertex sphere, starting at spoke 1. Split its cyclic link at 9.

| Earlier neighbours | Colours used in order | Colours still possible |
|---|---|---|
| 9, 17, 16 | 0, 3, 0 | 1, 2 |
| 14, 15, 11 | 1, 2, 3 | 0 |

Neither group blocks all four colours. Their joint set of choices is
empty. Changing the start changes the earlier colouring.

### Reading the translation

After the setup below, run just the small proof in a fresh directory.

```sh
python3 neighbours.py "$UM" upstream/MettaKernel/Curriculum/Micromath "$DK" small
"$UM/check-solution" small/challenge.umd small/proof.ump
(cd small && "$UM/build/four-color/independent-check" < proof.ump)
```

Open `small/Challenge.dk` and `small/Solution.dk` side by side. Micromath
operations have two arguments. Pack (C,A) in the first and B in the
second. The Boolean profile already contains distributivity, equation
`h21`. Symbols 13 and 18 are the two conflicts. Symbol 17 is their
union. The challenge defines 19 as the direct test and 22 as the
conjunction of the two separate tests.

* `unionBad` unfolds OR to show that conflict is the negation of 22.
* `safe` cancels the double negation. The eighth instruction, `agree`,
  proves the pointwise equality of 22 and 19.
* The remaining instructions package both implications as a single
  Boolean proposition for the stock checkers.

Dedukti checks the typed steps. The MeTTapedia reader translates those
steps into 32 Micromath instructions. No SAT solver is used. Both
checkers reject the same proof when the right-hand conflict is replaced
by another copy of the left. This small standalone derivation explains
the local test used in the larger circuit. The larger proof checks its
own gates independently.

## From a sphere to bits

This part is a hand proof, external to the Boolean kernel.

1. Euler and three sides per face give twice the number of edges as
   6n − 12. Summing degrees gives exactly twelve fives. Thus n ≥ 12.
2. Name the centre 0 and its neighbours 1 through 5 in cyclic order.
   Scan i = 1, 2, … and within each row scan j > i in increasing order.
   At an edge ij append any unnamed corners of its two triangles. Either
   order is allowed. Visit newly appended columns before ending the row.
3. Each i has a previously named neighbour. At the end of row i, a gap
   in its cyclic link would put a known neighbour next to an unknown
   one. The edge to the known neighbour has already been scanned, either
   in this row or in an earlier row. Its face reveals the missing neighbour.
   Consequently every completed row exhausts its star. Connectivity
   leaves no unnamed vertex when the scan ends.
4. Record the unordered edges and facial triples using these names.
   Transferring colours back along the inverse numbering preserves every edge.

## What Micromath proves

The public input is a pair of projection trees with 153 edge bits and
816 face bits. For each n from 12 to 18 read the subset on labels below n.
No map list, proposed colouring, auxiliary SAT assignment or Lean theorem
occurs among the inputs. The conjunction of the following seven implications
is the challenge.

For a fixed n, suppose that

* the five root triangles are present, vertex 0 has degree five,
  all degrees are five or six, and exactly n − 12 degrees are six,
* each pair belongs to two facial triples if it is an edge, zero otherwise,
* each label k ≥ 6 occurs as the greatest member of a triple. Scan the
  triples i < j < k with i ≥ 1 lexicographically. At each occurrence with
  k > 6, k − 1 has already occurred as a greatest member.

Then at least one of the ten computed fields has a nonempty colour mask
at every vertex and no shared colour along any edge. The hypotheses
deliberately allow more inputs than the spherical ones. No test for
planarity, connectedness or orientability removes a possible counterexample.
In particular, the first appearance condition follows from step 2.
Each newly named vertex is larger than both endpoints of its discovery
edge. Two fresh corners on the same edge appear in increasing name order.

The base is a single centre and its ordered rim. For j ≥ 6, a colour c
is occupied when some i < j has both an edge to j and colour c. The mask
at j selects c exactly when c is free and all higher-priority colours
are occupied. This selects at most one colour. The earlier masks are
unchanged. The test for vertex j checks nonemptiness and all new edges,
including in the six initial rows. Each successful extension therefore
preserves the whole induction invariant. One field has to pass every
row. Combining successes from different fields would be unsound.

The bounded induction is unrolled in the statement. **The assertion
that these ten attempts suffice still needs a computer.** It does not
give unbounded coverage or formalize the passage from an abstract
rotation to discovery coordinates in Micromath.

## How to build a proof this way

1. **Write the mathematical functions.** [circuit.py](circuit.py) builds
   the actual threshold counts, discovery flags and prefix colour functions
   with projections, negation and conjunction. The snapshot appends fresh
   definitions to a pinned stock Boolean foundation. [readback.py](readback.py)
   independently reconstructs the target from serialized equations using
   recursive counts, explicit prefix sets and the five-bit priority masks.
2. **Use SAT for discovery.** Give the search solver a fresh variable z
   for each gate a AND b. The clauses are (¬z OR a), (¬z OR b) and
   (z OR ¬a OR ¬b). [lift.c](lift.c) substitutes the actual Boolean
   expression for z. It derives both projections and the introduction
   rule once per input sign pattern, then reuses them. The other clauses
   come from projecting the counterexample assumption. The stock Micromath
   LRAT library reconstructs the contradiction. A search result alone
   cannot certify a gate.
3. **Compose proof modules.** [compose.py](compose.py) writes typed Dedukti
   proof bodies using the [MeTTapedia equality library and lowerer](https://github.com/zariuq/MeTTapedia/tree/057625be5ae9f32505795296a0e02ecdcabd8e19/MettaKernel/Curriculum/Micromath).
   Dedukti checks a consumer with seven input theorems. For example, given
   Z = And(L,R), True = L(X,Y), True = R(X,Y), and True = And(True,True),
   one SUB2 gives True = Z(X,Y). The lowering reads the proof bodies.
   [link.c](link.c) binds the seven inputs to actual earlier results
   in the same replay, rebasing temporary symbols and isolating scratch slots.
   The final Micromath snapshot has **no imported theorem assumptions**.
4. **Check the meaning and the proof separately.** Both the stock checker
   and independent C checker replay the entire stream. The tests compare
   all 120 oriented rootings of each of the 16- and 18-vertex Lean examples
   against direct execution. These examples come from Gunnar Brinkmann's
   fullgen in plantri 5.8. No exhaustiveness claim relies on them. Controls
   change a schedule, duplicate a Dedukti input, change the target, truncate
   a stream, break a link and delete individual edges or faces.

### Follow one Dedukti line into Micromath

After the replay below, open `run/dedukti/Challenge.dk` and
`run/dedukti/Solution.dk`. In the first join, `s8` means true,
`s3` means AND, and `X,Y` are the two input trees. Read
`holds o f x y` as the pointwise equation `o = f(x,y)`.

| Proof reference | Equation | Where it comes from |
|---|---|---|
| `Challenge.h10` | Z = AND(L,R) | Definition of the first combined goal |
| `Challenge.h3` | true = L(X,Y) | Micromath result for 12 vertices |
| `Challenge.h4` | true = R(X,Y) | Micromath result for 13 vertices |
| `both` | true = AND(true,true) | Boolean foundation via five steps |
| `join0` | true = Z(X,Y) | One application of `MmEquality.sub2` |

Here L = `s14068`, R = `s19119` and Z = `s58598`. Substitution
replaces L(X,Y) and R(X,Y) by true inside the definition of Z.
One child cannot stand in for the other. The replay makes this mistake
deliberately in `Broken.dk`, where Dedukti detects the type mismatch.
The final six joins share the same proof of `both`. Checking the
Dedukti file alone leaves seven input theorems to supply. Replaying
the linked stream checks all seven before using them.

### Reproduce

Use the [parent build instructions](../README.md) for Mirek Olšák's
Micromath and CaDiCaL. The replay also needs Dedukti 2.7 and the pinned
MeTTapedia curriculum. Set UM and DK to absolute paths to the built
Micromath checkout and the dk executable. From this directory use
fresh output paths.

```sh
revision=057625be5ae9f32505795296a0e02ecdcabd8e19
git init -q upstream
git -C upstream fetch --no-tags https://github.com/zariuq/MeTTapedia.git "$revision"
git -C upstream checkout "$revision" -- MettaKernel/Curriculum/Micromath
python3 replay.py "$UM" upstream/MettaKernel/Curriculum/Micromath "$DK" run
python3 test_embedded.py run
cmp run/receipt.json receipt.json
"$UM/check-solution" run/challenge.umd run/all.ump
(cd run && "$UM/build/four-color/independent-check" < all.ump)
```

[Measured costs](receipt.json) are MiPROOF instructions before END.
The seven geometry and construction proofs cost 68,833,198 in total.
Publishing the module results takes ten more instructions and the
Dedukti combination takes eleven, giving **68,833,219**. The 19-vertex
control uses 25,804 separately. The complete raw combined proof is
1,007,587,184 bytes. Only the sources and receipt are tracked. The
expensive part is proving the coverage of the schedules. Neither the
instruction count nor the small linking cost measures the cost of the
classical Four Colour proof.

## Can a short rule choose the colours on a large map?

Two small blocks suffice on an entire class of spheres. Both the
circumference and the number of bands can grow independently. The
construction below uses the geometry alone. The examples after it
show what goes wrong with a tempting rule for more general spheres.

### From turns to colours

Use the [Heawood condition](https://doi.org/10.1016/S0304-3975(00)00236-X)
on a connected simple triangulation of the sphere. Give each triangle
a sign +1 or −1. Require the incident signs at **each vertex** to sum
to zero modulo three. Here is why these signs are enough.

1. Choose one global orientation. Name edges cyclically 0,1,2. A
   triangle prescribes the step +1 or −1 from one edge to the next
   along its oriented boundary. A circuit around one face gives three
   equal steps. A circuit around a vertex gives its incident sum, up
   to overall sign. Both vanish. Join consecutive edge midpoints by
   arcs inside faces. The little polygons around vertices and triangular
   faces tile the sphere. Each simple circuit bounds a union of these
   tiles, so internal steps cancel. Starting from one edge name and
   walking to any other edge is therefore independent of the path.
2. Replace the three names by the nonzero bit pairs 01, 10, 11.
   The three edges of each triangle use all three differences. Their
   bitwise XOR is zero. Starting at a vertex of colour 00 and adding
   the edge differences along paths now gives a single well-defined
   vertex colouring by the same cancellation argument. Adjacent
   colours differ because no edge carries 00.

[Lean proves integration](../../../../lean/fourcolor-classical/MettapediaFourColor/SphericalTurns.lean)
by the equivalent incidence calculation. The map from edge names to
corner steps has kernel consisting of constants. The corner incidence
matrix has one row per vertex and face, with opposite coefficients
for the two ends of each corner. Its transpose also has kernel the
constants by connectedness. Telescoping and Euler's identity give
image and nullspace the same dimension, E−1. The
[triangle charts](../../../../lean/fourcolor-classical/MettapediaFourColor/HeawoodAssembly.lean)
then use spherical patch assembly, retaining the actual shared edge
names and a common vertex colouring.

### Two blocks grow a sphere

Take h+1 cyclic rows, h ≥ 1, each of width n ≥ 5. Cap the two ends
by poles. In one band let u be the upper row and v the lower. Put
j = i+1 cyclically. The four signs at column i refer to these triangles.

```text
    C                 A             B                 D
 north,u_i,u_j    u_j,u_i,v_i    u_j,v_i,v_j    south,v_j,v_i

 column            C  A  B  D
   X               +  +  +  +
   Y               -  +  +  -
   Z               +  -  +  +
   T               +  +  -  +
```

Build the cyclic word from blocks **XY** and **XZT**. Use only XY
at even widths, and one XZT with the rest XY at odd widths. Each
block contributes 0 or 3 at each pole. There are just five successive
column cases, XY, YX, XZ, ZT and TX. Substituting each in the two row
sums below gives zero modulo three.

```text
 at u_j     C_i + C_j + A_i + A_j + B_i
 at v_j     D_i + D_j + B_i + B_j + A_j
```

To add another band, discard the far cap and use the following new
column data. C' is a temporary cap used only in checking the new band.

```text
 (C', A', B', D')_i = (−D_i, −B_i, −A_j, −C_j)
```

The two tests become the negatives of the previous lower test and
the next upper test. At the join, pair B_i with A'_i across their
common edge. The new six-valent star at v_j reads

```text
 −B_j   −A_j   −B_i    B_i    A_j    B_j
```

All six contributions cancel, including the two tips of different
pairs. The original north cap stays put. Two extensions rotate the
band data by one column, so the proof costs the same at every height.
This gives a direct construction with no recursive colouring premise.
At widths five and six all degrees are five or six. Width seven has
two vertices of degree seven.

[Lean builds the words](../../../../lean/fourcolor-classical/MettapediaFourColor/CylinderSignSeed.lean)
and [proves the seam, stars, poles and complete colouring](../../../../lean/fourcolor-classical/MettapediaFourColor/CylinderHeawood.lean)
on the embedded cylinder. One may also pair a cap triangle with
its incident band triangle whenever they disagree. Each block gives
one such pair at each end, even after shifting or exchanging the
cap roles. This leaves 2n singles at even widths and 2n+2 at odd
widths, independent of height. This last count follows by hand and
is checked on examples in Python.

### Why independent choices can fail

Pair disjoint faces abx and aby across their edge ab. Put opposite
signs on them. At a and b each pair contributes one negative sign.
The other negative incidence goes to either x or y. Draw an arrow
between those tips pointing to its recipient. Parallel arrows must
keep their labels.

At degree d choose a target k between 0 and d with d−2k divisible
by three. Degrees five, six and seven respectively allow {1,4},
{0,3,6} and {2,5}. Subtract from k both the number of shared edges
there and the number of negative singleton corners there. Reject a
negative result. Call the remaining demand b. The exact test is

```text
 sum of b over all vertices = number of arrows
 sum of b over each set U  ≥ arrows with both tips in U
```

Necessity follows by counting heads. Conversely make b slots at
each vertex. Every group of arrows fits in the slots at the union of
its endpoints by the second test. Hall's theorem assigns distinct
slots. The first test uses them all. For example, two parallel arrows
with demands 1 and 1 must take different endpoints. A pair with
coincident tips has only one possible recipient.
Lean proves [the orientation equivalence](../../../../lean/fourcolor-classical/MettapediaFourColor/PairedOrientation.lean)
and [both directions for signed faces](../../../../lean/fourcolor-classical/MettapediaFourColor/PairedCapacity.lean)
on the actual embedded map. For the reverse direction, point to the tip
of the negative triangle, even if both tips happen to be the same
vertex. Counting all face corners recovers the prescribed quotas.
[The colouring theorem](../../../../lean/fourcolor-classical/MettapediaFourColor/PairedCut.lean)
uses the forward direction at arbitrary degrees. The test decides given data. **Finding
those data from general geometry remains open.** The cylinder
construction supplies signs directly and bypasses this search.

#### A failed rule on nineteen vertices

Try maximizing the number of pairs first, respecting the local
limits of one shared edge per five and three per six. The limits
follow because every shared edge uses both a plus and a minus.
Here is a feasible geometric packing of fourteen pairs in
[the rotation above](turn19.json), listed by shared edges.

```text
 0–3  1–2  1–5  1–8   2–9   4–11   6–10
 7–12 7–14 8–13 9–11  9–17  11–15  16–18
```

The remaining triangles have signs a through f in the following order.

```text
 045   (4,5,12)   (8,14,16)   (10,13,17)   (13,16,17)   (14,15,18)
```

Sum the vertex equations over a set. Shared edges cancel at each end,
and arrows inside it cancel between their tips. Only singletons and
arrows crossing the cut remain. The rotation gives these four sums.

```text
 {0,6,7,16}     a+c+e   = 0
 {3,10,12,18}   b+d+f   = 0
 {4}            a+b+g   = 0     g is the single crossing tip sign
 {2,4,13}       a+b+d+e = 0
```

Three nonzero signs sum to zero modulo three only when all coincide.
The first three lines force all six signs equal. The fourth forbids
that. Lean proves the general cut equation and this contradiction.
The displayed coefficients can be checked from the rotation by hand.
The stronger upper bound of **thirteen pairs over all signings** below
uses the computer. Even a different maximum packing cannot work.

The same issue appears on a real auxiliary sphere. Flipping the
edge 24–20 of the bent example yields a 32-vertex child with thirteen
fives, eighteen sixes and one seven. Inserting a triangular ear on
(0,28,24) gives the checked parent. Deleting the ear removes six
darts. A legal geometric packing reaches 29 pairs in the child.
Checking all 3,150 signed fields up to reversal gives a maximum
of 28 compatible pairs. The recovered child colouring extends by
the unique unused colour at the ear. This is a finite program
check, including the parent, and leaves general one-ear supply open.

#### A repair needs room

On the first midpoint subdivision of the icosahedron, 60 corner
triangles surround the twelve original fives. There are 20 central
triangles. Two corners can pair only along an edge incident with an
original five, giving at most twelve such pairs. All other pairs need
a central triangle. Thus at most 32 pairs are possible and **at least
sixteen singles** are necessary. This rules out eight as a universal
budget on the five/six class.

In the 32-pair example in [paired.py](paired.py), the set
{0,21,24,27} has no crossing tip edge and only one singleton corner,
from (4,24,28). Its sign cannot sum to zero. Release every pair
with a face touching the set. Even allowing every retained pair to
reverse, those 21 outside pairs still preclude a signing. Release
also the pairs touching its immediate neighbours. The 11 retained
pairs now extend to a valid 32-pair solution. The two release tests
are finite computations. No general radius bound follows.

At arbitrary degree, [Lean proves](../../../../lean/fourcolor-classical/MettapediaFourColor/PairedCapacity.lean)
that even sixteen cannot suffice. Take just one band
of width n. The 2n rim fives use at most one shared edge apiece.
Each pole can use at most floor(n/2) because each pair uses two
incidences there. Counting the two ends of every shared edge gives
twice the number of pairs at most 3n. Among 4n faces at least n must
therefore stay single, regardless of how the signs are chosen.

### Replay and computer-only steps

From this directory, with the same prerequisites as above, run

```sh
python3 paired.py
PYTHONPATH=../../classical python3 paired_ear.py
python3 signed_bands.py "$UM" upstream/MettaKernel/Curriculum/Micromath "$DK" signed
```

* The first command checks the nineteen-vertex coefficients and
  enumerates all 64 signed fields up to reversal. Each matching has
  a vertex cover of the same size, checked against every eligible
  adjacency. The largest uses thirteen pairs. It also checks the
  two release tests, reconstructs actual colourings and exercises
  30 cylinder sizes. None of the enumerations supplies the proof
  for arbitrary cylinders.
* [The ear replay](paired_ear.py) also needs NetworkX and Python
  assertions enabled. It rebuilds the native frame and checks every
  parent edge.
* The last command builds three laws. It proves the six-sign
  cancellation, checks the **width-five** cap in both phases, and
  proves band transfer on arbitrary compatible input signs. The
  advance uses eight independent bits for two five-stars. The
  shared entries A_j and B_j are each one bit used twice. The
  five-column word XZTXY also exercises every permitted join.
  The readback checks both premises and conclusions on all 1,024
  inputs. Dedukti checks the typed joins. The linked Micromath
  stream supplies all three premises. Both checkers accept 67,998
  instructions (646,061 bytes including header and END). Negative
  controls change a premise and the final target. These are local
  Boolean laws. Lean carries the induction, geometry and global
  colouring.
* [The dependency audit](../../../../lean/fourcolor-classical/MettapediaFourColor/PairedTriangleAudit.lean)
  checks the Lean roots against classical coverage, certificates and
  extra axioms. The preceding hand argument requires neither a map
  census nor a verification of the full classical proof. General
  five/six supply, the unrestricted auxiliary maps with a seven and
  general higher-degree supply are unresolved.

## Two fans and one periodic row

Cut across a strip of pentagonal rings in a spherical triangulation.
The vertices on a ring have indices 0 through 4 modulo five. Entry i in
the next row must avoid entries i and i+1 above it. For **any positive
number of interior rows**, close the near disk by drawing the two fan
diagonals from port 0. Close the far disk from port 4. Both choices
precede the two recursive calls.

A fan root has a colour different from every other entry on its rim.
Name the colours at near ports (0,2,3) and far ports (4,1,2) by (0,2,1)
on their respective disks. Both triples are pairwise distinct. Check
the following three lines by hand.

```text
0 x 2 1 y      x in {1,3}, y in {2,3}
2 0 3 0 1
u 2 1 v 0      u in {1,3}, v in {2,3}
```

All sixteen pairs work. For a taller strip, apply the colour permutation
0123 → 2031 to the middle row repeatedly. Its first successor is
32120. Apply the same number of permutations to **every** vertex on
the far shore. No change of the near shore is needed after normalization.
Each child colouring keeps all its internal equalities and inequalities.

[FanNative.reduce](../../../../lean/fourcolor-classical/MettapediaFourColor/HingeFanNative.lean)
starts with an injective array of oriented triangular cells in a simple
spherical triangulation of minimum degree at least four. Lean extracts
both disk rotations, supplies both spherical children and reconstructs
one complete colouring from arbitrary child colourings. Their combined
size drops by 30n + 12 darts for n interior rows. Parallel edges in the
children are allowed. The induction hypothesis covers all strictly
smaller spherical triangulations. Degree restrictions need separate
preservation proofs. Universal occurrence of this strip is open.

With a shared exterior, a palette change on just one end might be illegal.
[Loop.arbitrary](../../../../lean/fourcolor-classical/MettapediaFourColor/HingeReturn.lean)
instead returns to the **same ordered word** after any number of steps
from four on. This allows four or more rows to be inserted without
moving an exterior colour. The rims 01012 and 23203 join directly but
cannot join in four bands. This witnesses sharpness for three insertions.
The seven-band theorem in the [parent guide](../README.md) decides the
stronger question of feasibility for two independently prescribed ends.

On a five/six sphere, [Straight.reduce](../../../../lean/fourcolor-classical/MettapediaFourColor/HingeStraight.lean)
needs just a simple five-cycle of sixes with opposite entrance and exit
in each rotation. The induced links force all ten surrounding vertices
to be distinct. The two incident tips of each edge are off the cycle
because the cycle is chordless. Tips of consecutive edges use distinct
slots. A shared tip of edges 01 and 23 would give a chord in the link
at 1. This supplies a one-row cut and a decrease of 42 darts in total.

### How wide can the same construction go?

[Wide.obstruct](../../../../lean/fourcolor-classical/MettapediaFourColor/HingeWide.lean)
gives a linear lower bound for arbitrary fan colourings with fixed
alignment. At width n ≥ 5, use 0 at near port 0 and alternate 2,1
along ports 1 to n−1. Below an alternating run of length r, each of
the next r−1 entries avoids both colours above it. Those entries must
alternate in the two remaining colours. In particular, under x,y,x,y
the three entries u,v,w satisfy u = w. The optional fourth Micromath
law checks exactly this local implication.

Start the far rim with 1,2,1,3. Fill positions n−1 down to 4 with
2,1 alternating. Replace the entry at any chosen far fan root by 0.
The resulting fan colouring distinguishes ports 1 and 3. No palette
permutation can remove that distinction. After t bands, the forced run
from port 1 therefore has length at most two, giving n−1−t ≤ 2.
In the worst case at least n−4 intermediate rows are needed. One row
suffices at width five and fails at every larger width. This leaves
open a rule for choosing compatible child colourings using the geometry.

### Width six with inscribed triangles

The first failure of fans suggests changing the filling. Close each
hexagon by joining ports 0, 2 and 4. The resulting triangle makes its
three colours distinct. On the near disk name them 0, 1, 2. On the far
disk name them 2, 0, 1. The odd ports avoid the two colours beside them.

```text
0 x 1 y 2 z      x in {2,3}, y in {0,3}, z in {1,3}
1 0 2 1 0 2
2 u 0 v 1 w      u in {1,3}, v in {2,3}, w in {0,3}
```

Each letter faces the same two colours it was already required to
avoid. This covers all 64 pairs. Cycle the three names 0 → 1 → 2 → 0
for each additional intermediate row and carry the same permutation
through the entire far disk. Both widths now use
[one assembly theorem](../../../../lean/fourcolor-classical/MettapediaFourColor/CappedBandRowAssembly.lean)
for any finite interface permutation without fixed points, any palette,
two complete disk colourings and one compatible array of rows.

[Native.straight](../../../../lean/fourcolor-classical/MettapediaFourColor/HingeSixNative.lean)
takes a simple straight cycle of six degree-six vertices in a simple
five/six spherical triangulation. The common
[straight-cycle argument](../../../../lean/fourcolor-classical/MettapediaFourColor/HingeStraight.lean)
uses the four-cycle chord theorem to rule out identifications across
opposite edges of the hexagon. At each exposed rim vertex, the strip
uses three consecutive corners. A short chord would complete a link
of length four, since all triangles are facial. Thus the neighbours of
a temporary cone apex alternate in parity. Flipping the spoke at port 1
and filling the remaining pentagon from the opposite spoke constructs
the central triangle. For n positive interior rows the total saving is
36n + 12 darts. As at width five the induction covers smaller spherical
triangulations without restrictions on their degrees.

[hinge_six.py](hinge_six.py) proves the entrance and exit in the
triangle's own colour frame, and the next-row rule. Its independent
readback tracks unused inputs and checks all 4,096 assignments to the
six ports. Lean proves the palette changes, iteration and geometric
supply given the straight cycle. The six saved difficult examples lack
both kinds of straight cycle.

## Two triangles and one shared exterior

Order the tips and diagonal endpoints x,z,y,w. Read the faces as
(z,w,x) and (w,z,y). Their turns are opposite exactly when x and y
have the same colour. Otherwise the two tips can take the new diagonal
without any recolouring. The ordered differences are a,a,b,b and
a,b,a,b respectively. In either case merging the first two differences
returns x XOR y. The guards on the two cases may inspect the entire
exterior, evaluated on one assignment throughout.

* At every even width from six on, row and column parity supply a
  common colouring for any simultaneous selection of interior horizontal
  diagonal changes. At width six, a complete column of changes retains
  degrees five and six. Stopping one step early leaves exactly one
  seven for at least two interior rows. Selected triangular faces can
  then take new apices, each costing six darts.
* At width five take the three hinges at A1–B0, A2–B2, A4–B3 in every
  band A→B. Opposite turns at all three would identify A0, B1, A3, B4,
  yet A0 touches B4. The repeating change 01021 → 32302 attains exactly
  one equal-turn pair per band. This lower bound concerns this packing.
  Changing the packing changes the question.

The Lean proofs are in
[TriangleHinge](../../../../lean/fourcolor-classical/MettapediaFourColor/TriangleHinge.lean),
[HingeEmbedding](../../../../lean/fourcolor-classical/MettapediaFourColor/HingeEmbedding.lean),
[HingeEars](../../../../lean/fourcolor-classical/MettapediaFourColor/HingeEars.lean)
and [HingeFive](../../../../lean/fourcolor-classical/MettapediaFourColor/HingeFive.lean).

[HingeRecognition](../../../../lean/fourcolor-classical/MettapediaFourColor/HingeRecognition.lean)
starts from the input rotation. At width six the vertex count fixes the
number of internal rows by |V| = 6k + 14. For a fixed rule selecting
diagonals, try each image of one directed edge, allowing one global
reversal. Cross an edge and turn around a vertex on both maps. At most
one pair per input dart is possible in a match, so after |D| rounds
check stability and consistency in both directions. Connectedness and
the cyclic order give a bijection. The test is exact up to relabelling
and reflection for the chosen template at each height.

[HingeEarRecognition](../../../../lean/fourcolor-classical/MettapediaFourColor/HingeEarRecognition.lean)
also handles a shortened column with one extra apex in **any** face.
The count rises to 6k + 15 with k ≥ 2. Try each face at that height.
A successful match gives a smaller sphere with six fewer darts.
One induced embedding works for every colouring of the smaller graph.
The Lean theorems use a template chosen from the existence proof.
The Python checks below are separate executable tests.

[HingeRoutes](../../../../lean/fourcolor-classical/MettapediaFourColor/HingeRoutes.lean)
gives the GSLT semantics. A step changes one previously untouched
horizontal diagonal and preserves every vertex colour. Each intermediate
edge belongs to the initial or final map. A colouring proper on both
therefore works throughout. `rebuild` constructs all intermediate
witnesses recursively, and `reorder` changes the order with endpoints
fixed. Each step has a spherical realization.

For any current proper colouring, compare the turns of each unused pair.
A future sequence works exactly when each requested pair has equal
turns now. Single-step queries recover each such bit. Consequently the
two distinction-calculus observers, one reading the bits and the other
answering every sequence query, give identical distances. This
equivalence concerns those fixed-colour changes only. On any even-width
example, after any selection of sites, changing the first pole between
the two colours absent from its rim changes no answer. A later
operation reading that vertex still needs the actual witness.

[HingeAudit](../../../../lean/fourcolor-classical/MettapediaFourColor/HingeAudit.lean)
checks 42 roots through 26,953 declarations. It requires the geometric
and reconstruction dependencies and excludes the complete theorem,
classic repair inputs and discharging. FiveRingAudit checks 58 roots
through 11,920 declarations. Only standard Lean axioms occur.

### Replays and limits

Use the [pinned tools](#reproduce) above. The disk experiment also needs
the stock four-colour reference configurations prepared by the upstream
diagram producer. Each output directory must be fresh.

```sh
bridge=upstream/MettaKernel/Curriculum/Micromath
for law in hinge hinge_fan hinge_five hinge_six hinge_return
do
  python3 "$law.py" "$UM" "$bridge" "$DK" "run-$law"
done
python3 hinge_fan.py "$UM" "$bridge" "$DK" run-hinge-wide --wide
for n in 1 3 4
do
  python3 hinge_disks.py "$UM" "$bridge" "$DK" "disks-$n" --pairs "$n"
done
python3 hinge_sphere.py
python3 hinge_cost.py "$UM/sat/cadical/build/cadical"
```

| Boolean challenge | Instructions |
|---|---:|
| Ordered hinge, turn and guard laws | 128,849 |
| Fan normalization, entry, exit and pulse | 142,788 |
| Same fan laws plus propagation of alternation | 173,348 |
| Hexagon with inscribed triangle, entry, exit and pulse | 83,060 |
| Forced tip change and attaining palette | 47,713 |
| Fixed exterior, normalization, return blocks and sharp obstruction | 221,179 |
| cf035 → cf027 pointwise transport | 414,997 |
| Include cf015 → cf011 and cf040 → cf029 | 1,157,757 |
| Also include cf023 → cf020 | 1,594,844 |

The disk batches are cumulative. Both unmodified Micromath checkers
verify each joint Boolean result. Each replay checks the Dedukti join,
tests a broken join and rejects an altered Micromath target. The fan
challenge computes the fourth palette value by XOR of the other three.
Its readback checks every premise and conclusion for all 1,024 binary
inputs. Lean carries the induction, spherical geometry and interpretation
on arbitrary graphs.

The disk reader checks the source rotations, triangles, marked edges and
ordered perimeter in Python. Micromath proves the pointwise lift of
contracted colourings and restriction of proper outputs with distinct
split letters, including the common boundary suffix and palette action.
[Finitary triangle transport](../triangle/) proves the positive
implication for aligned graphs in the list and set representation.
[The concrete application](../triangle/stock/) checks the two numbered
disk guards and uses that implication in the complete proof. The
two- and six-disk exclusion challenges now require one fewer independent
repair each. They cost 17,950,946 and 19,335,852 instructions against
16,831,269 and 18,220,557 respectively. The Boolean costs above cannot
be subtracted from those figures.

For the Lean consumer, generate the focused existing assembly fragment
with `python3 hinge_disk.py > Disk.lean`. Check it with Lean in the
fourcolor-classical package with the dependencies built. The dependency
walk from reducible027 reaches TriangleHinge.restore, the retained
Cfg034 proof, contracted lift and simultaneous Kempe argument. It excludes
other stock repair proofs. The 15,192-declaration replay checks this
branch alone. It leaves the classical ledger at 633 coverage entries,
473 original certificates and 32 rules.

The following minima are program checks. Each lower bound uses unit
propagation replay from the emitted clauses. Each upper bound reconstructs
one entire vertex colouring and checks the tips. The input rotations and
pairings are in [hinge_packings.json](hinge_packings.json).

| Packing | Pairs | Minimum equal turns |
|---|---:|---:|
| turn19 | 14 | 3 |
| left20_22222222 | 16 | 2 |
| left20_33333333 | 15 | 3 |
| oneEar | 29 | 4 |
| refine42 | 32 | 3 |
| refine162 | 160 | 6 |

The rotation recognizer for the two six-column strip templates and the
specified ear extension accepts relabelling and global reversal. None
of these six saved examples matches its templates. Following every
opposite edge also finds no straight pentagon or hexagon in these six
examples. The straight-cycle check recovers all interior rings of test
cylinders of widths five and six in either orientation. No conclusion about
other decompositions follows.

## Distance layers and shared choices

[Hand proof and diagrams](../../../../papers/benxiv/goertzel_4cp.pdf#page=46)
· [Lean audit](../../../../lean/fourcolor-classical/MettapediaFourColor/LayerAudit.lean)
· [Rotation tests](layers.py) · [Micromath replay](layer_laws.py)

Choose one bit at every vertex of a spherical triangulation. Keep
each edge whose ends agree. A second bit completes the colouring
exactly when every face sees both first bits and every retained
component contains an even number of vertices of odd **original**
degree. Count isolated vertices too. On a pentagonal bipyramid the
two poles alone as starts give two isolated odd vertices. Counting
them together would miss the failure on the rim.

Take the first bit to be distance parity from a set of starts.
Every edge within a layer must alternate in the second bit. Each
connected part of a layer gets one shared flip. Every choice works
for colouring, but matching two ports may constrain their flips.
The GSLT proof keeps a single assignment through every query.

For example, on turn19 with starts 14 and 15, one horizontal path
is 0–2–10 and another is 7–12–11–18. Both are in odd layers. Matching
0 with 7 forces 10 and 18 to differ, and conversely. Either pair can
match by itself. The Lean theorem `turn19_joint` proves that the two
matches cannot coexist. Micromath checks that the two comparisons
are complementary for every assignment.

### What selects the starts?

At width five, four steps towards either end of a straight cylinder
allow any change of column. Any row further than three levels from
all starts is equidistant from them and would have to alternate on
a five-cycle. For 15 or more rows this rules out every pair and every
set of diameter at most four. The neighbouring fives at the end rule
out midpoint coarsening on the same maps.

At all odd widths at least five, start at all ordinary columns of
even rows and at column zero of odd rows. Give a pole the opposite
first bit to the ordinary columns of its incident row. Set
`a(r) = floor(r/2) mod 2`. The ordinary second bits are `a(r) XOR (i mod 2)`.
Column zero takes `1 XOR a(r+1)` and the adjacent pole takes `a(r+1)`.
At even widths, use distance from one pole and column parity instead.
This gives a second construction on a family already covered by
[the block argument](#two-blocks-grow-a-sphere).

The Lean proof covers arbitrary heights with at least two rows and
includes recognition up to rotation isomorphism and reflection.
The theorem `FourColor.Layer.unrestricted` proves
that allowing arbitrary starts makes existence equivalent to colouring,
even with heights zero and one. Geometrically selecting starts on
general spheres remains open.

### Six fixed rotations

The five counts correspond to points, unordered pairs, then shortest
paths with two, three and four edges up to reversal. The costs count
equal turns in the stored packings. They minimize over the component
flips for the displayed source, then over all proper colourings.

| Input | Passing starts | Displayed source | Parts | Costs |
|---|---|---|---:|---:|
| turn19 | 1,1,2,8,3 | 14–15 | 4 | 11 / 3 |
| left20_22222222 | 0,4,0,0,0 | 1–5 | 4 | 2 / 2 |
| left20_33333333 | 0,2,0,0,0 | 4–12 | 4 | 9 / 3 |
| oneEar | 0,0,0,0,2 | 3–17–18–9–22 | 4 | 20 / 4 |
| refine42 | 0,15,0,0,0 | 12 and 38 | 9 | 13 / 3 |
| refine162 | 0,0,0,0,0 | lift from 42 | 9 on 42 | 120 / 6 |

The contact graph of the seven sixes on turn19 singles out vertex 2.
It is the common neighbour of its two branches. A half-turn pairs the
odd vertices within connected layers and lowers the restricted cost
to 8. On oneEar the cost refers to the child. Inserting a vertex in
face (0,28,24) reconstructs the original 33-vertex parent. The
subdivision check recovers the 42-vertex rotation from 162, verifies
each cyclic link by rebuilding, then lifts the whole colouring.

### Replay the layer proof

Use the [pinned tools](#reproduce) and a fresh output directory.
The geometry and the generator comparison need only Python and diff.

```sh
python3 -B layers.py
python3 -B layer_profiles.py > profiles.txt
sed -n '/^def turn19/,$p' ../../../../lean/fourcolor-classical/MettapediaFourColor/LayerExamples.lean | sed '$d' | diff -u profiles.txt -
python3 -B hinge_cost.py "$UM/sat/cadical/build/cadical"
python3 -B layer_laws.py "$UM" upstream/MettaKernel/Curriculum/Micromath "$DK" run-layers
"$UM/check-solution" run-layers/challenge.umd run-layers/all.ump
(cd run-layers && "$UM/build/four-color/independent-check" < all.ump)
zstd -q -c -9 run-layers/all.ump | wc -c
```

The Boolean challenge checks seven local laws and seven applications
(two starts on turn19). The local laws cover triangle integration,
reversal, face readings, ear insertion, periodic seams, phase transport
and port matching. The applications compare all actual edges for
each symbolic choice of component flips and a global first-bit flip.
The reader evaluates all 1,024 possible input assignments against the
serialized circuit. The two stock checkers verify each subproof and
the linked result. Both reject a changed conclusion and dropping
alternation of the second completion from the transport premises.

| Joint Boolean replay | Measurement |
|---|---:|
| MiPROOF instructions before END | 630,729 |
| Raw proof bytes | 6,556,381 |
| Zstandard level 9 bytes | 4,297,862 |
| Stock checker, single local run | 0.03 s |
| Independent checker, single local run | 0.03 s |

Lean proves the general sphere test, the phase description, the ear
and midpoint laws and the cylinder geometry. It checks the profiles
for spheres with the indicated adjacency and degree readings.
Reading the literal saved rotations, identifying the parent and
midpoint marks, counting starts, translating circuits and measuring
costs are program checks. The Boolean proof does not formalize the
spherical cycle-space argument or an unbounded geometric induction.
This work removes no classical coverage or certificate dependency.

For the above revision, the joint challenge SHA-256 is
`5e1e83e393ef089f146e17ea61cb894859b748a6973a9096bafb893c7fa91e4d`.
The corresponding proof SHA-256 is
`781922e10db130432aba579806b969066a263a11d73624e5855c1a4b64e6d6b6`.
The proof stream is regenerated locally. The two timings exclude
search, generation and linking.

The Lean target is `MettapediaFourColor.LayerAudit` in
[the classical package](../../../../lean/fourcolor-classical/).
Its dependency walk checks 29 roots against the standard axiom list
and excludes the complete theorem, the configuration certificates and
the discharging assembly.

## Joint matching exchanges

The [hand argument and square diagram](../../../../papers/benxiv/goertzel_4cp.pdf#page=54)
start with a partial matching M and alternating signs on the remaining
edges of a cubic map. Delete both M and a proposed new matching N. The
surviving pieces each have a single sign flip available. Every edge
released from M gives an equation on those same flips. A successful
exchange has to satisfy all the equations at once.

In a connected cubic graph of girth at least five with more than ten
vertices, a strict improvement is guaranteed if more than three eighths
of the vertices are free. The argument counts the vertices at which a
three-arm switch is obstructed. The remaining selection problem is open.
[AugmentReference](../../../../lean/fourcolor-classical/MettapediaFourColor/AugmentReference.lean)
states exactly the missing geometric assertion for the conditional
Four Colour theorem. The classical ledger stays at 633 coverage entries,
473 original certificates and 32 rules.

### What the physical examples test

* The stored 20-vertex triangulation has a unique minimum parity pairing.
  Even after filling what we can with the same signs, four dual vertices
  remain free. Successive paths change the signs and reach two, then zero.
* A dodecahedral state defeats all 24 single augmenting paths. Two
  disjoint paths together work. Another state reached from a maximum
  cut requires a new edge off the phase cut in every completion.
* On an 80-vertex cubic sphere with no nontrivial cyclic cut of size at
  most five, 96 single paths and all 4,038 disjoint pairs fail.
  Three paths work. A separate construction takes nine via a paired cut.
  The program extracts an odd cycle for every rejected exchange.
* A separate 20-vertex cubic graph with small cuts reaches a state
  where all thirteen paths fail and a square switch followed by a path
  works. The last two finite graph inputs use duals generated by
  Brinkmann and McKay's plantri 5.8. The adjacency and matching inputs
  are stored directly in [augment.py](augment.py).
* On the three-wire strip, every improvement requires an isolated
  alternating four-cycle per block. The number of required changes
  can grow without bound even when a single wire choice determines
  a complete repair. The maximum-cut entry proof for even lengths
  is in the manuscript. This family has small cyclic cuts.
* The [six-wire tube](augment_tube.py) has 36 + 60n vertices and
  only trivial cyclic cuts up to size five. Every completion changes
  phase inside each of n disjoint intervals on a single old strand.
  Even the first 66 centres force an edge off the phase cut. The
  successful path repeats one 18-vertex segment per block and leaves
  even cycles of lengths 12 and 60n + 24. The particular starting
  matching is specified directly.

### Replay the exchanges

Run the graph checks with Python 3.10 or later and NetworkX (tested with
2.4). They exercise the strip at 1, 2, 4 and 10 blocks and the tube at
1, 2 and 5 blocks. The arguments for arbitrary lengths are given in
the manuscript. For the proof streams use [the pinned tools](#reproduce)
and fresh output directories.

```sh
python3 -B augment.py
python3 -B augment_tube.py
python3 -B augment_laws.py "$UM" upstream/MettaKernel/Curriculum/Micromath "$DK" run-laws
python3 -B augment_cap.py "$UM" upstream/MettaKernel/Curriculum/Micromath "$DK" run-tube
"$UM/check-solution" run-tube/challenge.umd run-tube/all.ump
(cd run-tube && "$UM/build/four-color/independent-check" < all.ump)
zstd -q -c -9 run-tube/all.ump | wc -c
```

The first stream proves ten Boolean laws. They cover retained and
released signs, a shared middle phase, matching gain, parent and child
phases, even-shore parity, single and double rows, a triangular cap and
a three-square block. The second stream includes the same laws plus
the tube obstruction. It uses a common dictionary of Boolean formulas,
a typed Dedukti join and the existing proof-stream linker. The checker
sees a single ordinary proof of a conjunction. Each part still has
its own proof. In particular no final matching or tube diagram is
supplied as an axiom.

| MiPROOF measurement | Ten laws | With 66-centre obstruction |
|---|---:|---:|
| Component instructions | 137,236 | 397,862 |
| Link and export instructions | 27 | 29 |
| Total instructions before END | 137,263 | 397,891 |
| Proof bytes | 1,309,368 | 4,055,444 |
| Zstandard level 9 bytes | 865,714 | 2,848,368 |

Each shared input assignment to the ten laws is checked against the
serialized definition tree. For the prefix, [augment_cap.py](augment_cap.py)
compares all 66 Lean neighbourhood records with the constructed graph,
then checks every output constraint on its whole Boolean support.
A vertex sign and a bit shared by the two ends of each old pair determine
the test. A retained pair is allowed arbitrary signs. Every other selected
edge in a pure cut must have equal final signs. Each centre must be covered
exactly once. The contradiction survives leaving all exterior incidences
outside these records unrestricted.

The two checkers reject a changed conclusion, and the ten-law replay
also tests dropping the opposite-sign premise. Dedukti rejects a join
that supplies the same proof to two different inputs. Hashes of the
joint challenge and proof with the prefix are

```text
ded3acb5a42d1b40240027ace0ca3cca1dd8b3efab4dc0c52c9420cb7e7e48d2  challenge.umd
b51b0c86693718b47a9f048796c0bf1a256685e2cb1bae31af11d3cc6e58522d  all.ump
```

### Scope of the two proofs

[AugmentAudit](../../../../lean/fourcolor-classical/MettapediaFourColor/AugmentAudit.lean)
checks 48 Lean roots and 39,767 transitive declarations against the
standard axioms. The proofs exclude classical discharging, the original
repair certificates and the completed theorem. Only the conditional
endpoints use structural minimality. The reusable Lean part includes
the geometric improvement, exact phase equations, signed strip laws,
even-shore obstruction, Hall criterion and rank induction.

[AugmentPrefix](../../../../lean/fourcolor-classical/MettapediaFourColor/AugmentPrefix.lean)
also proves the 66-centre obstruction on actual graphs with the listed
neighbourhoods. [AugmentRup](../../../../lean/fourcolor-classical/MettapediaFourColor/AugmentRup.lean)
uses the CaDiCaL bundled with Lean for candidate propagation hints.
Each learned clause is reconstructed from implication proofs in the
kernel. The Micromath prefix proof uses its own Boolean encoding and
LRAT lifting. The serialization comparison, physical examples and
cut enumeration are program checks. The unbounded tube embedding and
path trace are hand arguments. No unbounded graph induction is asserted
by the Boolean streams.

## Local moves, one remaining pair and exact boundary transfer

[Hand proofs](../../../../papers/benxiv/goertzel_4cp.pdf#page=61)
· [Lean audit](../../../../lean/fourcolor-classical/MettapediaFourColor/LocalAudit.lean)
· [Conditional endpoint](../../../../lean/fourcolor-classical/MettapediaFourColor/LocalResidual.lean)

A state gives a matching and signs alternating off it. Rank counts
vacancies. A transition charges the symmetric difference of the
matchings. Radius counts the smallest ball containing every endpoint
of a change. Reassigning signs is free.

* With arbitrary setbacks, all states communicate in steps of at most
  six edges in the union of two balls of radius two. Six is optimal
  even if only maximum-cut starts must be handled. The balls can be
  far apart. This leaves the uniform single-ball question open.
* With strict descent, neither a uniform radius nor a uniform number of
  edits works from arbitrary starts. On the very same normalized
  spheres, allowing ties permits slides within radius one. Every
  maximum-cut start also has a bounded strict solution there.
  More generally, given a terminal witness, every bare maximum
  cut admits strict descent with at most thirty edits per step.
* Even with ties, [polar tubes](../../../../lean/fourcolor-classical/MettapediaFourColor/LocalPolarEndpoint.lean)
  can require unbounded radius from a dense initial matching.
  The first change must release one edge near each pole. Four
  scattered edits suffice to start a width-24 repair. One spare
  pair restores locality at radius twelve on this family.
* A pentagon in a minimal obstruction supplies a state with two vacancies.
  A candidate change can be evaluated by matching twice on the loose
  vertices and cancelling common capacity. The missing geometric
  implication is `ResidualGain`. Connectivity alone cannot create a
  terminal witness.
* On two banks of m strands, a staggered band of at least 4m(m+2)
  layers with cyclic relative permutation communicates between any two
  balanced words. The proof carries both complete cap witnesses. It
  excludes these bands from a minimal obstruction.

The Lean target is `MettapediaFourColor.LocalAudit` in the classical
package. The audit checks 175 roots and 43,132 transitive declarations
for the standard axioms and required internal dependencies. The
classical configuration certificates, discharging and finished theorem
are excluded. Structural minimality occurs only in the reduction to
the conditional endpoints. The extracted colouring and matching
theorems do not assume noncolourability as a source of favourable
matching or crossing choices.

### Small graph controls

Use the [same tool versions](#reproduce) and fresh output directories.

```sh
python3 -B local_reach.py
python3 -B local_ribbon.py
python3 -B local_partner.py
python3 -B local_clock.py
bridge=upstream/MettaKernel/Curriculum/Micromath
python3 -B local_laws.py "$UM" "$bridge" "$DK" run-local
python3 -B local_trap.py "$UM" "$bridge" "$DK" run-trap
python3 -B local_shadow.py "$UM" "$bridge" "$DK" run-shadow
```

[local_reach.py](local_reach.py) keeps the full matching, the signs up
to common reversal and the best rank to date when required. On the
dodecahedron there are 2,155 states, 2,095 distinct matching masks,
125 admissible fields and 7,750 unordered pairs of different fields.
The predicted minimal conflict support is simultaneously attained
for every pair. In 60 fields, two individually attainable vacancy
requests can be incompatible. The following thresholds are separate
optimizations for width and radius. Each triple gives the best
maximum-cut start, the worst maximum-cut start and the worst legal start.

| Model on this graph | Width | Radius |
|---|---|---|
| Strict | 1, 6, 7 | 1, 3, 3 |
| Non-increasing | 1, 6, 6 | 1, 2, 2 |
| One or two spare pairs | 1, 6, 6 | 1, 2, 2 |
| Unrestricted | 1, 6, 6 | 1, 2, 2 |

[local_trap.py](local_trap.py) has a 32-vertex rank-two start.
With non-increasing rank there is no other legal matching within
radius two, even allowing every possible new sign assignment. No
move of width three changes the matching either. With one spare pair,
three radius-two edits finish. [local_ribbon.py](local_ribbon.py)
computes the joint two-site exchange on this example and on a
28-vertex graph. [local_partner.py](local_partner.py) gives two odd
cycles on 36 vertices. All twenty direct surgeries fail and two
changes to a partner matching finish.

[local_clock.py](local_clock.py) replays a 20-step periodic choice
on an actual triangulated disk and a two-exchange escape.
[local_shadow.py](local_shadow.py) tests a different disk. Every
extension after arbitrary recolouring splits all four old colour
classes. No nonconstant observation of the old colour can be recovered
from the new one at every exterior vertex. Two Kempe switches cannot
suffice and three do. Planar rotation and cut checks on the fixtures
and breadth-first searches are program checks. The graph-theoretic
claims on the explicit 17-vertex adjacency also have direct Lean
proofs in LocalShadow, LocalShadowBit and LocalShadowMove.

### Micromath checks

The [thirteen laws](local_laws.py) check conflict necessity, padding,
uniqueness, cooling, persistence, the square at a disputed turn, the
local cancellation behind the cost comparison, two shared-phase
identities, both directions of the crossing rule, preservation of a
colour excess and the exterior clock step. The layer reader compares
all constraints with their meanings on all 1,024 assignments. The two
larger streams check the obstructions by quantifying all new matching
and sign bits or all new vertex colours and both observation maps.
Each stream has a shared formula dictionary and a typed Dedukti join.
These are conjunctions of separately proved facts. The unbounded
induction, graph-to-formula interpretation and searches are outside
the Micromath claims. Changed conclusions, a missing premise on the
first law and a broken typed join are negative controls.

| MiPROOF measurement | Thirteen laws | Matching obstruction | Colour obstruction |
|---|---:|---:|---:|
| Component instructions | 197,718 | 502,199 | 831,394 |
| Link and export instructions | 33 | 11 | 11 |
| Total instructions before END | 197,751 | 502,210 | 831,405 |
| Proof bytes | 1,922,037 | 5,196,067 | 8,715,141 |
| Zstandard level 9 bytes | 1,249,235 | 3,684,383 | 6,550,103 |
| Stock checker, ms | 10.3 | 26.5 | 44.6 |
| Alternate checker, ms | 9.6 | 25.4 | 43.1 |

Times are medians of seven local warm runs including process startup
and excluding generation. In table order the SHA-256 values of
`all.ump` are

```text
f62e48c971b40a9b9464c27602ac1fab01a71c112ffc58db5910efea81208852
9b4da9d95bdb76c86cc0ccf4b7b02aa11298d35bfee898da20e082dfa99fb273
2e77a8944ca56de8079bfa4832b56ac99c5606c2bc24c8bd9c5eaa3171f1ac20
```

### Sharp thresholds on cyclic covers

```sh
python3 -B local_crown.py "$UM" "$bridge" "$DK" run-crown
```

[local_crown.py](local_crown.py) reads the 38-vertex rotations and three
tours in the Lean sources. It recomputes the mates, sign requirements,
six fixed port signs, radius and best rank to date, including the
temporary setback in the single-edit tour. These are Python controls.
All three tours end in the same complete state.

Two Micromath results apply independently to each sheet. In the first,
an arbitrary subset of 47 edges meeting every one of twelve odd faces
and having size at most six must contain six specified edges. In the
second, on nine edges, no matching that covers sites 27 and 32 retains
three specified pairs. The first uses the seam displaced around the
pentagons. The second uses the original seam. The readback tests 560
inputs, including all 512 patterns on the nine edges of the second law.
The proofs quantify over all inputs. The typed join is a conjunction.
The incidence interpretation, arbitrary number of sheets, surface
geometry, counting and legality of entire histories are proved in Lean
through `Crown.exact_steps` in LocalCrownLaw.

The two components use 85,070 and 3,861 instructions before export.
With 11 more for export and linking the stream has 88,942 instructions
before END, 843,257 bytes, or 650,339 bytes at Zstandard level 9.
Median verification times by the same method are 5.1 and 4.7 ms.
SHA-256 of `all.ump` is
`5454b3417cf8b194d6e5a33a61a712e5f120eab92d5ab286896308b30d1223c7`.

### Six edits and the two starts on the dodecahedron

[LocalSixEdits](../../../../lean/fourcolor-classical/MettapediaFourColor/LocalSixEdits.lean)
proves unrestricted connectivity. [LocalSixSharp](../../../../lean/fourcolor-classical/MettapediaFourColor/LocalSixSharp.lean)
proves the exact universal threshold for reaching a terminal state
given that the input admits a Tait colouring. At one maximum cut of
the dodecahedron even unlimited width-five histories leave the
initial matching unchanged. Another maximum cut admits strict
single-edge additions. The proofs use the same embedded graph.

```sh
python3 -B local_six.py "$UM" "$bridge" "$DK" run-six
```

[local_six.py](local_six.py) takes the six paired paths from
[LocalCubeTile](../../../../lean/fourcolor-classical/MettapediaFourColor/LocalCubeTile.lean).
A Python check compares their edges with the labelled dodecahedron.
Each pair sees four corners of a cube. The stream proves four Boolean
laws joined by conjunction.

* A split at a tip requires a new edge there and displaces the
  middle edge. Two equal corners force the opposite sign at their tip.
* A tile with positive minimum cost has at least that many uncut
  edges. The zero case follows by nonnegativity.
* Nonconstant corner signs cost at least six edits across the tiles.
* Nonconstant corner signs cost at least six uncut edges. For constant
  corners each tile costs at least one.

The last two use the same corner ordering and share subexpressions
for the twelve splits. All constraints are read back on the full
ten-bit input space. Dropping nonconstancy in the edit bound gives a
rejected challenge. The implication for arbitrary walks, the cut
and embedding checks and the unbounded upper bound are proved in Lean.

The components use 11,088, 15,950, 51,313 and 68,319 instructions.
The linked stream adds 15 for export and linking, giving 146,685
before END, 1,398,291 bytes, or 1,052,301 bytes at Zstandard level 9.
Median verification times by the same method are 7.9 and 7.5 ms.
SHA-256 of `all.ump` is
`d7a4afdff587691160307b4b810a0dc60c41d2edab04a50acf4a35b160cc4a88`.

### Strict repair with a supplied target

[LocalEscort](../../../../lean/fourcolor-classical/MettapediaFourColor/LocalEscort.lean)
constructs a path with strictly decreasing rank from any bare
maximum cut, given a Tait colouring. At most thirty matching edges
change per step. Signs can change globally. See the article for the
density argument and the invariant that makes the steps strict.

```sh
python3 -B local_escort.py "$UM" "$bridge" "$DK" run-escort
python3 -B local_palette.py "$UM" "$bridge" "$DK" run-palette
python3 -B local_polar.py "$UM" "$bridge" "$DK" run-polar
python3 -B local_strict.py
```

[local_escort.py](local_escort.py) links five Boolean laws.

* Net receipts at a vacant vertex respect the capacity of three,
  given the local restrictions on double payments and transfers.
* Complementing a path changes the equal-sign test precisely at
  its two end cuts on the target complement.
* Cooling a vertex never increases the count of compulsory edges
  outside a fixed matching. One proof serves both matching bounds.
* Toggling incident edges by a parity correction fills a vacancy
  and preserves a matched vertex on a degree-two complement.
* A marked seam vertex with two adjacent spine neighbours forces
  a mark on the opposite triple of the two-spine construction.

The Boolean circuit for each law is read back on all ten-bit inputs.
Removing spine adjacency and corrupting a join are rejected. The
geometric hypotheses, the counting arguments and the unbounded
inductions use Lean. The five components use 16,965, 17,159, 11,754,
19,916 and 15,786 instructions. Exports and joins add 17, giving
81,597 before END, 774,825 bytes or 515,733 bytes at Zstandard
level 9. Median verification times by the same method are 4.75
and 4.25 ms. SHA-256 of `all.ump` is
`b738c1f9a651377ff3a8e0fbb2c1e69d0de70687b7a84eccf6fdc0f07704276c`.

[local_strict.py](local_strict.py) is a separate executable control.
It checks all 9,150 eligible state–target pairs against the full
dodecahedron state graph, including 295 steps that cool a field.
It also constructs four two-spine examples of 50 to 194 vertices.
The largest observed steps change seven and nine edges respectively.

[local_palette.py](local_palette.py) reads the 31-vertex triangulation
and the old exterior colours from `LocalPaletteDisk`. A common two-bit
translation preserves a proper edge. In every complete solution each
of the four translations occurs on some exterior vertex. The second
claim has a free variable for the proposed missing translation. The
script checks the graph, reads back every individual circuit constraint
on its full input space and finds a shortest three-switch repair. Lean
also proves the obstruction for arbitrary renamings of the old colours
and verifies three actual connected-component switches.

The linked proof uses 16,994 and 350,861 instructions plus 11 for
exports and joins, hence 367,866 before END. It occupies 3,773,418 bytes
or 2,830,164 with Zstandard level 9. Median verification times by the
same method are 20.12 and 18.95 ms. Both checkers accept the complete
join and reject a weakened one. The SHA-256 of `all.ump` is
`7e1fc59554c92eb70902ef5bff8c6837754202a960fce1bd73cb3732ecce2a9f`.

[local_polar.py](local_polar.py) proves four local steps for the
three-rung tube. A held input propagates through a rung when a second
vacancy of the pole sign is forbidden. A split in the incoming marks
costs a split or a wire change. One marked rung alone cannot feed an
intact pair at the next row. Finally, the four-phase and three-phase
sign patterns satisfy the rung and wire checks, including the switch
of period. All ten-bit inputs to the combined statement are read
back. Dropping the vacancy restriction and corrupting a join are
negative controls. The global geometry, repetition and vacancy
accounting are proved in Lean in `LocalPolarEndpoint` and its imports.

The four proofs use 9,736, 8,460, 9,027 and 34,875 instructions plus
15 for exports and joins, hence 62,113 before END. The proof occupies
588,739 bytes or 399,240 with Zstandard level 9. Median verification
times by the same method are 3.77 and 3.36 ms. Both checkers accept
the linked result. SHA-256 of `all.ump` is
`e6d1bf7285a437d719848c32fa7a8e17ca9949f9f66628bd636284f81331b2e8`.

The program separately checks all continuations fixing one pole with
two to four rows (7, 13 and 22 candidate matchings per pole, one
eligible in each case). It also plays both schedules on graphs with
92, 164 and 524 vertices. Use the same four arguments as for the
other local Boolean proofs.

[local_helix.py](local_helix.py) proves the joins and colour exclusions
for nine pairs of segments on three interleaved rails. The first
circuit checks both repeating blocks and tails. The second checks
that each repeat returns to the same ordered pair in four steps.
The word before the first step and the two letters after the last
step are part of the interface. Use the same four arguments as above.
The generator also tests the geometric construction on actual
triangulations, including five small-cut checks on their cubic duals.

The two proofs use 253,475 and 182,197 instructions plus 11 for exports
and joins, hence 435,683 before END. The proof occupies 4,302,904 bytes
or 3,300,666 with Zstandard level 9. Median verification times by the
same method are 22.81 and 20.88 ms. Both checkers accept the linked
proof and reject identifying the initial colours. SHA-256 of
`all.ump` is
`8cf64fa7ef36c214a0afd8c2e56a0ce86595b47d085b64236fd03532da762ef4`.

Lean proves the equal-spacing construction for arbitrary lengths, the
lower bound on bag size and the transfer from a face chart to a strict
gain. For unequal spacing, Lean proves the transfer from a cyclic word
and six pin colours. [helix_spacing.cpp](helix_spacing.cpp) supplies
the finite part of an independent computer-assisted existence argument.
Run it with

```sh
c++ -std=c++17 -O3 -Wall -Wextra -pedantic helix_spacing.cpp -o spacing
./spacing
```

It reconstructs circular words in all 64,674 reduced cases, checks
each word against both sets of fans, inserts one four-letter repeat
in every long gap simultaneously, and checks the new word directly.
Every repeat preserves two consecutive colours and the parity of
the remaining arc. The program also checks a 17-position example
where identifying all six pins with the corresponding interior
positions fails. The manuscript gives the reduction to these cases.

### Folded ladders and a shared exterior

```sh
python3 -B local_fold.py "$UM" "$bridge" "$DK" run-fold
```

[The local proof](local_fold.py) links three Boolean claims.

* A five-edge path with alternating signs has opposite signs at its ends.
  Closing by identifying its ends or by a two-edge detour forces an
  equal-sign edge. This covers the pentagons and heptagons together.
* On a path of eight vertices the three rungs and four vertical edges
  give complementary matchings. Both contain every equal-sign edge
  exactly when one phase bit determines the alternating signs.
* If an exterior replacement keeps every previously free port free,
  it preserves both interior occupancy requests at that port.
  The two interiors share the replacement. Dropping the reservation
  admits a collision, which the negative control tests.

Dedukti checks the join. The two Micromath checkers accept the linked
proof and reject the changed reservation statement and the broken
target. The 10,103, 24,451 and 8,431 instructions and 13 linking
instructions give 42,998 before END. The proof uses 406,995 bytes
or 280,596 with Zstandard level 9. Median warm replay times over seven
runs including startup were 3.16 ms and 2.62 ms. The SHA-256 of
`all.ump` is
`66473ce5998266ad4ebbc4e8b2ea5e003b09d6ed3f756ece64b7c4290dcdb5d7`.

[Lean](../../../../lean/fourcolor-classical/compositional/README.md)
supplies the spherical embedding, disjoint cycles, proof for arbitrary
lengths, matching-size comparison and the walk from the chosen cut.
The Micromath instruction count covers only the three local statements.

## The last pair and shared edges

Run the following from the repository root, using the same inputs as
the folded ladder checks and a fresh output directory for the proof.

```sh
cd tools/fourcolor/micromath/embedded
python3 pair_complement.py
python3 pair_laws.py "$UM" "$CURRICULUM" "$DK" "$OUTPUT"
```

[The graph control](pair_complement.py) uses the same 36-vertex dual
as [the original path exchanges](augment.py). It checks the embedding
and short cuts, reconstructs the signs from each starting matching and
checks uniqueness of the optimum for those signs. For each of the 108
perfect matchings with bipartite complement it measures the overlap with
the initial matching. The two minima are one and two. At each minimum it
tests the permitted edit regions against explicit completions and repeats
after removing each permitted edit in turn.

[The Boolean proof](pair_laws.py) checks three local facts.

1. Releasing a shared edge adds demand at its endpoints. At each vertex,
   exactly one of the two remaining incidences is selected after toggling
   precisely when the toggle parity equals the demand.
2. On any closed side, two paths meeting at a common port compose by
   adding their release parities modulo two.
3. Given two separated endpoints and one release, the four demands are
   even in each component exactly when the two new endpoints reach
   opposite old endpoints. Two bits label the at most four components
   meeting the demands. Dropping separation gives a false claim.

The serialized claims are checked on all 1,024 inputs and the joined
proof is checked by both Micromath checkers. They reject the altered
bridge claim and the broken target. The three proofs cost 16,794, 13,638
and 54,384 instructions, plus 13 to link, totalling 84,829 before END.
The proof is 807,755 bytes, or 584,967 at Zstandard level 9. Median warm
replays over seven runs including startup took 4.79 ms and 4.49 ms.
SHA-256 of `all.ump` is
`637662b8aa81e41ddfd5b5921e5edbce9da66d5dcb1b9b1b5bc09992c92e9991`.

[Lean](../../../../lean/fourcolor-classical/compositional/README.md)
supplies the global matching, component and reconstruction arguments.
The finite graph control is a separate Python calculation.

[Joint parity selection](pair_split.py) is a Python control for the
[Lean region theorem](../../../../lean/fourcolor-classical/MettapediaFourColor/LocalSplitFinish.lean).
Run `python3 -B pair_split.py` with NetworkX installed. Of 283 perfect
matchings of the cubic dual, 108 leave a bipartite complement. For each
of the two starting matchings the script checks a minimum terminal
support, all single-edge deletions from that support, and a five-edge
choice that passes both parity tests separately but fails them jointly.
The minimum terminal supports have sizes 13 and 11. These counts come
from direct enumeration and are separate from the Boolean proofs.

## Choosing an incident face

```sh
cd tools/fourcolor/micromath/embedded
python3 -B site_orbit.py
python3 -B contact_laws.py "$UM" "$CURRICULUM" "$DK" "$OUTPUT"
```

[Graph replay](site_orbit.py) uses NetworkX on two 52-vertex graphs.
A node is one perfect matching. An exchange goes to a matching that
shares just one edge, the mark, with the current one. The starting
graph comes from the plantri-derived [clock example](local_clock.py).
Three diagonal flips in the dual give the second graph. The script
compares all 51 matching and 10 rotation fields with the Lean input.

The second graph has 2,538 perfect matchings, including 960 with
bipartite complement, and 12,733 pairs meeting in one edge. One
nonagon confines six starting matchings to a cycle. Every one has
a successful exchange through the pentagon on the other side. Lean
checks the [closed class and exits](../../../../lean/fourcolor-classical/MettapediaFourColor/LocalNonagonChoice.lean).
The larger population counts here are Python results.

For each pentagon and each contact with another pentagon or hexagon,
try all matchings that have a partner at the contact edge. The search
permits a different mark at each step. On the first graph the greatest
distance to a bipartite complement falls from five using the pentagon
to three using both faces. On the second graph both maxima are two.
These distances count exchanges of whole matchings. They say nothing
about the number of edges changed by one exchange.

[Contact laws](contact_laws.py) gives four Boolean proofs. One common
arc test covers pentagons and hexagons. For the shorter arc identify the
last two positions and switch off the disappearing edge. With the ends
in separate components the test finds exactly one link or a middle
edge on a spare cycle. Two directions of the phase test express when
two pieces can choose the same alternating phase on a cycle. The last
proof checks that a seven-sided face receives at most three pairwise
nonconsecutive incidences. Lean supplies the graph interpretation, the
arbitrary-length cycle operations and the Euler count.

All 1,024 inputs to the joined challenge are read back. Both checkers
reject the altered claim forcing a link without the spare-cycle option
and the broken join. The proofs cost 16,257, 8,358, 7,426 and 12,279
instructions plus 15 to link. The combined stream has 44,335 instructions
before END, 419,733 bytes or 275,256 bytes at Zstandard level 9.
Median warm replays over seven runs including startup took 2.91 ms and
2.63 ms. SHA-256 of `all.ump` is
`1c39d1c3d496c4f8f1962385c3e15dd2d80a4c1a7b330879a8ec7a2698643d8e`.

### Testing both sides of the matching cut

Run `python3 site_belt.py` to compare the
[dual separation argument](../../../../lean/fourcolor-classical/MettapediaFourColor/LocalDualBypass.lean)
with the graph of whole partner exchanges on the same two spherical maps.
The input here is an unfinished perfect matching with at least one partner.
Any edge that can be shared with a partner is an available mark. A bypass
connects the original endpoints after all available marks are removed.
In the dual keep just the available marks and delete the original link.

| Geometry | First map | Nonagon map |
| --- | ---: | ---: |
| No bypass, one exchange succeeds | 942 | 644 |
| A bypass, one side cannot reach a large face, one exchange succeeds | 512 | 505 |
| Both sides reach large faces for every mark, one exchange succeeds | 35 | 74 |
| Both sides reach large faces for every mark, two exchanges required | 6 | 0 |

All six failures of a single exchange have exactly the mark 47–48, between
a heptagon and an octagon. Large faces by themselves do not force failure.
These are finite Python controls. They count whole matching exchanges
and do not bound the number of changed edges in a legal signed-state move.

### A protected return at a pentagon

```sh
python3 -B cap_exchange.py
python3 -B cap_return.py
python3 -B cap_laws.py "$UM" "$CURRICULUM" "$DK" "$OUTPUT"
```

Use a fresh output directory for each proof. The
[graph control](cap_exchange.py) constructs four concentric cycles.
The three examples have 34, 42 and 86 vertices and largest face sizes
6, 8 and 18. For the chosen mark on each, two of the four exterior
phases finish directly. In the other two the script deletes the short
edge, finds the surviving long path, checks the entire new matching,
and checks the actual bipartite complement. The examples test the
[Lean exchange](../../../../lean/fourcolor-classical/MettapediaFourColor/LocalCapExchange.lean).

[Four Micromath proofs](cap_laws.py) check propagation of the phase
through a hexagon, agreement of two labels at a turn, the contradiction
from one change around a closed wire, and preservation of the common
edge condition on pasting. Lean supplies the incidence hypotheses,
the path argument, planarity and induction over arbitrarily many cells.

The four parts use 9,194, 8,761, 8,236 and 8,469 instructions. The join
adds 15. The combined stream has 34,675 instructions before END and
328,129 bytes, or 210,834 bytes at Zstandard level 9. Median warm replay
times including startup over seven checks were 2.45 and 2.15 ms. The
input readback covers all 1,024 assignments. Both checkers reject the
missing label agreement and the broken join. SHA-256 of `all.ump` is
`500c4fd6d405fea9f47de03913a57e07eecaba7d01867f821ab15d9146f67585`.

[Testing the choice of face](cap_return.py) uses the two 52-vertex
spheres from the site tests. Each row is an unordered pair of unfinished
perfect matchings sharing just one pentagon edge, with both sets of marks
forming cuts. The test seeks a partner with an even-cycle complement,
retaining either matching. Incident choices use either face on the common
edge. A remote choice uses a third face with marks of each cut on both
sides of the other.

| Sphere | No such third face | Both choices succeed | Only remote succeeds | Only incident succeeds |
| --- | ---: | ---: | ---: | ---: |
| Upper | 567 | 331 | 28 | 5 |
| Nonagon | 488 | 229 | 7 | 13 |

In the first column an incident choice always succeeds. The script prints
a matching pair for each failure of a fixed preference. These are finite
Python tests. Lean proves the necessary third-face condition under the
stated hypotheses. The next example defeats the combined choice.

### Two changes of partner

```sh
python3 -B twin_cut.py
```

[The test](twin_cut.py) changes five edges of the triangulation in
`local_clock.py` and uses its 52-vertex cubic dual. It regenerates the
13 graph and rotation fields and the 158 matching, side and path fields
used by Lean. It also checks the short separators and enumerates 2,681
perfect matchings. Of these, 953 have two-colourable complements.

The two distinguished matchings share the edge 6–17 between pentagons.
Either choice of retained matching has nine possible marks, each with
exactly one partner. None of the eighteen choices finishes immediately.
Every one of the sixteen changes of mark admits a finish after one more
exchange. The exhibited final detours have at most eleven edges.

The [Lean proof](../../../../lean/fourcolor-classical/MettapediaFourColor/LocalTwinCut.lean)
uses propagation along paths to establish exhaustiveness. It checks
the separating bits and final detours directly. The Python enumeration
is a separate test. No Micromath certificate for this sphere is included.

## Sharing a departure and closing a loop

```sh
python3 -B departure_network.py
python3 -B departure_laws.py "$UM" "$CURRICULUM" "$DK" "$OUTPUT"
```

[Ten Boolean laws](departure_laws.py) cover exact arrival, two
colliding requests, a forbidden departure, a spare edge, copying it,
the one-step cost inequality, stability of a bit update, and the
impossibility of a single change around a four-link loop. Two further
checks establish the link inequality and preservation of required
edges when trimming intersecting cuts. The
[Lean development](../../../../lean/fourcolor-classical/compositional/README.md#choosing-once-for-a-whole-network)
handles graph incidence and induction over histories.

The parts use 17,088, 2,795, 3,032, 3,957, 17,390, 14,703, 11,257,
8,129, 12,603 and 9,259 instructions. The join adds 27. The stream has
100,240 instructions before END, 950,146 bytes raw and 628,629 bytes at
Zstandard level 9. Median warm replay times including startup over seven
checks were 5.51 and 5.06 ms. Readback tests all 1,024 inputs to each part.
Both checkers reject removing the common matching constraint and a
broken final join. SHA-256 of `all.ump` is
`b9c02829d7d7e1e25c69a677c366519a2c252f80bc687449bc921e19b29f2f99`.

[The Python control](departure_network.py) enumerates legal matchings
directly. Sign mask bit i is the sign at vertex i, using NetworkX
numbering. The four fields in each row repeat cyclically on the
dodecahedron.

| Sign masks | Sum of separate minima | Minimum closed cost | Histories attaining all link minima |
| --- | ---: | ---: | ---: |
| 824982, 634006, 694994, 608950 | 36 | 38 | 0 |
| 701606, 861366, 701610, 694950 | 30 | 30 | 2 |

On the octagonal prism each pair of three requests admits a common
start of rank four. All three require rank at least six. A separate
test uses dodecahedral signs 824982, 825042, 832722 with the first
matching fixed to the compulsory edges. Allow changes in a radius-two
ball at vertex 2 followed by one at 13. Exactly one of the 16 histories
finishes. Moving the second centre to 9 leaves 30 histories, ten final
matchings and a best rank of two. Both plans allow every compulsory
conflict. Propagation and the residual matching calculation reproduce
the full set of possible final matchings for each plan.

The diagram test branches from node 0 to nodes 1, 2 and 3. All three
branches reach node 4 and a link joins 1 to 2. Each edge of the spatial
graph receives a separate binary cut in this diagram. For **every** legal
matching at node 4, the test compares the sum of the cut prices with
the cheapest full history ending there. It checks the reconstructed
intermediate matchings as well.

| Graph | Destination matchings | Best price | Best price for rank zero |
| --- | ---: | ---: | ---: |
| Cube | 108 | 40 | 40 |
| Dodecahedron | 25 | 95 | 114 |
| Cube with three overlapping block charges | 108 | 100 | 104 |
| Dodecahedron with the same block charges | 25 | 232 | 277 |

In the last two rows each block charges an edge once if its bit varies
in that block. Charging only for distinct edges changed anywhere on the
dodecahedral diagram gives 18 for a free destination and 20 for rank
zero. These are Python controls for the fixed sign masks and prices.
The graph theorems are in Lean.

## Two cycle labels on a remote face

Use a fresh output directory with the [existing tools](window_laws.py).

```sh
python3 -B cycle_window.py
python3 -B window_laws.py "$UM" "$CURRICULUM" "$DK" "$OUTPUT"
```

[The graph test](cycle_window.py) starts with two unfinished matchings
sharing exactly one edge at a pentagon. Deleting the possible marks
of at least one matching leaves the graph connected. Try the two
complementary cycles through one end, then the other. Next allow each
cycle to grow to any connected union of whole cycles still excluding
the other end. When no remote face sees all four transitions for a
choice, verify the predicted finish by searching actual partners.

| 52-vertex graph | Pairs | Detected using cycles alone | Additional pairs from unions |
| --- | ---: | ---: | ---: |
| Upper | 1,244 | 605 | 269 |
| Nonagon | 1,198 | 494 | 222 |
| Twin cut | 1,147 | 405 | 214 |

Counts are program checks. Each pair counts once. An undetected pair
can still have a successful exchange.

Run `python3 -B circuit_selection.py` for the
[intersection and circuit tests](circuit_selection.py). This includes
all unfinished pairs at pentagons on the same three graphs, even when
both sets of marks are cuts. Each of the two orientations is checked
against all connected choices. Missing either intersection predicts a
finish retaining either matching. Here are the pair counts.

| Graph | Pairs | Missing contact | Both contacts and both finishes |
| --- | ---: | ---: | ---: |
| Upper | 2,175 | 1,441 | 734 |
| Nonagon | 1,935 | 1,204 | 731 |
| Twin cut | 1,931 | 1,038 | 878 |

The unit for the next test is a retained matching, an oriented
pentagonal mark and a simple circuit of length at most nine through
the second end avoiding the first end's complementary component.
For each such request, the phase test and the pair test agree with
exhaustive search over whole partners. Of 1,862 requests possible
one edge at a time but impossible together, 207 have the retained
matching already pairing all circuit vertices except the second end
along circuit edges. The three graphs contribute 98, 54 and 55 of
these respectively. This is a finite control of the
[shared partner law](../../../../lean/fourcolor-classical/MettapediaFourColor/LocalCapJoint.lean).
The existing phase and consistency proofs in [contact_laws.py](contact_laws.py)
cover the two-piece Boolean test on one cycle. The arbitrary family
theorem and graph interpretation are proved in Lean.

Nine unfinished matchings in these graphs admit a partner but no
one-exchange finish. After one partner change, retaining the new
matching and allowing any pentagonal mark, the shortest isolating
circuits have lengths five (seven starts) or nine (two starts).
These are minima for that test, with no universal length bound inferred.

[Three Micromath laws](window_laws.py) explain the last step of
[the face argument](../../../../lean/fourcolor-classical/MettapediaFourColor/LocalCapWindowFace.lean).
Without diagonals, missing the top, left or right side makes a
bottom crossing the change of a single bit or a corner indicator.
The proofs take 6,930, 11,624 and 11,968 instructions, with 13 more
to link them. The 30,535-instruction stream occupies 289,375 bytes,
193,528 with Zstandard level 9. Median warm checks over seven runs
including startup were 2.15 and 2.14 ms. Both checkers accepted the
linked proof. The controls reject allowing a diagonal and breaking the
join. The stream proves the local truth laws. Lean proves the
[geometric implications](../../../../lean/fourcolor-classical/MettapediaFourColor/LocalCapWindowSupply.lean).

```text
challenge  7ab3bc945d9744cdd6f8aa845c5ab9851de3290f8daf3e4d282cdb2efd416330
proof      1b47b762099216cea29c73aa634baee1b9eb0de982d6e4c0b56110d3a39efaf5
```

### Switching both matchings

Run the [three graph checks](conflict_switch.py) in this directory.
Use a fresh output directory for the [Micromath proof](switch_laws.py).

```sh
python3 -B conflict_switch.py
python3 -B switch_laws.py "$UM" "$CURRICULUM" "$DK" "$OUTPUT"
```

All three graphs are cubic spheres with 52 vertices. The input
triangulations use diagonal changes from the plantri-derived seed
in [local_clock.py](local_clock.py). The program checks the short
separating cuts and enumerates whole perfect matchings, including
both phases of the spare cycle. A direct finish allows a mark to be
chosen and at most one exchange from the retained matching.

| Mark | Conflict circuit | What happens after the first exchange |
| --- | ---: | --- |
| 25–27 | 17 | No new mark touches the spare eight-cycle. Mark 12–16 works on either branch. |
| 7–0 | 7 | Both original marked cycles offer marks, but only marks on the spare 22-cycle win. |
| 9–21 | 13 | Neither branch has a direct finish. Another exchange at 9–21 opens the exit at 1–6. |

The middle row is a program control. The first and last examples
also have Lean proofs. At 9–21 the complete matching changes on a
second eight-cycle outside the original circuit and its conflicting
cycle. The program regenerates the [42 cuts](../../../../lean/fourcolor-classical/MettapediaFourColor/LocalPhaseSquareDecision.lean)
from whole partners. Lean verifies them by tracing forced choices
and reading the old spare phase. The exact length of three exchanges
requires that first mark. In the program, all six other initial
marks give a two-exchange finish.

Micromath checks both directions of the
[local square rule](../../../../lean/fourcolor-classical/MettapediaFourColor/LocalPhaseTransfer.lean).
Two separately legal edits at a fixed mark fit together exactly when
at each vertex one of the edits keeps its old mate. Two bits encode
one of three neighbours. The fourth code is forbidden. Readback tests
all 1,024 assignments to the underlying Boolean inputs. Both proof
checkers accept the joined stream of 48,626 instructions (459,823 bytes).
The controls reject dropping the degree restriction and changing the
joined conclusion. The Lean proof handles graph interpretation, the
arbitrary-length walks and the obstruction to strict descent.

```text
challenge  e78954390af8082f91f1287d79e4ffa5b36bfb25551dbe2a72be6c327b9bb450
proof      6dbc28f1ef4b029c63e7ceb6a1f05bb7d790fe0e3d8c3a5b3002467d92796f6a
```

### Four-port repair

```sh
python3 -B four_port.py
python3 -B port_dual.py
python3 -B port_disk.py
python3 -B port_heptagon.py
python3 -B port_laws.py "$UM" "$CURRICULUM" "$DK" "$OUTPUT"
```

Use a new output directory. [The geometric argument](../../../../lean/fourcolor-classical/compositional/README.md#moving-the-opening-with-the-colouring)
uses two distinct models of the same exchange. The programs test them
on whole named colourings.

* [Four leaves](four_port.py) checks switches independently on a graph
  with the four ports separated. The three earlier examples at 9–21,
  25–27 and 0–7 have 212, 97 and 192 starts up to swapping the two
  matchings. Exactly 295, 135, 67 and 4 need one, two, three and four
  switches. The first mark borders faces of size five and eight.
  Separate five/six examples at 24–41 and 14–34 each need five switches
  for the indicated pair. These minimum distances are program results.
* On a different sphere at 1–3 there are 81 starts. Two are trapped,
  with 36 named fields and 168 directed moves in the closed class.
  [Lean checks closure](../../../../lean/fourcolor-classical/MettapediaFourColor/LocalPortClass.lean)
  with six representatives and actual component partitions. This
  covers walks of arbitrary length. A deterministic pentagon pivot
  solves these starts but on another sphere it repeats after 40 steps.
  A choice of two ordinary switches at that initial mark suffices.
* [Duality](port_dual.py) checks both lifts. Of 229 individual edge
  switches, 27 lifted to more than one vertex switch. Of 361 vertex
  switches, 86 lifted to more than one edge switch. [Disk transport](port_disk.py)
  replays one centre change and a 17-edge exchange, followed by the
  three finishing switches. It also checks the limit of the single
  common opening lemma. On a seven-sided disk a single component swap
  takes 0120323 to 1020323. The only possible opening moves from
  position 1 to position 0.
* [Two heptagons](port_heptagon.py) have only one possible undirected
  mark throughout a whole trajectory allowing switches, slides and
  reversals. In the triangulation dual to the 1–3 example, insert a
  vertex in each of two triangles at each endpoint of the deleted
  diagonal. Keep all old edges. At each new vertex attach a coloured
  icosahedron along the new triangle away from the endpoint. This
  raises the minimum degree to five. There are 68 vertices, or 132
  vertices on the cubic side. The two opposite vertices at the
  diagonal have the same colour, giving a uniform four-port start.

  The program checks the old exterior class of 144 labelled vertex
  colourings. Every switch in the enlargement restricts to a union
  of whole components in the old exterior. Hence the endpoints stay
  equal. On each side the other six neighbours now form two disjoint
  triangles. Both use all three other colours, so no first slide can
  change the mark. The [Lean theorem](../../../../lean/fourcolor-classical/MettapediaFourColor/LocalPortSevenClosed.lean)
  explains why changing sides cannot help. In contrast, if one centre
  is removed, five whole vertex swaps on components of sizes
  13, 25, 24, 9 and 6 give a proper colouring after reinsertion.
  Both tests start with the same colouring. The example is program
  checked. Its separating triangles and its 7–7 contact keep it
  outside the target of selection at short contacts.

  [Handoffs](../../../../lean/fourcolor-classical/MettapediaFourColor/LocalPortSevenHandoff.lean)
  also repair this particular example. The replay starts from the
  same field for all four choices of endpoint and direction. One
  ordinary vertex switch gives a rigid word. A single seven-vertex
  component switch with the two edges open moves the gap to the chosen
  neighbour. The program checks preservation of the entire colour
  class together with the gap. Ordinary switches with only the new
  edge open then finish in 3, 4, 5 and 2 moves respectively. These
  lengths are upper bounds. The general Lean theorem gives mobility.

[Micromath](port_laws.py) proves the four Boolean laws for completion,
stalling, composition of two switches on a triple, and the rim arithmetic
of a pentagon pivot, each in both orientations. Lean proves which
incidences change together and the geometric reachability statements.
The direct stream proves eight cases separately. The shared stream
reuses the first four producers verbatim and proves the remaining
four by [reflection](mirror.py), with a checked substitution at each gate.
Both use identical challenge bytes, eight reserved module slots and
the same compression command (`zstd -3 -T1`).

| Proof | Instructions | Bytes | Compressed bytes | Median stock check |
| --- | ---: | ---: | ---: | ---: |
| Direct | 306,064 | 3,011,635 | 2,255,733 | 15.70 ms |
| Reflected | 153,802 | 1,475,937 | 1,136,235 | 8.43 ms |

Times include startup over five warm runs. The 49.75% instruction
saving applies to this local challenge. Both checkers accept both
streams. Readback tests every constraint on all 1,024 inputs.
Controls reject a wrong orientation, a broken join and the target
obtained by omitting the common sum condition.

```text
challenge  a6e4ad2dc59e641cc0070fd48970cf410cefc241b7b3f8766890fbfb5791e74b
direct     3b09e6424edd79c3649ac085b22e930084aa040595254b08645ecf65a73272bc
shared     11f73b5d61d2bba42da136fa37cec56227b15af4b58882046b833d5b9b446ac5
```

### Two exchanges generate the ten fillings

```sh
python3 -B pentagon_laws.py "$UM" "$CURRICULUM" "$DK" "$OUTPUT"
```

[The disk proof](../../../../lean/fourcolor-classical/compositional/README.md#filling-many-pentagons-in-one-exterior)
uses two kinds of interval. Read cyclically from the left bound.
Call the bounding colours X and Y, the first interior colour Z and
the fourth colour W. The two changes are

    X Z Y Z W   ->   X W Y Z W
    X Z W Y Z   ->   X W Z Y Z

The difference X + Y interchanges Z with W. A single component
can implement each change because of the singleton bounds. In
[the Boolean proof](pentagon_laws.py) the ten inputs are the bits
of four arbitrary Klein colours and a proposed difference. Each
of the ten implications assumes that the palette is injective and
the difference equals the sum at the bounds. It checks uniqueness
of the bounds, the interior run and the next five readings. The
readback checks every constraint on all 1,024 inputs and checks the
list of words against the proper surjective words with ends 0 and 1.
The latter list check is external to Micromath. Lean proves
[exhaustion](../../../../lean/fourcolor-classical/MettapediaFourColor/LocalPortTen.lean),
the component geometry and the equal counts on complete witnesses.

[Reindexing](reindex.py) lets a later circuit use a proof on a
different tuple of wires. Pack the new inputs in two trees. Prove
each old projection reads the requested wire, carry the equations
for the gates to the new inputs, and apply the original theorem.
All of this lowers from Dedukti to ordinary Micromath instructions.
The shared stream uses the first two producers unchanged and
derives eight further applications. It spends 2,518 instructions
on the substitutions and final join.

| Proof | Instructions | Bytes | Compressed bytes | Median stock check |
| --- | ---: | ---: | ---: | ---: |
| Ten separate producers | 447,530 | 4,423,121 | 3,160,056 | 23.84 ms |
| Two producers and eight applications | 93,124 | 887,823 | 658,847 | 5.28 ms |

Both versions use the identical challenge, ten reserved module
slots, `zstd -3 -T1` and five warm checks including process startup.
This saves 79.19% of the instructions on this local statement.
Both checkers reject the target missing the difference condition
and a proof with a wrong projection. Dedukti rejects a repeated
branch and a use of the wrong interval length.

```text
challenge  f2368c4653f38f6f6a605287acd5727bfaca3d1ea9b749ab61e17b22b157e45b
direct     b12b338a4a9cb21941c2f8ac06ab844edd8cf05a855a692a5adabc336ea1b513
shared     5beaab919086ba9a4ab199b9bf67de6922a639fd551fd398a8ef927d4f08f3c7
```

### Passing a colour constraint along two paths

```sh
python3 -B ring_paths.py "$UM" "$CURRICULUM" "$DK" "$OUTPUT"
```

[The path argument](../../../../lean/fourcolor-classical/compositional/README.md#when-paths-share-both-ends)
stores either a forced nonzero end colour or permission to use
both legal colours. Read the five input words as a starting
colour, three anchor names A, B, C and a proposed end colour.
Use the anchor rows A B C and C B A B C.

[The challenge](ring_paths.py) checks initialization and every
extension on these rows. Each extension consumes the message
computed at the preceding site. For legal inputs it asserts that
the new message is valid and accepts the proposed end exactly
when some legal predecessor accepted by the old message differs
from the proposed end. The predecessor quantifier ranges over
the three nonzero colours. The same A, B, C wires are used at
every occurrence. Dedukti checks the substitutions, including
substitution of computed signals for the first message.

| Proof of the eight prefix equations | Instructions | Bytes | Zstandard bytes |
|---|---:|---:|---:|
| Separate producers | 208,331 | 2,020,533 | 906,790 |
| One initialization, one update and six applications | 43,720 | 414,748 | 301,282 |

The measurements use the same challenge and `zstd -3 -T1`.
The join uses 1,243 instructions. Sharing saves 79.01% of the
instructions and 66.77% of compressed bytes for these equations.
The stock and independent checkers accept both streams and reject
a missing nonzero condition and a wrong projection. Readback tests
all 1,024 binary inputs against explicit sets of reachable names.
The induction for arbitrary lengths, the three-path theorem and
its four-path obstruction are in Lean. The full Four Colour proof
stream is unchanged.

```text
challenge  db3c678089076bb7548e99275d6e9480f571e9c4c7171ebde355bf8d531b5ca0
direct     cd42ededd7950a34086d8cf93ac68d7b9ff7c781816a584bd1b77d055bb18736
shared     cc81725b7630b558f9202d2932a60902313c8c3074af4d518a95503bf2f46468
```

### Rotating names on four faces

```sh
python3 -B face_rotation.py
```

[This program](face_rotation.py) uses the locked opening of
[four_port.py](four_port.py). At this start it checks both
directions of propagation for every permutation moving the gap
colour. Two whole exchanges followed by one directed rotation
on four faces give distinct edge colours at every cubic vertex.
It compares the packed inputs against the [Lean proof](../../../../lean/fourcolor-classical/MettapediaFourColor/LocalPortPushReturn.lean).
This is a geometry replay. It generates no Micromath certificate.

### One exchange and a splice

```sh
python3 -B face_splice.py
```

[The replay](face_splice.py) compares the two complete fields at
the original mark with the [Lean construction](../../../../lean/fourcolor-classical/MettapediaFourColor/LocalPortPushSplice.lean).
Ten pairs are forbidden by the six-face cut. Exactly one of the
24 permutations fits.

For each of the 36 named fields in the closed class, keep that
field outside. Vary the second field by whole component exchanges.
For each alignment and both orientations, start at one tip of
the gap and include every neighbour forced by the proposed name.
Reaching the opposite tip rules out that orientation. Otherwise
the forced set itself works.

| Fewest exchanges before a splice | Fields | Of those, fields with all four arms equal |
|---:|---:|---:|
| 0 | 12 | 0 |
| 1 | 18 | 12 |
| 3 | 6 | 0 |

All 168 directed moves are checked against physical components.
The distances and uniqueness are program results. The six cases
requiring three exchanges are intermediate fields. Allowing both
fields to move changes the question. This test generates no
Micromath certificate.

### Pairing four ends in the same components

```sh
python3 -B phase_chord.py
python3 -B phase_pairs.py "$UM" "$CURRICULUM" "$DK" "$OUTPUT"
```

[The graph replay](phase_chord.py) opens one more zero by a
simple circuit, then tries each nonzero direction on the new
field. It tests all three pairings and applies the walks to the
same edge assignment, checking all incidences afterwards.
On the locked 52-vertex example the switch uses a circuit of
length 22 and two crossed walks. On the pivot and five-switch
examples the selected circuits have lengths 8 and 16. In the
last example the unique working simple return uses the repeated
arm colour. Limiting the first direction to the two original
perfect matchings would miss it.

The six starts up to renaming in the locked class have 0, 1, 2,
3, 3 and 3 successful choices of chord, simple return and second
direction, in increasing order. The zero case has port word
`1 1 3 3` and an ordinary switch takes it to a successful start.
This is a program check. It rules out using one simple return with
no preparation on every intermediate field. It leaves the equal-arm selection
problem open.

[The Boolean challenge](phase_pairs.py) uses four two-bit labels.
Only the components meeting an endpoint need names. Every
component has even multiplicity exactly when one of the three
pairings joins equal labels in both pairs. Check this equation
on the input and after each of the three possible arrangements
of two optional links. Joining two components changes all their
occurrences. Readback tests the 1,024 binary inputs against the
transitive closure of the link relation. [Lean](../../../../lean/fourcolor-classical/compositional/README.md#when-a-second-gap-helps)
proves which walks are available and how their changes combine.

| Proof of the four equations | Instructions | Bytes | Zstandard bytes | Median check |
|---|---:|---:|---:|---:|
| Separate producers | 251,849 | 2,469,819 | 1,449,755 | 12.88 ms |
| One proof and three substitutions | 62,516 | 599,714 | 469,569 | 3.81 ms |

The two streams use one identical challenge, four reserved slots
and `zstd -3 -T1`. Times include startup over five warm checks.
The shared join costs 836 instructions. Sharing saves 75.18% of
the instructions and 67.61% of compressed bytes for this statement.
Dedukti rejects duplication at the first join. The stock and
independent checkers reject a target dropping the third pairing
and a proof with a wrong projection. The full proof stream is
unchanged.

```text
challenge  fa3336adde0e2bb03e7f5d0de310cdf0a359aaafe91030f182098d6637deb876
direct     3cd779d3a4ed666f1c72fcdaf665b04a95995d7e237e18e2aa13ee22a40c0233
shared     ba2f4f8b4b219b31397ddec3fdd4d286bd246daadaeddb7080b40ec85e1a02ae
```

## Exactly two changes of direction

```sh
python3 -B phase_overlap.py
```

[The replay](phase_overlap.py) fixes a 54-vertex cubic sphere with
a gap at 28--34 between two pentagons. It checks the embedding,
short cyclic cuts and two actual perfect matchings giving the start.
Each round may toggle any union of cycles by one nonzero value.

The first check enumerates first moves creating at most one new
gap. Once the changes on zero and `a` edges are fixed, paths on the
other two colours pair their odd ends. Any further freedom is an
independent flip of a whole remaining circuit. The 416 first choices
include movement of the old gap. Neither possible second direction
passes the component test for any of them.

The second check uses the [Lean overlap criterion](../../../../lean/fourcolor-classical/MettapediaFourColor/LocalPortPhaseExact.lean).
Among 3,901 perfect matchings it counts each once at its cheapest
first direction. A match passes if its complement has only even cycles.

| New gaps | Failing | Passing with old gap kept | Passing with old gap filled |
|---|---:|---:|---:|
| 0 | 7 | 0 | 0 |
| 1 | 60 | 0 | 0 |
| 2 | 88 | 14 | 17 |

Both positive cases reconstruct the intermediate and final fields and
check the changes edge by edge. Ordinary four-port distance is four.
These are finite Python checks. The general cost equivalence is proved
in Lean. No Micromath certificate size is attributed to this replay.

## Reconnecting the strands of several alternating circuits

```sh
python3 -B phase_turn.py
```

[The replay](phase_turn.py) uses the 54-vertex two-round obstruction
and the 52-vertex four-port lock. Each specified pair of alternating
circuits is vertex-disjoint. The script checks the different loop
lengths for each individual exchange and the joint exchange. It
starts from the surviving edges of the second matching, toggles
actual paths modulo two, and checks a full Tait colouring.

In each case two displaced edges have their ends on different loops.
The four endpoints use the three possible pairings from
[the four-terminal law](phase_pairs.py). Both examples require a
pairing across the two displaced edges. The general
[Lean criterion](../../../../lean/fourcolor-classical/MettapediaFourColor/LocalPortPhasePorts.lean)
counts all displaced ends, regardless of how many circuits were
exchanged. The Python script checks the two graphs. The Micromath
law checks the Boolean pairing identity given component labels.

## Odd faces as four endpoints

```sh
python3 -B phase_region.py
```

[The replay](phase_region.py) uses the 52-vertex locked opening and the
54-vertex example with no two-direction repair using at most one new
gap. Both marks lie between pentagons. For each of the 2,595 and 3,901
perfect matchings respectively it compares the parity of complementary
loops with the parity of odd faces in each region. It checks the starting
domain twice. A split start has a second perfect matching meeting the
first only at the mark and an odd complementary loop. Equivalently here,
there are exactly two odd loops and the mark has one end on each.

For each start, vary the new matching over all those avoiding the mark.
Group faces across old matching edges and separately across new ones.
In the table of intersections, retain one entry per cell with an odd
number of odd faces. The columns must all have even multiplicity.
[The Lean law](../../../../lean/fourcolor-classical/MettapediaFourColor/LocalPortRegionGrid.lean)
works for arbitrary tables. The four-entry test uses the same three
pairings as [the Micromath equations](phase_pairs.py). The map search,
minimality checks and concrete colourings here are Python checks.

| Fixed opening | Split starts | Need four entries | Need four on minimal sides | Pairs with both starts split | Such pairs needing four on minimal sides |
|---|---:|---:|---:|---:|---:|
| 52 vertices | 83 | 0 | 6 | 45 | 0 |
| 54 vertices | 201 | 4 | 22 | 117 | 5 |

Every other minimum in these columns is two. Minimality is by inclusion
among **all** legal sides containing one chosen incident face and
excluding the other. Either orientation is allowed. A pair allows
either matching as the first one. Dropping minimality permits two entries
for all 162 pairs. On minimal sides the five exceptional pairs can each
use the two incident pentagons to connect the two odd rows through a
third row. With the first matching fixed, two starts require other faces
in that row for a four-entry repair on a minimal side.

If the groups are formed using only edges retained in both matchings,
43 fixed starts require six odd groups even without minimality. The
difference matters because two faces may still be together in both
partitions after the route between them changes. The counts concern
these two marked spheres only. No universal bound follows.

## A fixed pair that needs more than four cells on a minimal side

```sh
python3 -B phase_exit.py
```

[The replay](phase_exit.py) starts from a 62-vertex cubic sphere with
a marked edge between a pentagon and a hexagon. The pentagon also
touches two pentagons. Both starting matchings have two odd complementary
loops with one end of the mark in each. Fix this pair and allow both
orientations. A minimal side must separate the two faces at the mark.
It is minimal by inclusion with its chosen orientation before testing
the parities.

| Starting matching | Failed minimal sides | Success with 6 cells | 8 | 10 | 12 | Unrestricted two-cell matchings |
|---|---:|---:|---:|---:|---:|---:|
| First | 3 | 0 | 0 | 0 | 0 | 655 |
| Second | 76 | 10 | 18 | 14 | 7 | 26 |

No minimal side succeeds with two or four cells. The script constructs
the minimal sides by triangle propagation and separately recovers them
from all 7,600 perfect matchings avoiding the mark. It checks column
parities against the complementary loops. For each start it then
chooses a two-cell target, takes a minimal side through the mark and
another through the boundary of an odd region. The two sides are
disjoint. The script checks the new matching at each step and restores
a full three-edge-colouring. The targets guide the choice of sides.

These are finite Python checks. They rule out a single small relay at
this pair, leaving other pairs and marks available. The [Lean theorem
on four demands](../../../../lean/fourcolor-classical/MettapediaFourColor/LocalPortRegionFour.lean)
concerns four prescribed boundaries, a different quantity from the
number of surviving cells.

## Propagating the widest edge

```sh
python3 -B phase_width.py "$UM" "$CURRICULUM" "$DK" "$OUTPUT"
```

[This challenge](phase_width.py) checks the local step of the
[four-demand argument](../../../../lean/fourcolor-classical/compositional/README.md#meeting-four-demands-in-one-matching).
Label each vertex of a triangle and each of the three opposite vertices
across its sides by four bits. XOR the first label into all six labels
to make it zero. This preserves all differences, leaving 20 free bits.

For each side suppose two or more coordinates agree along that side
and differ between its opposite vertices. Suppose also that no edge
of the two triangles at that side has greater Hamming distance. The
five distances must all equal two. The two relative bits obtained by
XOR of the first bit with the second and third give different colours
at the ends of every one of these edges.

The three implications share their triangle. The third application
changes the origin of the differences. One producer plus two checked
substitutions proves all three implications on the same inputs.
The readback evaluates the serialized definitions on all 1,048,576
assignments using parallel bit masks and independent Hamming counts.
It checks that the hypotheses occur and that requiring just one
exceptional coordinate can fail.

| Proof of the three implications | Instructions | Bytes | Zstandard bytes | Median check |
|---|---:|---:|---:|---:|
| Separate producers | 266,676 | 2,614,869 | 2,018,096 | 13.55 ms |
| One proof and two substitutions | 94,045 | 904,216 | 713,317 | 5.53 ms |

The shared join takes 973 instructions. With the same challenge and
`zstd -3 -T1`, sharing saves 64.73% of instructions and 64.65% of
compressed bytes. Timings include startup over five warm checks.
Both checkers reject the weaker hypothesis as a universal implication
and reject the miswired stream. Dedukti rejects a duplicate branch.
Lean supplies the matching geometry and the global propagation.
These savings concern the three implications only.

## A protected turn around a pentagon

```sh
python3 -B phase_pivots.py
python3 -B phase_lap.py "$UM" "$CURRICULUM" "$DK" "$OUTPUT"
```

[The graph theorem in Lean](../../../../lean/fourcolor-classical/compositional/README.md#ten-matchings-with-disjoint-failures)
constructs a walk of perfect matchings on a facial pentagon in the
residual geometry. Each demand can fail at most once per ten terms.
The next two checks have different scopes.

[The Boolean challenge](phase_lap.py) checks the first return for
each of the five starting times in one ten-term window. At the two
exterior vertices, record the choice between the two non-spoke edges
whenever the spoke itself is absent. Consecutive bits differ, except
across a skipped time when the protected choice is retained. The
conclusion is that both choices reverse after five steps.
The five implications share 35 inputs indexed by vertex and time.
The readback checks their conjunction, each factor on its ten inputs
and the absence of dependencies on other inputs. Each factor has
four assignments satisfying all of its hypotheses.

| Proof of the identical challenge | Instructions | Bytes | Zstandard bytes | Median of five checks |
| --- | ---: | ---: | ---: | ---: |
| Five separate proofs | 54,161 | 512,152 | 150,937 | 3.54 ms |
| One proof and four substitutions | 11,501 | 108,400 | 75,100 | 1.55 ms |

The stock and independent checkers accepted both streams for challenge
`4dcc210f04274bba2a40347016a320a2cdacf0d0a01eaec201681a6f01abbf1b`.
The controls drop one protection hypothesis and miswire a projection.
The 78.77% instruction saving and 50.24% compressed saving concern
these five Boolean implications. Geometry, existence of a splice and
the ten-term theorem are proved in Lean. The [full Micromath
proof](../full/) has a separate measurement.

[The graph replay](phase_pivots.py) checks a periodic example on 54
vertices. Each of the ten matchings leaves two odd circuits, all twenty
different before the return. Enumerating all choices at each turn
gives four immediate exits, one at step 6, two at step 7 and one at
step 9, counting from zero. The same script checks the earlier three
maps by backward search from successful choices. Count ordered
pairs of unfinished matchings meeting on a pentagonal edge once
per incident pentagon. Each step keeps the current matching and the
specified exterior choice while moving to the other occupied rim edge.

| Cubic vertices | Ordered starts | Starts without a finish | Maximum shortest distance |
| ---: | ---: | ---: | ---: |
| 52 | 5,192 | 0 | 8 |
| 54 | 9,208 | 0 | 10 |
| 62 | 25,230 | 0 | 8 |

These are finite Python checks. They do not prove a universal distance
bound or a universal escape theorem.

## One choice per region

```sh
python3 -B phase_banks.py
python3 -B phase_requests.py "$UM" "$CURRICULUM" "$DK" "$OUTPUT"
```

[Lean proves the geometric criterion](../../../../lean/fourcolor-classical/compositional/README.md#when-can-all-the-useful-choices-coexist).
On a path of faces, all requests in the same region must use
the same flip. A region can receive requests for zero, one,
neither or both. To join two pieces, keep the union of their
requests. A shared bit exists exactly when each part is consistent
and neither part requests the opposite of a request in the other.
Choose zero unless one is requested.

[The Micromath proof](phase_requests.py) applies this rule to ten
successive pieces in one region. Each input pair records by a zero
bit the presence of the corresponding request. At each of the nine
joins the test is equivalent to the chosen bit serving both pieces.
The shared proof substitutes **expressions** for the accumulated
requests in the first theorem. This is more general than renaming
the inputs. Readback tests all 1,048,576 assignments to the twenty
bits. Both checkers reject the weakened mixed test and a damaged
projection.

| Same Boolean challenge | Instructions | Bytes | Zstandard bytes | Median of five checks |
| --- | ---: | ---: | ---: | ---: |
| Nine separate proofs | 99,631 | 947,303 | 252,433 | 5.52 ms |
| One proof and eight substitutions | 11,786 | 111,241 | 77,268 | 1.54 ms |

Both checkers accepted both streams for challenge
`34607a138c08be7ececebb84a8357d1577724514cc2adf20f3a63f8578ccee5b`.
Savings were 88.17% of instructions and 69.39% of compressed bytes
for this challenge. The [complete proof](../full/) is unchanged.

[The graph replay](phase_banks.py) constructs every partner of four
specified openings by face flips and independently by matching the
remaining vertices. It checks equality of the complete witness sets
and reconstructs a disjoint matching on success. An open path can
use any edge omitted by at least one partner.

| Cubic vertices | Mark | Facial spares | Open path | Ready partners |
| ---: | --- | --- | --- | ---: |
| 52 | 3, 11 | yes | yes | 1 of 2 |
| 62 | 47, 59 | yes | yes | 2 of 4 |
| 62 | 3, 4 | yes | no | 0 of 4 |
| 52 | 19, 22 | no | yes | 0 of 2 |

In the last example the proposed dual path is
`14 18 19 27 21 17`. Faces 27 and 21 use the same free region.
Each can be zero, but their bits must be opposite. Likewise the
primal path `19 27 43 45 47 49 50 44 22` is available only in the
union. Neither partner finishes at this opening. Other openings and
further exchanges remain available. These are finite Python checks.

## The outer fork and a three-change example

```sh
python3 -B phase_barriers.py
python3 -B phase_forks.py "$UM" "$CURRICULUM" "$DK" "$OUTPUT"
```

[Lean proves the geometric alternative](../../../../lean/fourcolor-classical/compositional/README.md#two-matching-changes-or-four-long-circuits).
The local reconnection has a small exact test. On the pentagon
i j k l m, the two outside neighbours a of i and b of m have
a common neighbour x. Restrict a matching to the nine edges of this
patch. It takes kl and omits ij and ax. In the remaining patch k
and l are connected exactly when **im or bx is omitted**. If im is
available use k j i m l. Otherwise the spokes ia and mb are free
and the detour through a x b needs bx. The unique blocked local
assignment takes kl, im and bx. The Lean proof rules that assignment
out by transporting the old partner choice at b.

[The Micromath certificate](phase_forks.py) checks this equivalence
in five positions and both orientations. The twenty input bits name
five rim edges, five spokes and two outer legs per spoke. Each
application uses nine bits. The theorem is conditional at each
position. It does not assert that all ten forks occur in one graph.
Readback checks the formula from its root and compares each orientation
with graph connectivity on all 512 local assignments. Eight satisfy
the hypotheses. Both checkers reject the claim with the last-leg
test removed and a damaged projection.

| Same Boolean challenge | Instructions | Bytes | Zstandard bytes | Median of five checks |
| --- | ---: | ---: | ---: | ---: |
| Ten separate proofs | 97,427 | 924,685 | 208,821 | 5.63 ms |
| One proof and nine substitutions | 11,207 | 105,118 | 74,900 | 1.45 ms |

Both checkers accepted both streams for challenge
`a5f9788cf24dc04741e52939bffa74cb15ad64dc27d34ab532ca4dae3c6024b9`.
The shared version saves 88.50% of instructions and 64.13% of
compressed bytes on this local problem. The [full proof](../full/)
is unchanged.

[The separate Python replay](phase_barriers.py) concerns a 62-vertex
cubic sphere. It checks the embedding, girth, connectivity, nineteen
cyclic cuts of size five with five vertices on the small side and
no smaller cyclic cut. It constructs and checks a conserved field
with a single zero at each of the 93 edges in turn.

Starting from the specified matching, try every common edge and
every partner. Removing the two endpoints from the complementary
circuits leaves paths and cycles. Odd order kills a component,
an even path forces its matching, and an even cycle has two choices.
These counts agree with the explicit enumeration.

| Distance | New matchings | Ready |
| --- | ---: | ---: |
| 0 | 1 | 0 |
| 1 | 2 | 0 |
| 2 | 14 | 0 |

Only edge 32–33 is available for either of the first two changes.
It lies between **two octagons**. The first partners both cut off
the same five vertices. On the next change, the union of available
edges reconnects the ends, but no single partner does. A third
change at 34–35 succeeds. The replay checks the complete matchings
and a disjoint final matching. This disproves a bound of two changes
from every start in this geometry. The case starting on a pentagon
and the choice of a successful opening elsewhere remain open.
A change of matching is a different operation from one switch of a
two-colour component.

### When the four circuit bounds hold with equality

Run `python3 -B phase_nine.py` for a 52-vertex example. The edge 24–29
lies between a pentagon and a hexagon. For the given pair F and H,
the two odd circuits after deleting F have lengths 15 and 37, each
with nine exits. After deleting H they have lengths 9 and 43, each
with seven exits. The nine-vertex circuit has just one chord, 35–49.

No single change from either matching reaches a ready matching.
All nine partners of F and all seven partners of H still satisfy
the circuit bounds, even allowing every possible mark. Thus the
length-nine and seven-exit bounds are sharp for failure in **one
change from both matchings**. This example does allow two changes.

In fact choose 22–43 instead of 24–29 for the first change from F,
obtaining M. At the mark 5–8, a partner N of M cuts off the five
vertices 0, 1, 5, 6, 7. The pentagon is 5, 8, 18, 15, 7 in order.
Keep M and replace N by the winning partner at 15–18. It preserves
the edge 6–14 and blocks 5–7, so the detour
`18 8 5 0 1 6 7 15` works. The [replay](phase_nine.py) verifies this
path, the disjoint finishing matching, the cuts and the conserved
fields. N explains the choice and costs no move in the route from F.

## Choosing on a nine-cycle

```sh
python3 -B phase_nine_choice.py
python3 -B phase_nine_law.py "$UM" "$CURRICULUM" "$DK" "$OUTPUT"
```

[Lean proves the geometric supply and change of partner](../../../../lean/fourcolor-classical/compositional/README.md#when-the-other-circuit-must-come-back-inside).
The Boolean law isolates the choice on an ordered nine-cycle.
Each vertex has one bit for each of the two marked circuits off H.
Write X and Y for membership. A spare vertex has neither bit.
The two flags cannot both hold. Position 0 is x and the tenth
vertex is y. The two edges at x along the rim are off H, so
positions 8, 0 and 1 carry X. H pairs the other eight positions
along 1–2, 3–4, 5–6 and 7–8. The intervening pairs 2–3, 4–5,
6–7 have constant flags. Geometry supplies another X and at least
one Y among these three pairs.

Thus at most one pair is spare. Starting from a Y pair, in at least
one direction we see X immediately across an H edge. Dropping the
extra X permits spare, Y, spare, with no such transition.
[The Micromath check](phase_nine_law.py) proves the implication at
each of nine positions in one labelling. Readback follows the
serialized formula and checks each proposed crossing on every
admissible labelling. It checks the guard on all 2^20 assignments.
Twelve pass for each position. Both checkers reject the weakened
guard and a broken projection.

| Same local challenge | Instructions | Bytes | Zstandard bytes | Median of five checks |
| --- | ---: | ---: | ---: | ---: |
| Nine independent proofs | 90,868 | 860,865 | 211,323 | 5.14 ms |
| One proof and eight substitutions | 12,191 | 114,791 | 83,382 | 1.49 ms |

The stock and independent checkers accepted both streams for
`35549290c2c6db252bea5b2aff89b5a4ff1f1c914aed874a903716fafbfe4b6b`.
These costs cover only the Boolean implication. The [complete proof](../full/)
is unchanged.

### Three physical tests of the next choice

[Python replay](phase_nine_choice.py) checks three 52-vertex cubic
spheres. All three initial marks lie between a pentagon and a hexagon.
For each, F and H share just the mark, and neither starts within one
change of a ready matching. Each pivot determines a unique partner M
of H. A finishing change replaces M by a matching meeting M in one
edge and having a bipartite complement. The replay counts all such
matchings, including changes at marks outside the rim. It constructs
a disjoint matching on every success.

| Initial mark | Pivot at 3–4 | Finishes | Pivot at 5–6 | Finishes |
| --- | --- | ---: | --- | ---: |
| 22–40 | 1–6 | 0 | 3–11 | 5 |
| 20–26 | 24–43 | 1 | 37–38 | 0 |
| 29–31 | 48–51 | 0 | 49–50 | 0 |

For the first two rows the replay compares the following data
position by position.

* Rim rotation up to reflection, the induced graph on the rim and
  its neighbours, F and H on these edges, and near and far membership.
* The two incident face sizes, unordered, on each rim edge and spoke.
* For F, H and each of the two new partners, the local matching,
  exterior pairing of open ports off the matching, parity of the
  number of exterior vertices of each return and the number of odd
  closed exterior circuits.

All agree. The two successful sets of pivots are disjoint. The data
omit, for example, exact exterior lengths and the count of even closed
circuits. The third row defeats even an informed choice between its
two pivots at the same horizon. From each stalled M a different mark
allows a two-change finish. In the third row six first marks from F
and ten from H allow two-change finishes. These finite checks concern
particular starts. They do not prove a universal bound on walk length.

## Matching choices across seven edges

Run `python3 -B phase_nine_choice.py` and then
`python3 -B phase_joint_history.py` here. These are Python checks.
The [general composition law](../../../../lean/fourcolor-classical/compositional/README.md#one-boundary-history-for-every-change)
is proved in Lean. The Micromath nine-rotation result concerns
the local choice of a new mark.

Cut around the nine-cycle in each example. From H change to M at
the indicated pivot, then to N at any single common edge. Seek a
matching T disjoint from N. Each side generates its own witnesses
without the other side's answers. Off N the components on either side
are paths or cycles. On a path try both alternating phases, including
the two incident crossing edges. Reject an odd cycle. On an even cycle
one phase suffices because neither touches the boundary.

| Sphere | Pivot | Inside records | Outside records | Shared | Successful pairs (M, N) |
|---|---|---:|---:|---:|---:|
| 0 | 3–4 | 128 | 604 | 0 | 0 |
| 0 | 5–6 | 150 | 604 | 6 | 5 |
| 1 | 3–4 | 128 | 674 | 4 | 1 |
| 1 | 5–6 | 150 | 674 | 0 | 0 |
| 2 | 3–4 | 150 | 614 | 0 | 0 |
| 2 | 5–6 | 128 | 614 | 0 | 0 |

A record contains the crossing masks for M and N, the bit saying
whether the second common edge is counted inside, and the mask for T.
Number the ports in rim order from bit zero. The first pivot is
fixed inside, so erasing any one port in all three masks leaves
19 bits. The replay checks every such erasure, reconstructs actual
matchings for every shared record and compares the set of pairs
with a whole-graph search. It does not count all possible T.

The first row gives a concrete test of lost information. The inside
offers `(112, 1, 1, 62)`. The outside offers `(112, 1, 0, 62)` and
also `(112, 1, 1, d)` for a different d. With those first two masks
it can satisfy the bit or the last mask separately. Combining the
two answers would predict a walk even though the sides have no
common record.

## Exchanging alternating loops at the chord

`python3 -B phase_hex_exchange.py` opens the chord in each of the
three spheres above. The chord separates a pentagon and a hexagon
in these examples. The replay starts afresh and generates all
unordered pairs of perfect matchings meeting exactly at the chord.
Give both arms at each end the third colour. At every other vertex
complete a triple of distinct colours, trying every legal choice.
The first two colour classes each acquire the chord, yielding the
two matchings. Their order is immaterial.

| Sphere | New mark | Pairs | Distinct matchings | Ready | Two each | Split | Newly successful |
|---|---|---:|---:|---:|---:|---:|---:|
| 0 | 11–15 | 209 | 209 | 82 | 40 | 20 | 2 |
| 1 | 25–38 | 182 | 190 | 82 | 62 | 26 | 9 |
| 2 | 47–48 | 229 | 253 | 143 | 103 | 39 | 4 |

Ready counts individual matchings with a disjoint partner. The
last three columns count pairs. On the long arc of the nine-cycle
the four internal vertices each have one edge to the exterior.
“Two each” means that each matching uses two of these four edges.
“Split” means that the first and fourth internal vertices belong
to different alternating components. In each split case interchange
the matchings on the first component. One resulting matching now
uses all four exterior edges and misses the detour. The replay
constructs a disjoint partner. “Newly successful” counts only those
split pairs for which neither original matching was ready.

The calculation also checks that no fresh matching here keeps the
seven crossing choices of either of the two previous matchings.
These are Python checks. [Lean proves the general exchange](../../../../lean/fourcolor-classical/compositional/README.md#when-an-exchange-on-a-whole-loop-clears-a-hexagon)
with no assumption that the pair came from the earlier walk.

## Choosing the phases of two paths

Cutting two edges of a circuit cover leaves two paths and possibly
some untouched circuits. Give each path a trial alternating colouring.
At each end write down the colour needed on the next edge. Reversing
a path's phase toggles both its end bits together.

Pair the ends a-d and b-c. Each pair needs equal bits. A necessary
condition is even total bit parity, since flipping a path changes two
bits. If a and d belong to the same path, their bits must already
agree. These two conditions suffice. If the a and d bits differ,
flip the whole path containing a. Now a and d agree, and total parity
forces b and c to agree as well. In the hexagon use the common a-d
colour on ax and dy and its opposite on xy. The b-c colour goes on bc.

[Micromath](phase_splice_law.py) proves the necessity for arbitrary
path flips and the sufficiency of this explicit choice for all three
pairings of four ends. The readback tests 1,024 bit assignments,
including 384 with two ends of each path label. Dropping the
same-path condition gives 32 failures on the first pairing. Both
checkers reject that weakened test and a damaged projection.

| Same three closures | Instructions | Bytes | Zstandard bytes | Median of five checks |
| --- | ---: | ---: | ---: | ---: |
| Independent | 172,819 | 1,667,391 | 913,358 | 9.25 ms |
| One proof and two substitutions | 58,157 | 559,045 | 425,382 | 3.65 ms |

Both streams passed the stock and independent checkers on challenge
`8da2ce3397024d9cccba12e25914c655369eb7568b547d843c57ab692a71efc5`.
Run `python3 -B phase_splice_law.py UM BRIDGE DK OUTPUT` with the
same inputs as the nine-cycle test and a new output directory.
This measures local Boolean proof reuse. [Lean](../../../../lean/fourcolor-classical/compositional/README.md#two-paths-can-absorb-two-odd-circuits)
proves the graph criterion separately. There is no certified translation
between the two proofs.

### Where a join works and where a split is needed

Run `python3 -B phase_splice.py` with NetworkX. On the first sphere
mark 4–13 on the six-cycle 4, 2, 8, 14, 15, 13. After deleting the two
ends of the mark, every vertex with two neighbours must use both edges.
Each other vertex omits one edge. The omitted edges therefore form
a perfect matching of the latter vertices, giving a short exhaustive
test. Six of the eleven covers are even, each a single 28-cycle.
Exactly three of the eleven have the two arms on separate circuits.

| Separated cover orders | New orders | Extends this matching |
| --- | --- | --- |
| 5, 23 | 30 | Yes |
| 5, 8, 15 | 15, 15 | No |
| 5, 5, 18 | 5, 25 | No |

Across the 26 pentagon-hexagon contacts of this sphere, 14 permit
a separated even cover. The remaining 12 all permit a join of odd
circuits. A 62-vertex sphere illustrates the same operation with
untouched circuits. Joining 5 and 21 gives 28 while 16 and 18 remain.

Flip the diagonal 5–14 to 6–13 in the first triangulation. At 7–6
on the new cubic sphere, four of nine covers use the forbidden
middle edge. Both separated choices leave an odd circuit untouched.
The three remaining covers each have one 28-cycle. Two split into
8 and 22, and one splits into 15 and 15. The script constructs and
checks actual edge colours on successes. These are program checks
on specified contacts, with no claim that either sphere satisfies
the unproved residual hypotheses.

## A connected change need not suffice for a fixed start

Run `python3 -B phase_bridge.py` with NetworkX after
`python3 -B phase_splice.py`. These are finite Python checks.
A move changes one connected alternating circuit of a cover of the
graph with x and y removed. The goal is an opening whose insertion
has only even circuits. A move can pass through an unsuccessful cover.

| Mark | Even starts | Openings | Goals | Minimum 0 / 1 / 2 moves |
|---|---:|---:|---:|---:|
| 4–13 | 6 | 7 | 1 | 0 / 4 / 2 |
| 7–6 | 7 | 5 | 2 | 2 / 4 / 1 |

The cover generator omits one edge at each remaining cubic vertex.
Those edges form a perfect matching on the cubic vertices. All
other edges are forced. For every start and every goal compare their
edge sets. If they differ on more than one component a single move
cannot suffice. For every start in the last column requiring two
moves, the script flips both components, checks the intermediate
cover and reconstructs a full colouring. At 7–6, either successful
choice from that start gives loops of lengths 8 and 22. The
intermediate odd lengths are 9 and 21 or 15 and 15.

A second check intersects each starting cover with the final loops on
the surviving vertices. A perfect matching there would preserve one
alternation on every old circuit. At 4–13 none exists for any start.
At 7–6 four start-goal pairs admit one. The script also checks that
the lost matching endpoints give exactly the parity of each final
loop. It makes no claim about the minimum number of Kempe moves.

## Three paths and two fillings

On six numbered ends the two choices join 01, 23, 45 or 12, 34, 50.
A connection has odd length, so its two incident external stubs must
agree. Each of the three outside paths has one switch that flips both
its stubs. A solution exists exactly when the XOR of all six trial
colours is zero and there are no opposite odd returns. An odd return
here means that a connection joins the ends of the same path with
different trial colours. Opposite connections are three positions apart.

To construct the switches, take the three paths as vertices of a
graph, with an edge for each required equality. Choose a root phase
in each component and propagate the required differences down a
spanning tree. A closing edge then checks the component parity.
Try the second filling if the first fails. The
[Lean argument](../../../lean/fourcolor-classical/compositional/README.md#two-fillings-at-every-short-contact)
accounts separately for odd circuits that never touch a port.

Run `python3 -B phase_opposite_law.py "$UM" "$BRIDGE" "$DK" "$OUT"`
with a fresh output directory and the same inputs as the two-path
test. Micromath checks sufficiency for the constructed switches and
necessity for arbitrary switches and filling. All fifteen pairings
occur, including ones an embedding may exclude. The readback compares
the serialized gates with direct switch enumeration for 15 × 1,024
inputs. Ignoring opposite returns gives 384 false positives in this
encoding, including the arbitrary trial bits. A false target and a
broken projection are rejected.

| Same challenge | Instructions | Bytes | Zstd bytes | Median check, five runs |
|---|---:|---:|---:|---:|
| Fifteen separate derivations | 998,010 | 10,018,504 | 5,254,171 | 50.18 ms |
| Five representatives and checked rotations | 353,486 | 3,504,153 | 2,665,100 | 19.02 ms |

The measurements concern only this Boolean theorem. Both streams
use the same challenge with SHA-256
`92cdeeaed51a3238500d2759a1ed82130d2319967d483b15d5686b2102013f8d`.

Run `python3 -B phase_opposite.py` with NetworkX for the graph check.
On the second 30-vertex sphere from `phase_splice.py` each obstruction
occurs both at a hexagon and at the octagon of two pentagons.
Exchanging an exterior matching cycle of length 6 or 8 at the
hexagon, or 10 or 6 at the octagon, respectively, gives exactly one
successful choice in each case. The script applies the same switch
construction, colours every edge and checks all three colours at
every vertex. Geometry and these examples are outside the Boolean
challenge. A matching exchange need not be a Kempe move.

## A two-column obstruction and one repeated repair

The [strip theorem](../../../lean/fourcolor-classical/compositional/README.md#an-exact-distance-from-a-bad-start)
gives an exact minimum for a specified starting matching and any
number of blocks. Run `python3 -B phase_block.py` with NetworkX.
The program constructs the dual directly from shared sides of triangles,
checks the strip and cap adjacencies, reads the three local matchings
from Lean and verifies each exchange and both final edge colourings.
For one, two and five blocks the graphs have 44, 80 and 188 vertices.
A separate 52-vertex example has 657 exterior matchings, including
314 successful choices. From the specified start all 34 single
changes fail. Two changes suffice.

Run `python3 -B phase_block_law.py "$UM" "$CURRICULUM" "$DK" "$OUTPUT"`
with a fresh directory. On each column take five bits for the
incoming edges at P, A and Q, the outgoing P edge and the internal
A-B edge. Passage requires at least two edges at each of two cuts.
One cut precedes the column. The second includes its matched P-A
pair on the near side. At P and A the two possible new edges are
mutually exclusive. These conditions force the incoming Q edge.
Adjacent columns share a Q vertex which cannot take both required
edges. This implication even allows independent readings of the P
edge at the common seam. The readback checks every assignment of
the ten bits against these conditions. Omitting uniqueness at Q
admits four spurious assignments and the altered target is rejected.

Both checkers accept the local proof of 12,618 instructions,
117,997 raw bytes and 78,972 Zstd bytes. The median of five checks
was 1.52 ms. The geometric cut hypotheses, induction over moves
and the distance theorem are on the Lean side. These sizes concern
only the local implications, with no change to the full proof count.

## A consecutive pair among six ports

Run `python3 -B phase_window_law.py "$UM" "$CURRICULUM" "$DK" "$OUTPUT"`
with a fresh directory. In the case where T cannot be matched alone,
write a bit for each allowed pair of tips. Under the contrary
assumption that none of the five consecutive pairs is allowed, ten
bits remain. For an allowed i,j and a disjoint pair at i+1, the
exchange law must give i+1,j since i,i+1 is absent. Micromath
checks that this implies advancement whenever i+1 has a partner,
then that advancement contradicts all six positions having partners.
Readback compares each field with the pair definition on all 1,024
tables. Omitting the advance condition allows 580 tables.
The false target and broken join are rejected.

Both checkers accept 26,218 instructions, 246,700 raw bytes and
173,177 Zstd bytes, with a median stock check of 2.12 ms over five
runs. These costs concern the two Boolean implications. Lean proves
the matching exchange by changing a whole alternating path, supplies
the pairs by contraction and proves the full boundary construction.

Run `python3 -B phase_window.py` with NetworkX. On a dodecahedral
octagon no two of the four exterior matchings are disjoint, yet all
five consecutive pairs work. On the 30-vertex example the first
consecutive pair admits both success and failure. For the second,
the two exterior choices leave remote odd circuits of length nine
and twenty-one respectively. The script checks the actual matching,
connection along the rim and every edge colour on success.

## Four offers and an exchange at three consecutive positions

Run `python3 -B phase_rectangle_law.py "$UM" "$CURRICULUM" "$DK" "$OUTPUT"`
with a fresh directory. Nine bits record which nonadjacent pairs
are exposed by a clean matching. Adjacent pairs already finish.
Micromath proves three implications.

1. Four offers across two opposite sides supply two opposite
   positions each bracketed by an exposed pair of neighbours.
2. Given these brackets, either two opposite positions are unused
   or one bracket has another matching exposing its middle.
3. Switch from the fourth exposed position. Given exactly one
   other endpoint among the three bracket positions, either no
   position remains exposed or exactly two neighbours do.

Readback checks the serialized implications and their operands on
all 1,024 inputs, including a spare bit. Exactly three of the 512
support tables contain a rectangle without a usable middle. Both
checkers reject the stronger claim omitting that exception. The
broken Dedukti join is rejected as well. The accepted proof takes
26,740 instructions, 253,468 bytes and 169,464 Zstd bytes. Median
check time over five runs was 2.37 ms. This measures the local laws
alone. Lean proves the supply from a single Kempe class, the
alternating path and the parity test on the actual graph.

Run `python3 -B phase_rectangle.py` for the separate graph test.
There are 108 ways to take disjoint clean inputs from one rectangle
on the displayed 36-vertex sphere, allowing all three rectangles.
In 74 cases no union of whole components leaves zero or two adjacent
gaps. In the other 34 every eligible union leaves a remote odd
circuit. The path rule with a bracket succeeds in 157 of 363
oriented choices. The 206 failures all have mixed odd circuits.
The program verifies the original matching on each input, and on
success also constructs a disjoint perfect matching.

## Two path switches with one colour held fixed

Run `python3 -B phase_returns_law.py "$UM" "$CURRICULUM" "$DK" "$OUTPUT"`
with a fresh directory. Number the gaps 0 and 2. Two groups of
five bits each specify their possible partners on the alternating
paths, omitting the start itself. The first implication restricts
the partners after excluding direct and single-path completions.
The second also excludes completion by switching both paths. Among
twelve disjoint assignments, three survive the first test and only
(5,3) survives both. The graph interpretation, existence of paths
and preservation of the exterior matching are proved in
[Lean](../../../../lean/fourcolor-classical/MettapediaFourColor/LocalPortSixRoutes.lean).

Readback checks the challenge on all 1,024 assignments. Omitting
the joint test gives two counterexamples to the claimed unique
outcome. Both checkers reject this stronger target. The broken
Dedukti join is rejected as well. The accepted local proof has
16,607 instructions, 157,215 bytes, 102,638 Zstd bytes and median
check time 1.57 ms over five runs.

Run `python3 -B phase_returns.py` for the separate 30-vertex example.
The six neighbours of the chosen hexagon have degrees 5,5,6,5,5,6
in the outward dual reading. The program finds all fourteen perfect
matchings of the exterior and all clean inputs. In 96 directed
bracket exchanges, 76 leave remote odd circuits. The twenty winners
each leave two adjacent gaps and admit exactly one disjoint exterior
pairing. This pairing needs at least one edge outside the union of
any two initial pairings, one per input. The smallest number of
edges replaced from either input pairing is four in every success.
The program verifies an actual colouring on each success. This is
an obstruction to retaining those edges at that opening, with no
claim about other repairs or a minimal counterexample.
## Two pentagons and one common boundary

Run `python3 -B phase_chamber_law.py "$UM" "$CURRICULUM" "$DK" "$OUTPUT"`
in a fresh output directory. Choose 012123 starting at spoke 0
or 030123 starting at spoke 2. The remaining inputs are the
return spoke, a candidate ordered pair of centre colours and a
common XOR translation of the palette. For returns 1, 3 and 5,
Micromath proves when the switched boundary equals the translate
of 032123 and checks the exact relation on **both** centre colours.
Return 1 has no extension. Returns 3 and 5 have just the translates
of (2,1) and (1,2) respectively. Input readback checks all 1,024
assignments. Omitting return 5 misses eight of them.

The linked proof took 74,923 instructions, 710,327 raw bytes and
527,456 Zstandard bytes. The local median of five checks was 4.3 ms.
The replay also tests a false target and a broken join. The
[Lean proof](../../../../lean/fourcolor-classical/MettapediaFourColor/LocalPortChamberNative.lean)
supplies the two starting words under the no-improvement assumption
and establishes the interior intersection. These geometric steps
remain outside the Boolean challenge.

## Alternating bits at the two centres

Run `python3 -B phase_layer_fill.py "$UM" "$CURRICULUM" "$DK" "$OUTPUT"`
with a fresh directory. Six bits choose the high bits of the
boundary colours, whose low bits alternate. Four more give the
two ordered trial colours. If the first centre is even, the
equalities are 02 and 35 and the centres must be the colours
at 0 and 3 with high bits reversed. If the first is odd, use
04 and 13 and reverse the centre order.

The two linked proofs took 51,271 instructions, 485,801 raw bytes
and 345,428 Zstandard bytes. Median check time over five trials
was 3.46 ms. Readback tests all 1,024 assignments. Keeping the
first order in the second case fails on 16. The replay also
tests a broken join. The [Lean proof](../../../../lean/fourcolor-classical/MettapediaFourColor/LocalPortChamberSides.lean)
allows the high bit to vary over the whole exterior and uses
planarity to identify the two possible obstructions.

Run `python3 -B phase_layer_pivot.py` for the separate geometric
control. The indicated pair of exterior colourings is connected
by one Kempe exchange. The program checks the least set forced
to change by each of 24 palette permutations and 12 centre
assignments. All fail. It also checks the two successful repairs
with new low bits against every edge of the complete triangulation.
This measures one pair of witnesses, with no universal bound on
the size of a repair.

## Turning the exchange through a pentagon

Run `python3 -B phase_layer_bend.py "$UM" "$CURRICULUM" "$DK" "$OUTPUT"`
with a fresh directory. The old high bits at three terminals have
the root opposite to both leaves. Each terminal receives the XOR of
its old and new bits along its path. Two paths carry the same phase
and the exceptional one carries the other phase.

| Exceptional path reaches | Root agrees with |
| --- | --- |
| Root | Both leaves |
| First leaf | First leaf only |
| Second leaf | Second leaf only |

The three Micromath laws use the actual six terminal bits,
the three phase differences and the ordinary phase. The challenge
reader checks the order and meaning of each predicate on all 1,024
inputs. Exchanging the leaf required in the second row gives four
counterexamples. The joined proof has 44,596 instructions and
419,911 bytes (251,832 with single-threaded Zstandard level 3).
This measures the terminal argument. The geometric supply of the
paths and the reconstruction theorem are in
[Lean](../../../../lean/fourcolor-classical/MettapediaFourColor/LocalPortBendNative.lean).

Run `python3 -B phase_layer_turn.py` for the separate example.
Starting from the saved 52-vertex graph, both pentagons 1 and 9
give repairs. The script aligns whole components, checks the
transported phases, chooses compatible pairs in the new partition
and checks every edge of the complete dual colouring.

## A leaf changing its bit

Run `phase_layer_disk.py` for the ten-vertex disk. It has two
opposite obstructions, and changing a boundary leaf together with
its interior neighbour permits filling. Adding the missing diagonal
on the boundary leaf side forces a triangle of a single low bit
in the second assignment. The script checks actual proper
colourings, including both restored centres.

Run `phase_layer_leaf.py` with the same four arguments as
`phase_layer_bend.py` for the local finishing proof. Flip
the bit of corner 1, 2, 4 or 5. The opposite triple now shares
its bit. Assume those three colours are identical and different
from the changed leaf. The centre seeing the leaf must take
the partner of the root of the leaf's original triple. The
other centre takes the new leaf colour. These ordered choices
are necessary and sufficient. The challenge reads back all
1,024 assignments per corner, including the two centre colours.
Swapping the centres fails on 16 inputs for corner 1.

The linked proof took 90,148 instructions, 854,081 bytes and
574,992 bytes under Zstandard. Median verification was 4.92 ms
over five runs. This measures the local colour choice only.
Lean supplies the component argument and rules out the
pentagonal boundary flank on a fully triangulated sphere under
the exchange hypotheses.

## Directed requirements in a joint colouring

Run `phase_layer_seam.py` with the four arguments used by
`phase_layer_bend.py`. The two joined laws give the following
parts of the [graph argument](../../../../lean/fourcolor-classical/MettapediaFourColor/LocalPortSeamRequire.lean).

* Let the old and new colours be p,q at one endpoint and r,s at
  the other. Assume p differs from r and q differs from s. The
  selected colours clash exactly when q equals r and only the
  first site switches, or s equals p and only the second switches.
* Along two successive requirements, the new colour at the first
  site equals the old colour at the second, and similarly from
  second to third. If the middle site's low bit is stable, the
  third old colour is the first new colour with high bit reversed.
  Reversing all the old high bits destroys the first requirement.

Readback checks the predicates on all 1,024 inputs to each law.
Omitting the reverse direction gives 36 false instances.
The joint proof used 39,965 instructions, 378,804 bytes and
267,147 bytes under Zstandard. Median verification took 3.34 ms
over five runs. These figures measure just the two local laws.
Lean proves the reachability and planar conclusions.

Run `python3 -B phase_layer_remote.py` for the separate disk test.
In the first graph the two changes at 6 and 11 are not adjacent.
Neither change alone can work, even with arbitrary new high bits.
Changing instead the low bit at 9 and realigning high bits gives
a complete colouring. Duplicating the distant change still passes
the two-colouring tests for the endpoint partitions and defeats
every strict intermediate. The resulting graph contains a
K(3,4) minor. The script checks the contractions explicitly.

## Two bipartite pieces sharing both corners

Run `phase_layer_overlap.py` with the four arguments of
`phase_layer_bend.py`. Each law uses six free high bits and two
ordered centre colours. The profiles are low bits in cyclic order.

| Profile | Assumptions on the colours | Only possible centre pair |
| --- | --- | --- |
| 010001 | Proper rim, 0 differs from 2 and 1 differs from 5 | Colours at 5 and 1 |
| 110101 | Proper rim, 3 differs from 5 and 2 differs from 4 | Colours at 4 and 2 |
| 010101 | 0 agrees with 2, 3 agrees with 5, first centre even | High-bit partners of 0 and 3 |

The challenge checks both directions of the centre test under each
premise. Readback tests all 1,024 assignments per row. Reversing the
first pair fails on eight inputs. The joined proof took 65,847
instructions, 623,641 bytes, 435,334 Zstandard bytes and a median
3.99 ms for five checks. [Lean](../../../../lean/fourcolor-classical/MettapediaFourColor/LocalPortOverlapJoint.lean)
handles paths, planar separation, the choice of pieces and the
assembly of full colourings. These are local instruction counts.

Run `python3 -B phase_overlap_disk.py` for two openings in the
52-vertex example. The two old opposite colourings both encounter
a triangle blocking the proposed addition at vertex 8. A different
partition supplies both pieces. In the second piece's partition a
single component exchange gives the centre colours 2 and 0. The
same sphere has another opening at 5 and 10 where an odd path of
neighbours forces incompatible part assignments in every cover.
The script checks all edges of the reconstructed full colouring.
## A common pentagon palette

Run `phase_low_faces.py` with the four arguments of
`phase_layer_bend.py`. A five-bit circle with no three consecutive
ones has at most three ones and at most one adjacent pair. At
three ones the pair exists. The other law handles the two ends of
an edge. Keep their nonzero colours at pentagons and set the rest
to zero. Given distinct colours on adjacent pentagons, the outputs
differ exactly when at least one endpoint represents a pentagon.

Readback checks all 1,024 assignments to the joint input including
unused bits. The stronger bound of two ones fails on five circles.
The joined proof took 34,174 instructions, 322,942 bytes, 220,497
Zstandard bytes and a median 2.38 ms over five checks.
[Lean](../../../../lean/fourcolor-classical/MettapediaFourColor/LocalPortLowReserve.lean)
supplies the input geometry and the subcubic colouring.

Run `python3 -B phase_low_spheres.py` to build two spherical examples
from edge incidences. In the 56- and 140-vertex cubic maps an odd
neighbour path rules out overlapping covers at every pentagon pair.
The script checks the shared fourth-colour construction and each
edge of the resulting Tait colouring. It also checks single-zero
flows at all 84 and 210 edges respectively. This is separate
finite evidence for the scope of the overlap obstruction.

## Side bits and the choice of a first pair of colours

Run `phase_side_bits.py` with the four arguments of
`phase_layer_bend.py`. Five membership bits and five colour bits
specify a pentagonal rim. The two sides of an unassigned neighbour
carry first-pair colours. Compare these colours to get a link bit.
The challenge proves that no two unassigned positions have the same
link bit when (i) every consecutive pair contains an assigned vertex
and (ii) consecutive assigned colours differ. The other law proves
that three pairwise different colours use both palettes.

Readback checks all 1,024 assignments per law. Omitting the last
properness condition admits 16 failures. The linked proof took
48,515 instructions, 460,927 bytes, 331,822 Zstandard bytes and
a median 3.26 ms for five checks. [Lean](../../../../lean/fourcolor-classical/MettapediaFourColor/LocalPortSideDecision.lean)
handles geometry, arbitrary walks, pruning, Hall's theorem and
extension of the same prescribed colours.

Run `python3 -B phase_side_centres.py` for two maps with large faces
touching along edges. The replay checks the short cuts, a single-zero
flow on every edge, spacing, the selected corners, link alternation
and complete colourings. On the first map the assignment with
centres 4 and 5 fails while centre 30 works. The second uses centres
58 and 61. The examples are independent program checks.

## Chain transport and the parity test

Run `phase_junction_laws.py` with the four arguments of
`phase_layer_bend.py`. The five local laws carry a bit along a
chain, compare the two endpoint requests, reverse a common
component, add consecutive equations and correct the sum at
a cubic vertex. The first six bits in the ten-bit interface are
x, y, u, v, p, q. For the request law x,y are junction colours,
u,v are interior colours and p,q are side labels. Given
u + p ≠ v + q, the condition x + p ≠ y + q says exactly that
the two ends demand the same reversal. All sums are modulo two.

Readback checks 1,024 inputs per law. Omitting label alternation
gives 256 failures. The linked proof used 62,906 instructions,
597,218 raw bytes, 404,952 Zstandard bytes and a median of 3.72 ms
over five checks. [Lean](../../../../lean/fourcolor-classical/MettapediaFourColor/LocalPortJunctionCounts.lean)
identifies the closed-walk test with the count on the actual
sphere and proves reconstruction for arbitrary lengths.

[A Lean linker](history/README.md) reproduces the same 62,906
instructions from the five input streams. It proves that the
combined proof preserves earlier claims when later modules
reuse the same slots. The binary comparison is a program check.

Run `python3 -B phase_junction_spheres.py` for two program checks
on 94 and 132 vertices. The script tests the geometry, reserve,
pairwise support, terminating arms and actual joint assignments,
then reads both component counts and verifies the edge colours.
A triangle of large faces in each input rules out the previous
two-colour prescription on all large faces.

## Moving the gap and combining returns

Run `phase_odd_laws.py` with the four arguments of
`phase_layer_bend.py`. The first six of ten inputs are x, y,
u, v, p, q. For the union rule xy is the old two-bit value,
u and v are requests, and p and q are the actual changes in
direction 10. Requests are disjoint and occur only at 10.
When y is zero each change must agree with its own request.
The result is zero exactly at old zeros or requested edges.
On all other edges p and q can overlap freely.

The other four Boolean laws check cancellation at cubic vertices,
endpoint parity after moving the gap, the second colour class
in the basis 10, 01 and the change required to move a zero.
Readback checks 1,024 assignments per law. Dropping disjointness
gives 16 failing assignments. The linked proof used 50,869
instructions, 482,727 raw bytes, 327,060 Zstandard bytes and
a median of 3.18 ms over five checks. The graph statements
and the arbitrary-subset induction are in
[Lean](../../../../lean/fourcolor-classical/MettapediaFourColor/LocalPortOddRequests.lean).

Run `python3 -B phase_odd_moves.py` for the separate geometry checks.
On the 52-vertex example at 9–21, all 112 + 112 + 4 labelled
one-gap assignments in the three first directions fail the test
for one further direction. These counts retain global translations.
On the 54-vertex example at 28–34, with the original mark kept,
the numbers of successful matchings using only chords for new
openings are 77, 0 and 41 in the three directions. The three
counts using only offers from pentagons away from the mark
are all zero. Matchings are counted per direction. The replay
constructs both fields and checks every incidence in each success.
It makes no claim about all starts or longer sequences.

## Shared choices for several gaps

Run `phase_mesh_laws.py` with the four arguments of
`phase_layer_bend.py`. The first six of ten inputs are x, y,
u, v, p, q. For splicing, the constraints are x+y=p and u+v=q
modulo two. The common component has one choice y=u, so x+v=p+q.
Omitting that equality gives 128 failures in 1,024 assignments.
The other four laws read the port difference, propagate a switch
through a cubic vertex, add cuts and close a path.
The linked proof took 78,312 instructions, 742,778 raw bytes,
506,135 Zstandard bytes and a median of 4.67 ms over five checks.
These are Boolean implications. The arbitrary finite geometry
and existence of compatible choices are proved in
[Lean](../../../../lean/fourcolor-classical/MettapediaFourColor/LocalPortMeshPlay.lean).

Run `python3 -B phase_mesh.py` for the separate truncated spheres.
The graphs have 72, 144, 216 and 720 vertices. The reduced sets
have 6, 10, 14 and 42 gaps. One changed request takes respectively
1, 2, 3 and 10 complementary cycle switches. The replay verifies
actual fields before and after each switch, an independent full
colouring, and the short cuts on the first three examples.
The [family argument](../../../../lean/fourcolor-classical/compositional/README.md#can-several-gaps-request-different-port-patterns)
explains the exact distance in this move model.

## Recognizing the opposite faces

Run `phase_jump_cover_laws.py` with the four arguments of
`phase_layer_bend.py`. The inputs x,y,u,v are membership flags
for two shared faces and the two tips of an edge. If exactly one
of x,y,u holds and u=v, then exactly one of x,y,v holds. Removing
the tip equality breaks the implication on 192 of 1,024 assignments
including unused inputs. The other laws check alternation, selection
of one matching edge, the reserved colour and conservation of the
two mixed coordinates. Each truth table is read back separately.
The linked proof took 52,031 instructions, 493,031 raw bytes,
327,231 Zstandard bytes and a median of 3.37 ms over five checks.
[Lean](../../../../lean/fourcolor-classical/MettapediaFourColor/LocalPortOppositeGain.lean)
handles connectivity, counting and global colouring.

Run `python3 -B phase_jump_cover.py` to recover face incidences, check
short cuts and test the geometry. The truncated icosahedron, a
144-vertex mesh and a 96-vertex belt with two marked octagons
admit the repair. The program precolours two neighbours alike,
colours in reverse breadth-first order and checks all edges.
Smoothing the ends of one transversal of the mesh gives a sphere
with one **unmarked** octagon. It exceeds the degree limit of
the subcubic argument. The dodecahedron has a connected jump graph.

## Joining an end piece

Run `phase_end_piece_laws.py` with the four arguments of
`phase_layer_bend.py`. The first four pairs of bits encode two
names a,b for the shared vertex and two interior colours x,y.
Transposing a and b sends a to b, keeps x different from b
when x differs from a, and preserves every internal inequality.
Skipping the transposition at x breaks the join on 192 of 1,024
assignments. Two further checks cover common readings and a choice
which preserves the next list. The linked proof took 79,020
instructions, 750,776 raw bytes, 529,309 Zstandard bytes and
a median of 4.87 ms over five checks.

Run `python3 -B phase_end_piece.py` to colour the 142-vertex sphere
with a remaining octagon, two 212-vertex spheres with two octagons
at distances one and three, and a 354-vertex sphere with three at
distances five, five and ten. One choice creates room for greedy
completion in these examples. The replay verifies every edge.
[Lean](../../../../lean/fourcolor-classical/compositional/README.md#when-large-faces-need-their-own-colours)
handles the general selection of an end piece and the required
geometry, including the case of adjacent large faces.

## Allowing blank corners

Run `phase_island_laws.py` with the four arguments of
`phase_layer_bend.py`. Between consecutive independent marks
x,y with blank flag u, the sum x+y+u is odd. Allow adjacent marks
and this breaks on 128 of the 1,024 assignments including unused
bits. Four further implications propagate a jump, join two arcs,
close a rim and restore a precoloured edge. These are local Boolean
claims. [Lean](../../../../lean/fourcolor-classical/compositional/README.md#when-ordinary-jumps-connect-every-face)
proves propagation, the supply test and reconstruction over
arbitrary finite maps in its domain. The linked proof took 42,091
instructions, 398,265 raw bytes, 275,847 Zstandard bytes and a
median of 2.82 ms over five checks.

Run `python3 -B phase_island.py`. The construction flips dual
edges of truncated spheres, then discards the original marking.
All three ordinary jump graphs are connected. The modified rule
recovers 26, 38 and 50 marks on the 144, 216 and 288 vertex maps.
It leaves one, two and three triangles respectively. The replay
independently names the triangles and verifies the entire colouring.
A separate midpoint refinement of the icosahedron has 80 cubic
vertices. There the rule tries to mark every face. Marking just
the twelve odd faces leaves twenty blank corners and degree four
at each remaining face. This is a failure of the recognition test.

## Reading pins from a smaller graph

Run `phase_label_laws.py` with the four arguments of
`phase_layer_bend.py`. The five Boolean results distinguish
two readings by a third side, reverse a side, alternate a
nonzero coordinate and check both the legal list names and
their separation. The shared endpoint is essential. Detaching
it makes the first implication fail on 144 of 1,024 assignments,
including unused bits. The linked proof used 59,106 instructions,
560,972 raw bytes, 377,307 Zstandard bytes and a median of 3.99 ms
over five checks. [Lean](../../../../lean/fourcolor-classical/compositional/README.md#when-blank-triangles-touch)
handles the geometry, whole cycles and simultaneous reconstruction.

Run `python3 -B phase_label.py`. The examples subdivide capped
antiprisms and rotate zero, one or an entire cap of diagonals.
After discarding the construction labels, try roots at eccentricity
six. Mark the root and layer six. In layer two select vertices
with one parent. In layer four select those with two distinct
selected grandparents. Check the incidence test and recover the
coarse graph before using a colouring. The distance rule is an
experimental selector for these inputs.

| Cubic vertices | Faces | Coarse vertices | Pins | Blank triangles | Exposed ring |
|---:|---:|---:|---:|---:|---:|
| 80 | 42 | 12 | 30 | 20 | none |
| 112 | 58 | 16 | 42 | 27 | none |
| 144 | 74 | 20 | 45 | 27 | 9 |

The middle example has two contacts needing the third-side test
outside a blank triangle. The last has a pole isolated in the
coarse graph. The script checks the recovered subgraph, the
complete smaller colouring and every original edge. These are
program replays. The general theorems use the incidence hypotheses
and do not call the selector or the graph matcher.

## An independent set that is too large

Run `phase_halo_laws.py` with the four arguments of
`phase_layer_bend.py`. Five Boolean implications cover the forced
period, the disk fill, the shift at a join, independence on a
pentagon and the equality condition at R. Omitting the shared
avoided colour from the first law gives 24 counterassignments.
The linked proof took 99,703 instructions, 946,848 bytes raw,
674,208 bytes with Zstandard and a median of 5.63 ms over five
checks. The [Lean proof](../../../../lean/fourcolor-classical/compositional/README.md#when-the-largest-independent-set-cannot-be-a-colour-class)
handles arbitrary lengths, sums, quotients and reconstruction.

Run `python3 -B phase_halo.py`. The finite replay checks planarity,
facial triangles, minimum degree five, absence of chordless
quadrilaterals, the degree-five links at chordless pentagons and
the explicit colouring against all edges. The second row also
checks the primal cuts directly.

| Rim | Blocks | Vertices | Independent maximum | Colour sizes in this construction | Proven minimum gap |
|---:|---:|---:|---:|:---|---:|
| 6 | 1 | 74 | 26 | 16, 16, 16, 26 | 0 |
| 7 | 1 | 86 | 30 | 18, 18, 25, 25 | ≥ 1 |
| 8 | 3 | 290 | 98 | 60, 60, 85, 85 | ≥ 3 |
| 7 | 9 | 758 | 254 | 162, 162, 217, 217 | ≥ 9 |

The gap is measured from the independent maximum to the largest
colour class. The lower bound holds for every colouring. The
displayed colouring need not minimize the gap.

## Residue motions

Run `phase_residue_laws.py` with the four arguments of
`phase_layer_bend.py`. Each bit pair means its low bit minus
its high bit modulo three. The five implications check the
three-unit relation, simultaneous avoidance of two zeros, the
one-in-three collision, a blank triangle turn and the difference
of the two vertex readings. Readback tests every ten-bit input
against residue arithmetic. Dropping the third unit condition
gives 64 failures including unused bits. The linked proof used
135,837 instructions, 1,292,315 bytes raw and 952,670 Zstandard
bytes, with a median of 7.10 ms over five checks.
[Lean](../../../../lean/fourcolor-classical/compositional/README.md#when-six-independent-tests-give-one-common-colouring)
carries the geometry, elimination and counting argument.

Run `python3 -B phase_residue.py`. The first four cases use the
embedded inputs of `phase_odd_moves.py` in order. The next two
use other markings of the first and third inputs. The last case
is the seven-position disk chain with one block. Its maximum
marking forces a zero, so a different marking is used.

| Vertices | Marks | Geometric groups | Linear groups | After forced equalities | After moves | Edges checked |
|---:|---:|---:|---:|---:|---:|---:|
| 28 | 6 | 6 | 3 | 1 | 1 | 78 |
| 29 | 5 | 4 | 1 | 1 | 1 | 81 |
| 28 | 5 | 5 | 1 | 1 | 1 | 78 |
| 29 | 5 | 3 | 1 | 1 | 1 | 81 |
| 28 | 6 | 11 | 10 | 10 | 6 | 78 |
| 28 | 6 | 11 | 10 | 7 | 5 | 78 |
| 86 | 18 | 28 | 23 | 6 | 6 | 252 |

The replay uses the displayed graph constructions and fixed marking
choices. It reduces linear forms on the vertex variables, records
the actual motion directions, finds values on a basis of at most
six remaining demands and reverses the moves. The final assignment
is checked on every original edge. These are program checks. The
general theorem does not depend on these marking choices or on the
small search for an explicit witness.

## Which end of a contact?

Run `python3 -B phase_residue_contacts.py`. On the 40-step pentagon
walk, keeping a non-gap class unchanged gives three choices per
position. In 59 of 120 tests a zero is forced, 39 finish within eight
groups and 22 remain wider after the greedy moves. At positions
5 and 7 modulo 10, all three fail. Moving one representative to the
centre solves each of these eight positions with two groups. Across
all 80 slide tests, 39 finish, 24 force zero and 17 remain wide.
Wide tests are undecided by this procedure.

The second replay uses [the Lean edge list](../../../../lean/fourcolor-classical/MettapediaFourColor/LocalPortResidueWindow.lean).
It also constructs the same graph by flipping 10–11 to 5–20 on
the third input of `phase_odd_moves.py`. The program checks the
embedding, short separators and both fields on the 52-vertex cubic
graph. Two perfect matchings meet just at 43–44. The four ports all
have name 3. A shortest finish needs three switches. Thirteen recorded
whole-component switches reach the specific successful field in Lean,
with the component computed afresh on each step.

Lean checks the obstruction for the closed pentagon neighbourhood
and a positive witness for the closed hexagon neighbourhood. It
does not use a program verdict about the embedding. The [argument
and scope](../../../../lean/fourcolor-classical/compositional/README.md#eight-groups-and-the-choice-of-a-neighbourhood)
include a two-step example.

Run `phase_residue_contacts_laws.py` with the four arguments of
`phase_layer_bend.py`. Its four local rules cover equality of the
diamond tips, edge transport on identification, exclusion of the
reserved colour at a neighbour, and composition of two class
agreements. The proof uses 71,007 instructions, 673,889 bytes raw,
480,175 Zstandard bytes and a median of 4.34 ms over five checks.
Removing the common edge gives 24 counterassignments. These are
local Boolean laws. Lean carries the induction over identifications
and the application to all nine cases.

## Two starts at the same opening

Run `python3 -B phase_pipe.py`. It builds the cubic graph by the
[strip formula](../../../../lean/fourcolor-classical/compositional/README.md#when-the-starting-choice-costs-an-entire-tube)
for 2, 3, 10 and 31 joins. The graphs have 34, 46, 130 and 382 vertices.
The program checks the spherical rotation, the 5–6 contact, the twelve
pentagons and the short separators on each instance. At both starts
two perfect matchings meet only at the given edge. The switches are
replayed on the graph with four separate leaves. Omitting the starting
edge of a proposed switch fails the component test.

Run `phase_pipe_laws.py` with the four arguments of `phase_layer_bend.py`.
The four Micromath results give the missing colour of a live wire,
charge a wire change to a changed incident edge, force the next active
edge of a two-colour change, and fill two split sides of equal sum.
Removing the live-wire condition gives 96 counterassignments on the
common ten-bit interface. Both checkers accept the linked proof with
75,607 instructions, 715,951 raw bytes and 502,105 Zstandard bytes.
Median time over five checks was 4.71 ms. Lean handles the induction,
actual components and the three optimality results. These local
proof sizes do not measure a change to the full Four Colour proof.

## Ten paths and six openings

Run `python3 -B phase_height.py` with NetworkX. On spheres with 160,
336 and 576 vertices the program checks the rotation and short cuts,
routes [ten odd paths](../../../../lean/fourcolor-classical/compositional/README.md#ten-paths-and-six-protected-openings)
without a flow search, and constructs a complete colouring by matching
the unpinned vertices. Separately it reverses three whole switches
from a ring colouring to obtain equal arms at each of six contacts.
It checks both matchings and replays the switches forward with four
separate leaves. A truncated component fails the test. The guaranteed
lower bounds on the largest single edit are 15, 23 and 31 respectively,
for any successful equal-arm start at any of the six marks. The
particular switch sequences give upper bounds, with no optimality claim.

Run `phase_height_laws.py` with the four arguments of `phase_layer_bend.py`.
The four Micromath implications check that a live interior triple
contains any chosen live colour, the four ports contain an even number
of its copies, path parities compose, and opposite cycle phases with
a common sign offset give the other two colours at a matched vertex.
Allowing a zero target gives 96 failures on the ten-bit interface.
Both checkers accepted the linked proof with 72,927 instructions,
692,603 raw bytes and 485,756 Zstandard bytes. Median check time over
five runs was 4.81 ms. The global Hall argument, spherical potential,
Euler count and weighted edit bound are Lean results. The sizes above
measure only the four local statements.

## Two partitions and split midpoints

Run `python3 -B phase_spread.py` with NetworkX. The two sources are
the 38-vertex crown with its six marks on one side and a dodecahedron
with three marks of each sign. The script constructs two refinements
of each, then reads a new embedding without the construction names.
It recovers the old faces from pentagon pairs and opposite positions
on hexagons. Both starting maps fail that test. Removing one recovered
mark also fails. The reconstruction uses a matching on the two
partitions of the remaining faces. It checks the resulting colours
at every vertex and the [distance penalty](../../../../lean/fourcolor-classical/compositional/README.md#when-a-best-cut-must-give-way)
on one successful field for each of the three matching colours.

| Cubic vertices | Recovered old faces | Dual spacing | One-sided lower bound |
| ---: | ---: | ---: | ---: |
| 164 | 21 | 3 | 14 |
| 668 | 84 | 7 | 30 |
| 92 | 12 | 2 | inapplicable |
| 380 | 48 | 6 | inapplicable |

The short-cut checks on these four examples are program checks.
The inequality for **every** successful field is proved in Lean.

Run `phase_spread_laws.py` with the four arguments of `phase_layer_bend.py`.
It proves the local lens and triangle rules, preservation of a bit
at a three-way corner, and its change across one marked side
between runs. The readback evaluates the actual challenges on all
1,024 inputs. Omitting midpoint separation admits 192 counterexamples.
Both checkers accepted the linked proof with 46,437 instructions,
439,933 raw bytes and 299,072 Zstandard bytes. Median check time
over five runs was 3.23 ms. The geometric recognition, matching
existence and global counting are separate Lean proofs.

## Matching offers across a cut

Run `python3 -B phase_shore.py` here. The script constructs both
matching witnesses and checks the third colour, faces, signs, short
separators and local parities on spheres of orders 56, 74, 164 and
254. On the 74- and 254-vertex spheres two failing complete first
matchings exchange their cap choices and both resulting matchings
extend. Every crossing edge of the first colour stays fixed.
[The argument for arbitrary length](../../../../lean/fourcolor-classical/compositional/README.md#when-two-defects-force-a-cut)
uses only two cap patterns and reflection.

There is a limit to the single-gate argument. On each saved
36-vertex input of `pair_complement.py`, the twelve marks give a
tight cut of size 21. Of the 108 perfect matchings with bipartite
complement, none uses more than eight marks. The crossing law
therefore forces at least three crossings of every colour. The
first input still has four successful matchings avoiding all
marks. The second has none. These are fixed sign fields on
colourable graphs.

Run `phase_shore_laws.py` with the four arguments of
`phase_layer_bend.py`. The statements cover overlap with three
and two offers, complementary pairs under disjointness, parity
cancellation at the shared gate and two successive colour changes
on a strand. Readback tests every ten-bit input. Weakening three
to two allows six disjoint ordered pairs, each with four settings
of the spare bits. Both Micromath checkers accepted 45,974 linked
instructions, 434,709 raw bytes and 295,241 Zstandard bytes.
Median check time was 3.00 ms over five runs. These are Boolean
implications. The geometric and matching arguments are separate.

## Zigzag ring transfer

Run `python3 -B phase_zigzag.py`. The two examples start with a
six-cycle at each end of 31 rings and the two different nine-wire
cap fields from `phase_shore.py` at the ends of 72 rings. Only the
first rim is ordered for the level check. The first example introduces
both missing colours on the caps by entire component switches. The
second uses the same multiplicities at both ends in different orders.
The script checks every physical edge in the resulting 384- and
1,334-vertex graphs. These examples use four and three adjacent
swaps respectively. Those are construction counts, without a
minimality claim.

Run `phase_zigzag_laws.py` with the four arguments of
`phase_layer_bend.py`. The five Boolean implications prove the
local reversal, the third colour on the shared edge, the exchange
of consecutive inputs, propagation of two possible carries, and the
restriction when one colour is missing. In the encoding 1, 2 and 3
are the three colours, so the third is the XOR of the other two.
Readback checks the hypotheses and bad outputs on all 1,024 settings
of the five two-bit inputs. Removing the second vertex condition
in reversal gives 42 failures.

The linked proof passed both Micromath checkers with 161,206
instructions, 1,541,049 bytes and 1,133,529 Zstandard bytes. Median
check time was 8.84 ms in five runs. This measures the five local
laws. [Lean carries the counting, sorting and geometry](../../../../lean/fourcolor-classical/compositional/README.md#sorting-through-hexagonal-rings).
There is no full-proof size comparison here.

## Balanced prefixes

Run `python3 -B phase_leveling.py`. The two cycle-cap examples start
with the fixed runs and stripes in the [hand argument](../../../../lean/fourcolor-classical/compositional/README.md#what-changes-when-the-two-ends-are-free).
The script changes whole two-colour paths, tracks both banks, and
checks the colours at every cap vertex and both vertices of every
ring cell, including the final alignment. It uses deterministic
choices and pads the schedule to return to the original column labels.

| Wires per bank | Path exchanges | Adjacent swaps | Active batches | Peak simultaneous swaps | Rings with padding |
|---:|---:|---:|---:|---:|---:|
| 140 | 254 | 990 | 853 | 2 | 1,960 |
| 252 | 528 | 1,710 | 935 | 3 | 2,016 |

These are construction costs. In these examples a different choice
of cap colours also works through a single ring. The general theorem
allows an arbitrary properly coloured exterior and needs no search
for such a special choice.

Run `phase_leveling_laws.py` with the four arguments of
`phase_layer_bend.py`. The Micromath statements check restoration
of two distinct component names, discharge of one repeated name,
conversion of the two signed bank readings to physical changes,
and the two-colour switch at a cubic vertex. The challenge reader
checks each Boolean interpretation on all 1,024 inputs. Dropping
the combined parity condition admits 128 failing inputs.
The linked proof passed both checkers with 72,013 instructions,
683,189 raw bytes and 469,042 Zstandard bytes. Median check time
was 4.45 ms in five runs. These are local statements. The unbounded
induction, graph geometry and common colouring are proved in Lean.
No full-proof compression is claimed.

## Restoring a deleted vertex with linked anchors

`phase_flood_laws.py` proves four local steps for the reverse deletion
argument in [Lean](../../../../lean/fourcolor-classical/MettapediaFourColor/LocalPortFloodShift.lean).
A two-bit translation on one side preserves comparison on an edge
when vertices in the same colour pair move together. An interval
separating the first two of four circular marks splits an opposite
pair. With all four colours present, translating across that split
makes an opposite pair equal. A repeated colour leaves a spare.

Run the script with the same four arguments as `phase_leveling_laws.py`.
The linked proof takes 93,418 instructions, 890,073 bytes or 641,428
bytes with Zstandard. The decoder compares the premises and failure
bits on every input. Dropping the component condition from the edge
law gives 192 failing inputs. These are local Boolean proofs. The
existence of a planar cut, the peeling argument, the geometric
hypotheses and the whole-graph reconstruction are proved in Lean.

## A decagon with no free corner

Take the ten sites surrounding an isolated pentagon and mark each
site whose face has size five. Sector i sees sites 2i through 2i+2,
cyclically. A sector is free when all three are unmarked.

`phase_decagon_laws.py` proves both directions of a small test.
There are no consecutive free sectors exactly when the marks contain
one of the sets {0,4}, {0,5}, {0,3,7}, {1,3,7}, up to rotation by
an even number of sites. Extra marks are allowed.

To check by hand, each five-site window beginning at an even site
needs a mark. If a seam is marked, rotate it to 0. A mark at 4, 5
or 6 suffices for a pair. Otherwise there must be a mark at 2 or 3
and one at 7 or 8. Only 3 and 7 together avoid another such pair.
With no marked seam, the odd sites must cover the edges of a
five-cycle. They contain three sites whose two omitted sites are
nonconsecutive. This is the fourth pattern. In reverse, each listed
set meets all five windows.

Run the script with the same four arguments as `phase_leveling_laws.py`.
Both checkers accept 47,164 instructions, 445,026 bytes or 316,418
bytes with Zstandard. The separate readback finds 903 blocked masks
among 1,024. Omitting the fourth pattern misses 11. The Boolean test
classifies the absence of this particular opportunity. The
[geometric argument](../../../../lean/fourcolor-classical/MettapediaFourColor/LocalPortFloodFree.lean)
in Lean supplies a colouring when the opportunity is present.

## A returning set of contacts and a diagonal flip

Run `python3 -B port_belt.py` with NetworkX. These are geometric
controls for the [Lean argument](../../../../lean/fourcolor-classical/compositional/#an-alternating-rim-of-arbitrary-length).
They use vertex colours on the triangulation. No new Micromath
instructions or coverage entries are credited for these tests.

On 42 and 52 vertices the rim alternates between fives and sixes.
The opposite tips follow the second endpoint of each directed rim edge.
Both examples start with a single colour clash on edge 2–5. Neither
can be repaired by refilling the rim and tips while fixing the rest,
even if the central colour is freed. The script checks this by a small
exhaustive search. Changing one entire exterior component suffices in
each case. The changed vertices are {12,13} and {12,39,40} respectively.
The final checks inspect every edge of the original triangulation.

For the geometric test allow all centres and begin with every five.
The two spheres retain 8 and 10 fives under deletion. Flip diagonal
4–2 to 3–5 on the first sphere. The minimum degree stays five and
the short separator check still finds only trivial five cuts. Every
candidate can now be deleted. This disproves universal supply by
these offers alone under those geometric tests. It says nothing about
the absence of other repairs. The same test retains 9 fives on
`SPARE`, 15 on `RETURN` and none on `SQUARE` or `ORBIT`.

## Three fillings with pairwise compatible choices

A boundary can support each pair of three fillings, yet support no
single colouring that works for all three. This remains true when the
three pairwise witnesses come from **one Kempe class of the exterior**.

Take a ten-cycle numbered 0 through 9. On its outside add edges
1–3, 4–6 and 7–9. Connect vertex 10 to the resulting seven-cycle
0,1,3,4,6,7,9. On the other side put a wheel of degree seven. Vertex
0 is the retained petal. The six other petals see successive intervals
along 1 through 9. A five spans one edge, a six spans two, and
consecutive intervals share one endpoint. Use these three orders.

```
A   5 5 6 6 5 5          B   5 5 6 5 5 6          C   6 5 5 6 5 5
```

These are alternative interiors of a disk. We ask for **one** exterior
colouring that extends separately over each requested interior. The
private vertices of different interiors may have different colours.

Start with `01020212013` on 0 through 10. The following switches start
afresh in each row. The listed sets are whole two-colour components.

| Fillings | Switches in order | Exterior choices up to palette |
|---|---|---:|
| A and C | none | 3 |
| A and B | 0 and 1 on {0,1,2,8,9} | 3 |
| B and C | 1 and 2 on {1,3}, then 0 and 2 on {4,5} | 2 |
| A, B and C | impossible | 0 |

**How to check the obstruction.** Fix the colours of 0,1,10 to
0,1,3. There are 21 ways to complete the seven-cycle in three colours
and two choices at each of 2,5,8. For each of these 168 words, try a
hub colour different from 0. Start with the possible petal set {0}.
For each interval, discard the hub colour and the colours on that
interval. Of the remaining colours keep those differing from at least
one possible predecessor. Finish by requiring a colour different from
0. For B and C together only the ten-cycle words `0102102102` and
`0102132102` work. Neither passes A. The enumeration is a computer
check. The short list rule explains what it tests.

**Larger spheres.** Insert a copy of the icosahedron along each of
the triangles (1,2,3), (4,5,6), (7,8,9) and (0,1,10), identifying
one face with the triangle. Each attachment adds nine vertices.
In each completion there are now 54 vertices and minimum degree
five. Any common colouring would restrict to a common colouring
before insertion. Conversely a colouring of a triangle extends by
renaming a proper colouring of the icosahedron. An attached piece
cannot connect two previously separate components of a colour
pair, since the interface vertices of those colours are already
adjacent. The examples have separating triangles. They do not
settle selection under internal six-connectivity.

Run the [replay](port_triple.py) in a fresh output directory with
the same Micromath checkout as above and NetworkX installed.

```sh
python3 -B port_triple.py "$UM" "$OUTPUT"
```

The program checks planarity and degrees, all pair witnesses and
switches on both sizes, and the 168 exterior choices. Micromath
checks the negative statement directly on 32 vertices with 104
edges, sharing the 11 exterior vertices across three separate sets
of seven interior vertices. This union is a constraint graph. Only
the individual spheres are asserted planar. The encoded statement
uses two bits per vertex, with no palette restriction. Readback
checks each edge formula on its four input bits. Both checkers also
reject the proof against the false target obtained by dropping C.

| Instructions | Raw bytes | Zstandard bytes (`-3 -T1`) |
|---:|---:|---:|
| 389,168 | 3,871,690 | 3,071,534 |

```text
challenge  751acdab36561c8af7a29035283a38b24058d4458c631449b0e5f2a80aa9154e
proof      46ddddd033d1e0bd64310e113fee6c20d08382a6bb81331a38a237a292818877
```

A common proof can still branch on the requested interior or stop
at different times. The obstruction concerns a common final colouring.

## Cutting a link at one proposed exit

Write one bit per neighbour of a vertex in the triangulation. A one
means deleted. Suppose at least two neighbours are deleted and at
least one survives. Mark any deleted neighbour and cut it out of the
circle. The remaining path still contains both kinds, so it has a
change between consecutive entries. The deleted endpoint is a second
possible exit.

`phase_gateway_laws.py` checks the summary of a nonempty path. Keep
the first and last bits, whether a change occurs and whether at least
two entries are deleted. For concatenation, count the join itself
as a change if the endpoint bits differ. The threshold is reached
if either part already reaches it or both parts contain a deletion.
The laws check preservation of both kinds of presence, reassociation
of the threshold calculation, the cut argument and the seven cyclic
pentagon profiles with at least one pentagonal neighbour.

Run with the four arguments of `phase_leveling_laws.py`. Both checkers
accept 71,624 instructions, 679,129 bytes or 482,623 bytes with
Zstandard. Dropping the second deletion gives 32 failing inputs
among the 1,024 encodings, including copies from unused bits.
[Lean](../../../../lean/fourcolor-classical/MettapediaFourColor/LocalPortFloodBlock.lean)
uses paths of arbitrary length and proves where the exits lead in the
embedded graph. This Boolean proof covers the summary laws alone.

## Two ends of an open chain

Read a path of alternating flanks and anchors from left to right.
A hot site is marked. An active cold anchor needs a mark on each
adjacent flank or an active anchor beyond that flank, independently
on the two sides. There are no anchors beyond the two ends of the
path. An anchor can itself be hot.

Keep two counts saturated at two, the numbers of active anchors
and of hot sites. Remember whether the last anchor is active and
whether it still needs its right side justified. The invariant is

* One or more active anchors require at least one mark.
* The mark count plus the pending right side covers the active count.

`phase_frontier_laws.py` proves preservation when appending one
flank and one anchor, then closes the last flank. The empty prefix
has zero counts and no pending side. Two active anchors require at
least two marks. Dropping the right-side check fails on two of
1,024 encodings. The third law retains the original colour of a
sole active anchor on a pair of boundary incidences, using both
bits of each colour.

Run with the four arguments of `phase_leveling_laws.py`. Both checkers
accept 33,283 instructions, 314,218 bytes or 212,769 bytes with
Zstandard. Readback compares the operands even on malformed
thresholds. [Lean](../../../../lean/fourcolor-classical/MettapediaFourColor/LocalPortFloodBlockedEnds.lean)
proves the geometric contact condition and the result for general
ordered anchor sets by removing the earliest anchor. The Micromath
proof covers the finite transition, finish and colour laws.

## One seven seen from two directions

`phase_clasp_laws.py` checks the same set of contacts in both
orientations of a rim. The anchors in the first orientation are

| Length | Anchors |
| --- | --- |
| 7 | 0, 3, 5 |
| 9 | 0, 3, 5, 7 |
| 10 | 0, 3, 5, 8 |
| 11 | 0, 3, 5, 7, 9 |

Reflect the anchors by sending i to 1 − i modulo the rim length.
Keep the contacts fixed. In at least one orientation, the contacts
outside the anchors cannot consist of exactly two consecutive
sites. Position 3 is always an anchor, so ten input bits suffice.
The [geometric argument](../../../../lean/fourcolor-classical/MettapediaFourColor/LocalPortFloodClasp.lean)
in Lean explains why these would be the contacts of a blocking
seven. Micromath checks the exclusion on the four rims.

Run with the four arguments of `phase_leveling_laws.py`. Both
checkers accept the joined proof with 14,404 instructions, 134,788
bytes or 70,508 bytes with Zstandard. Median replay took 1.54 ms
over five runs. Readback tests both predicates on all 1,024 inputs
per length. Reflecting the contacts as well as the anchors gives
64, 32, 32 and 16 failures respectively, including unused input
bits. This deliberately broken claim is also tested against the
checker on the seven-site rim.

## Choosing an origin on a hexagon

`phase_pivot_laws.py` reads the direct fillings and the words
requiring an exchange from the three Lean files
[QuadTurns](../../../../lean/fourcolor-classical/MettapediaFourColor/LocalPortFloodQuadTurns.lean),
[PairTurns](../../../../lean/fourcolor-classical/MettapediaFourColor/LocalPortFloodPairTurns.lean)
and [ThreeTurns](../../../../lean/fourcolor-classical/MettapediaFourColor/LocalPortFloodThreeTurns.lean).
The challenge proves that each admissible rim word either takes
one of those fillings or reaches the start of a listed exchange
by choosing an origin and naming the colours. On 565656 the
three origins are the beginning of each 56 block. On the other
two layouts the origin stays fixed.

| Petals | Named rim | Starts | Need an exchange |
| --- | --- | ---: | ---: |
| 565556 | 0120a0bc | 18 | 8 |
| 565666 | 0120ab0c0d | 54 | 23 |
| 565656 | 0120ab0cd | 36 | 25 |

Letters are nonzero and adjacent letters differ. Each petal of
degree five sees two consecutive rim sites. A six sees three.
Consecutive petals share an end site. Lean proves the subsequent
component exchanges and the supply of the anchored rim. The
parser connecting the input lists to the challenge is external.

Run with the four arguments of `phase_leveling_laws.py`. Readback
compares the inputs and both alternatives on the admissible words
using the cyclic intervals directly. Omitting 012023031 leaves a
start uncovered and the altered challenge rejects the proof.
Both checkers accepted the original, with 118,169 instructions,
1,118,659 bytes or 829,629 bytes with Zstandard. Median replay
took 6.45 ms over five runs.

## Allowing additional occurrences of the common colour

Run `phase_pivot_laws.py` with `--ties` and the same four arguments.
The first edge has colours 0 and 1. The two possible names for
the remaining colours are interchanged together on the whole
rim. A letter can be any colour subject to properness, including
0 where its neighbours permit it.

| Petals | Rim | Starts | Need an exchange |
| --- | --- | ---: | ---: |
| 55556 | 010abc | 21 | 5 |
| 55566 | 010ab0c | 18 | 4 |
| 56556 | 01ab0cd | 42 | 18 |
| 55666 | 01ab0c0d | 63 | 13 |
| 56566 | 01a0bc0d | 36 | 18 |

The challenge reads the fillings and exchange starts from
`LocalPortFloodTieTurns` followed by the five digits of the
layout. Omitting 01201201 on the last layout loses both names
of the same obstruction to direct filling. Both checkers
accepted the original challenge and the altered target fails.
The stream has 153,927 instructions and 1,469,438 bytes or
1,058,612 bytes with Zstandard. Median replay took 8.12 ms
over five runs. Lean handles the subsequent exchanges and
[selection on a large face](../../../../lean/fourcolor-classical/MettapediaFourColor/LocalPortFloodMixedLink.lean).

## Two pentagons at a common seam

Run `phase_pivot_laws.py` with `--seams` and the same four arguments.
Position 0 is shared by the first and last petals. The first
three colours are named 0, 1, 2. Each letter is nonzero and
neighbours have different colours.

| Petals | Rim | Starts | Need an exchange |
| --- | --- | ---: | ---: |
| 565565 | 0120a0bc | 18 | 8 |
| 565665 | 0120ab0cd | 36 | 25 |
| 566665 | 0120a0b0cd | 54 | 23 |

On the first and last layouts, reading backwards from position
0 and renaming all colours together reduces the starts to 12
and 33 representatives. On the middle layout the reflected
play handles 566565. Lean checks the subsequent exchanges
and the [shared position in the actual graph](../../../../lean/fourcolor-classical/MettapediaFourColor/LocalPortFloodDoubleWheel.lean).
Both checkers accepted the direct filling or exchange entry
challenge. Removing 0120101023 from the last layout breaks it.
The stream has 123,104 instructions and 1,165,444 bytes or
865,958 bytes with Zstandard. Median replay took 6.99 ms over
five runs.

## Marking the seam between hexagons

Run `phase_pivot_laws.py` with `--third` and the same four arguments.
These two plays start with a pentagon followed by two hexagons.
Mark the seam between them. The letters range over nonzero colours
subject to unequal neighbours.

| Petals | Rim | Starts | Need an exchange |
| --- | --- | ---: | ---: |
| 566555 | 0120a0bc | 18 | 6 |
| 566655 | 0120a0b0c | 27 | 2 |

Both checkers accepted the direct fillings or entry to an exchange.
Deleting 012020301 from the second play breaks coverage. The proof
uses 32,312 instructions and 305,542 bytes or 209,277 bytes with
Zstandard. Median replay over five runs took 2.32 ms.
[Lean](../../../../lean/fourcolor-classical/MettapediaFourColor/LocalPortFloodThirdTurns.lean)
checks the exchange replies. The geometric argument locating the
seam also runs in Lean.

## Which directions cover a pentagon?

Run `phase_ray_laws.py` with the same four arguments. The first
five bits mark the directions of incoming paths around a pentagon.
The next five say which neighbours are hexagons. Each path forces
its own position and both adjacent positions to be hexagons.

Two nonadjacent directions force all five. Conversely if all
directions lie in a single adjacent pair, their forced positions
miss at least one site. Deleting the nonadjacency requirement
leaves exactly five failures, one per rotation of two adjacent
directions and a single uncovered pentagonal neighbour.
[Lean supplies the path geometry](../../../../lean/fourcolor-classical/MettapediaFourColor/LocalPortFloodTwoRays.lean).

The two implications took 20,850 instructions, 196,573 bytes
or 130,664 bytes with Zstandard. Both checkers accepted the
combined proof. Median replay over five runs took 1.74 ms.

## Two wheels at a shared hexagon

Run `phase_two_wheel_laws.py` with the four usual arguments.
The first implication places two nonadjacent directions in the
three available places of a six-cycle. Both extremes must occur.
The second reads around the shared hexagon, putting the two
wheel centres at 0 and 1. A contact missing both centres and
their neighbours forces a marked middle position of at least
one wheel, in either orientation.

On a seven-cycle position 4 would miss both middle positions.
Both orientations fail this negative control. This is a local
statement about positions. [Lean](../../../../lean/fourcolor-classical/MettapediaFourColor/LocalPortFloodSplitSeam.lean)
shows why the actual link has six places. The combined proof
passed both checkers with 8,338 instructions, 77,237 bytes or
43,646 bytes with Zstandard. Median replay over five runs took
1.10 ms.

## An anchor opposite a pentagon

Use `phase_pivot_laws.py --axial` with the usual four arguments.
The marks now include the private site opposite a pentagon. On
565656 the input is `0120a0b0c`. On 565666 it is `0120a0bc0d`.
Letters stand for nonzero colours, with unequal neighbours. No
rotation of either word is used.

The first challenge covers 27 words, 10 needing an exchange. The
second covers 54 words, 35 needing an exchange. Deleting the
delayed input `0120103201` from the longer rim breaks coverage.
Both checkers accepted the combined proof of 58,864 instructions,
556,973 raw bytes or 405,271 bytes with Zstandard. Median replay
over five runs took 3.63 ms. These are entry tests. [Lean checks
the actual exchange strategies](../../../../lean/fourcolor-classical/MettapediaFourColor/LocalPortFloodAxialStrategy.lean)
and supplies the geometry.

## Openings at a pentagon

Add `--openings` to the two-wheel command to check the choice
of a pair of neighbouring wheel centres and the shorter seam.
One mark or fewer leaves two consecutive centres with both
flanks clear. On a five-cycle the only site missing both
centres and their other neighbours meets both flanks.

The challenge builder checks both statements on all 1,024
inputs, including unused bits and the two orientations.
Replacing the upper bound by a mark at position 0 allows
additional marks and fails on 480 assignments. Both checkers
accepted the positive proof with 14,342 instructions, 134,681
bytes or 90,982 bytes with Zstandard. Median replay over five
runs took 1.4 ms. Lean supplies the embedded links and the
global count.

## An anchor beside a pentagon

Use `phase_pivot_laws.py --flanks` with the four usual arguments.
The first edge is named 01, leaving a possible swap of 2 and 3.
A letter may equal zero if the rim stays proper.

| Petals | Rim | Words | Need an exchange |
| --- | --- | ---: | ---: |
| 565666 | 010abc0d0e | 189 | 68 |
| 566566 | 010ab0cd0e | 108 | 70 |
| 566666 | 010ab0c0d0e | 162 | 64 |

Dropping 01012010302 and its colour mate fails the last test.
Both checkers accepted the 217,123 instructions in the positive
proof. The stream used 2,099,769 bytes, 1,599,677 with Zstandard.
Median replay over five runs took 10.79 ms. This checks direct
fillings and admission to exchange lists. [Lean supplies the
geometry](../../../../lean/fourcolor-classical/MettapediaFourColor/LocalPortFloodFlankColour.lean)
and checks the actual exchanges and restoration.

## Two sites, one common neighbour

Use `phase_two_wheel_laws.py --arms` with the four usual arguments.
The first law tracks surviving conflicts at 0, 3, 5, 7 and 9.
Exclude 0 and 3. A conflict at 9 implies one at 0. A conflict
at 5 either sees one at 3 or has at most one neighbour besides
6. The same holds for 7 and 9. Thus only 5 and 7 can survive,
both with the stated bound. Omitting the exclusion at 0 fails.

The second law reads three two-bit colours, one for site 6
and one additional neighbour on each side. At least one of
the four colours is missing. Allowing a fourth independent
neighbour fails on 24 permutations of the palette. Readback
checks all 1,024 assignments per law, including unused bits.
The checkers reject the joined proof against the weakened
hypotheses of the first law.

Both checkers accepted the ordinary 18,996-instruction stream.
It used 179,832 bytes, 119,473 with Zstandard. Median replay
over five runs took 1.90 ms. [Lean](../../../../lean/fourcolor-classical/MettapediaFourColor/LocalPortFloodStraightPaint.lean)
proves that the actual rim supplies the hypotheses, selects a
common colour and reconstructs the whole field. These sizes
measure only the two Boolean laws.

## Square and pentagon shore choices

Run [shore_choice.py](shore_choice.py) with the Micromath tree,
curriculum bridge, Dedukti executable and an output directory.
Each input bit records a whole boundary pattern attainable by one
complete colouring of one shore. The square uses three bits per
shore and the pentagon ten. Each law concludes that the two shores
share at least one pattern.

The [hand argument](../../../../lean/fourcolor-classical/compositional/README.md#a-joint-choice-across-a-pentagon)
explains the cone, balance, one-ear and two-ear premises. Evaluating
the serialized expressions on all twenty-bit inputs gives 90 ordered
pairs of disjoint pentagon supports satisfying cone and balance. Adding
the one-ear condition leaves 40, adding the two-ear condition alone
leaves 10, and imposing both leaves none. These are abstract supports.
The negative check removes the two-ear implication.

Both checkers accepted the linked proof of the two choice laws.
The square and pentagon producers used 8,502 and 51,188 instructions
before export. The complete stream used 59,701 instructions,
565,563 bytes or 420,540 with Zstandard. Median replay over five
runs took 3.74 ms. Lean supplies the embedded geometry and actual
colourings in [FiveCycleDescent](../../../../lean/fourcolor-classical/MettapediaFourColor/FiveCycleDescent.lean).
The stream measures only the finite intersection arguments.

## Colour differences on a straight row

Run `python3 -B straight_law.py MICROMATH CURRICULUM DK OUTPUT`
in this directory with the stock tree, the curriculum bridge, the
Dedukti checker and a fresh output directory. The [six laws](straight_law.py)
explain how a forced row propagates, why two choices stay available,
how the two pairs of colours alternate, how either end condition
prevents failure and how one exchange breaks alternation.

Each formula has five two-bit colour slots. Readback compares every
serialized premise and the proposed failure with the direct colour
test on all 1,024 assignments. Removing distinctness of the two
previous choices makes the spreading rule false. Both checkers
accepted the linked proof, with 172,128 instructions in 1,656,892
bytes, or 1,228,388 with Zstandard. Median replay over five runs
took 8.91 ms. This measures the six palette laws together. The
[proof for arbitrary lengths](../../../../lean/fourcolor-classical/compositional/README.md#a-straight-return-to-a-five),
the geometry and the selection of whole components are in Lean.

## Three paths at a five beside a six

Run `python3 -B three_paths.py MICROMATH CURRICULUM DK OUTPUT` here.
Use the same stock tree, curriculum bridge and Dedukti executable
as for the straight row. In the [boundary order](../../../../lean/fourcolor-classical/compositional/README.md#three-paths-at-a-five-beside-a-six)
`u j b k v z w`, a paired failure reads `0212012` after reflection
if needed and a permutation of the colours. Use one fixed nonzero
XOR difference throughout. Translating all colours by that difference
if necessary, leave the first site fixed.

The [three formulas](three_paths.py) test the six remaining switches
and two proposed two-bit centre colours. They rule out a proper
filling when the specified paths keep the indicated switches equal.
Readback checks each premise on every ten-bit assignment. Removing
the first path for difference 1 or the path for difference 2 allows
a filling. The first weakening is also a negative checker control.

The three producers used 19,382, 14,277 and 17,257 instructions
before export. Both checkers accepted the joined stream of 50,929
instructions, 481,657 bytes or 329,585 with Zstandard. Median replay
over five runs took 3.20 ms. Lean handles actual connectivity,
arbitrary sequences, projection and the converse. The stream
measures the obstruction for the three palette splits.

### Five switches

Run `python3 -B five_switches.py MICROMATH CURRICULUM DK OUTPUT` here.
The [ten laws](five_switches.py) check both branches of each row of
the [five-switch table](../../../../lean/fourcolor-classical/compositional/README.md#five-switches-and-a-count).
Seven flags select the rim sites in the switched component. The
selected set must contain the root, avoid the specified separated
sites, stay inside the pair and agree along rim edges in the pair.
Each exit allows its stated centre colours. Each continuation gives
its stated next rim. The remaining three input bits are unused.

Readback checks every serialized premise on all 1,024 assignments,
checks that each row has a permitted switch and finds a counterexample
to every rule when the separation conditions are dropped. Both
checkers accept the joined stream. The last weakened continuation
is the negative checker control. The proof uses 24,941 instructions
and 230,308 bytes, or 105,055 bytes with Zstandard. Median replay
over five runs took 1.85 ms. Planar separation, actual component
switches, reversal and counting are proved in Lean.

### Two axes

Run `python3 -B two_axes.py MICROMATH CURRICULUM DK OUTPUT` here.
The [two rules](two_axes.py) check the colour part of the
[three-switch argument](../../../../lean/fourcolor-classical/compositional/README.md#three-switches-to-line-up-a-six).
Fix adjacent colours 0 and 1, use eight bits for the other four
sites and three for the second gap. Nine input bits are unused.
A proper nonterminal rim selects a nonzero difference and a turn.
For every other turn of that split, the selected root sees only
itself and immediate neighbours on its shore in its colour pair.
Interchanging that set decreases the rank.

The reader compares each serialized premise to the set calculation
on all 2,048 inputs, repeated across unused bits. Dropping the
second-gap condition gives a false challenge. Both checkers accept
the joined proof with 543,043 instructions and 5,994,019 bytes, or
4,198,148 bytes with Zstandard. Median replay over five runs took
31.54 ms. Lean supplies palette transport, the planar cut, the
actual component and the iteration. The separate counting argument
for a prescribed axis is proved in Lean.

### Diamond moves

Run `python3 -B diamond_moves.py MICROMATH CURRICULUM DK OUTPUT` here.
The [ten laws](diamond_moves.py) cover the switch rows in the
[diamond count](../../../../lean/fourcolor-classical/compositional/README.md#two-hexagons-between-two-pentagons).
Eight bits mark the open-closed interval between two gaps. The interval
excludes site zero, has exactly two transitions, changes at the named
gap and changes only between different pair labels. For each of the
three possible choices of pairs to swap inside, the circuit tests the
actual colour inequalities for a filling or the equality pattern of
an earlier row in all four orientations.

The reader compares every constraint on every mask with direct
enumeration of colour assignments, including all values of the two
unused inputs. Across ten rows there are 46 legal gap replies.
Removing the arc conditions makes each rule false. Two builds gave
the same joined proof, accepted by both checkers, with 124,096
instructions in 1,171,030 bytes (717,708 with Zstandard). The second
build took a median 6.49 ms over five checks. Lean supplies a second
gap on a sphere, realizes the moves by actual component switches
and proves the signed cancellations and the resulting count.

### Adding one column at a time

Run `python3 -B diamond_carry.py MICROMATH CURRICULUM DK OUTPUT` here.
The [three carry rules](diamond_carry.py) are the arithmetic part of the
[pentagon path argument](../../../../lean/fourcolor-classical/compositional/README.md#following-the-pentagons).
They check the same digit equation as
[`Binary.column`](../../../../lean/fourcolor-classical/MettapediaFourColor/LocalPortDiamondColumn.lean).

Take nonnegative counts A and B. Let C be the nonnegative excess of
the other flank over B. Add T = A+B, L = T+A, M = B+C, D = L+M,
E = B+B, F = E+B. The geometry gives D = F. At each bit let δ be
the sum of the four incoming carries on the left minus the sum of
the last two. For each δ in {0,1,2}, given equality of the bits of
D and F, the next δ′ lies in the same range and

```
                2a + c + δ = b + 2δ′.
```

Here a,b,c are the current bits of A,B,C. All three are arbitrary,
as are the six incoming carry bits. The two uses of each intermediate
wire share its value. Direct division with remainder checks all
serialized conditions over all 512 assignments and both values of
the unused bit. Removing agreement of D and F falsifies each rule.

Both checkers accepted the same 152,125-instruction proof in two
runs, with 1,452,085 bytes before compression and 1,081,414 with
Zstandard. The median of five checks in the second run was 7.78 ms.
Lean proves that the [columns compose](../../../../lean/fourcolor-classical/MettapediaFourColor/LocalPortDiamondStream.lean)
for arbitrarily large counts and
[connects the calculation to graph witnesses](../../../../lean/fourcolor-classical/MettapediaFourColor/LocalPortDiamondDigits.lean).
The correspondence between the two systems uses a program to read
back the Boolean formulas. The checker for each system accepts its
own proof independently.

### Moving one digit through a set

Run `python3 -B interval_pullback.py MICROMATH CURRICULUM DK OUTPUT`
here. The [three laws](interval_pullback.py) are for the three ways
to divide the four colours into pairs. Each law sees one colour,
an interval membership flag, two pair switches, a claimed membership
bit and four arbitrary bits giving the accepted set at that digit
with the other digits fixed.

Exchange the chosen entries in the set and read the original digit.
The result agrees with exchanging the digit and reading the original
set. The proof tests agreement with an arbitrary claimed bit. Reading
the unchanged set at the unchanged digit gives a false control.
Readback compares the serialized formulas on all 1,024 inputs per law.
Dedukti checks the join. Two runs produced the same 96,191-instruction
proof, with 915,639 bytes before compression and 677,407 with Zstandard.
Both checkers accepted it. The second median over five checks was
5.49 ms.

The [Lean argument](../../../../lean/fourcolor-classical/compositional/README.md#a-wheel-with-a-pentagonal-neighbour)
also proves the address calculation, composition across sites,
seven rounds on a nine-site wheel, geometric supply of cuts and
reconstruction. The Micromath result covers the single-digit
permutation with all other colours fixed. No implication between
the two checkers is assumed.

### Keeping an edge fixed

Run `python3 -B fixed_edge.py MICROMATH CURRICULUM DK OUTPUT`
here. For each of the three pairings, the [exchange rule](fixed_edge.py)
takes a site colour, its side of the cut, the side of the final
site, two switches and a proposed report of the new colour and
whether either anchor moves.

The first site is outside the interval. Its colour is zero and
the last colour is one. When the last site is inside, reverse
the side for the pair containing one. For the pairing of zero
with one this case would violate the turn condition and is
excluded. A correct report agrees with the ordinary switch and
a uniform relabelling, with neither anchor moving. Omitting the
relabelling fails for both pairings that can move the last colour.

Readback checks the two report predicates on all 1,024 inputs
per pairing. Dedukti checks the join. Both Micromath checkers
accepted the same 62,621-instruction stream on two runs. It
occupied 595,507 bytes and 418,444 bytes with Zstandard. The
second median over five checks was 3.87 ms. The geometric cut,
[ten rounds and the distance bound](../../../../lean/fourcolor-classical/compositional/README.md#two-large-faces-near-each-pentagon)
are proved in Lean.

### Two rows between poles

Run `python3 -B pole_column.py MICROMATH CURRICULUM DK OUTPUT`.
The [column rule](pole_column.py) checks the first join, an
arbitrary interior join and the wrap. Inputs give all four
two-bit colour names and the parities of the index and ring length.
The four names must be distinct. The six edge tests check the
two poles, the rows, the current seam and the forward diagonal.
Using D for the current petal at every step fails.

Readback checks each serialized edge test, the palette and the
conflict predicate on all 1,024 inputs to each join. Dedukti checks
the composition. Both checkers accepted the 168,764-instruction
proof, 1,619,688 bytes before compression and 1,262,667 bytes with
Zstandard. Two runs agreed byte for byte. The second median over
five checks was 9.16 ms.

[Lean proves](../../../../lean/fourcolor-classical/compositional/README.md#two-poles-of-arbitrary-degrees)
that these are the actual incidences, that the index cases cover
every ring length and that the two-row filling extends the
exterior in the spherical induction. The Micromath stream checks
the local colour rule only.

### Pentagon links

Run `python3 -B pentagon_link.py MICROMATH CURRICULUM DK OUTPUT`.
The [link laws](pentagon_link.py) express three facts about a
five-cycle. Two vertices cannot have two common neighbours.
An edge has a place outside the closed neighbourhoods of its
ends. Marks meeting every edge must include an adjacent pair.
Specifying which adjacent pair fails.

The inputs are two five-bit masks. Readback checks each serialized
hypothesis and failure predicate over all 1,024 inputs per law.
Dedukti checked their composition. Both checkers accepted the
43,630-instruction stream, 411,324 bytes raw and 283,250 bytes
with Zstandard. Two runs agreed byte for byte. The second median
over five checks was 3.04 ms.

[Lean](../../../../lean/fourcolor-classical/compositional/README.md#a-fork-or-four-short-rims)
identifies the link, forces the additional pentagons and sums
the curvature contributions. This stream covers the five-cycle
steps.

### Petal transfer and spacing

Run `python3 -B petal_step.py MICROMATH CURRICULUM DK OUTPUT`.
The [step law](petal_step.py) takes two arbitrary four-bit sets
of colours and a proposed successor. One common colour must differ
from that successor. The intersection must therefore be nonempty
and different from the singleton containing just the successor.
Checking separate nonemptiness fails. Three further laws test
the five-place window and the remaining rings of sizes seven and
eight when marks at distances two and three are forbidden.

Readback checks the predicates over all 1,024 inputs to each law.
Dedukti checks the join. Both checkers accepted the same ordinary
stream in two runs, with 69,528 instructions, 658,206 bytes raw
and 466,446 bytes with Zstandard. The second median over five checks
was 4.10 ms.

[Lean](../../../../lean/fourcolor-classical/compositional/README.md#a-fork-is-necessary)
supplies the geometric spacing proof, counts the contributions,
constructs a path of arbitrary length from the step relation and
checks the 81 requests at the seven-petal wheel. The stream
checks the four stated local laws.

### An exposed neighbour

Run `python3 -B exposed_petal.py MICROMATH CURRICULUM DK OUTPUT`.
The [two laws](exposed_petal.py) verify the
[six-site repair](../../../../lean/fourcolor-classical/compositional/README.md#a-four-round-strategy-on-six-sites).
Seven bits specify a word after fixing the first two names
and restricting the third to 0 or 2. Three bits specify a possible
exit. The first law classifies every proper normalized word as
either directly fillable or one of twelve requests, exclusively.
The second law proves each request starts at a crossing and every
legal return leaves a proper boundary of lower rank. Testing the
new word uses all pairwise equalities, so the test is invariant
under a joint permutation of the four colours.

Readback checks all 1,024 inputs against explicit choices of the
four petals and the swap formulas. The control claiming direct
extension for every legal word fails. Dedukti checks the join.
Both checkers accepted the same ordinary stream on two runs.
It has 198,670 instructions and 1,914,915 bytes, or 1,509,473
with Zstandard. The second median over five checks was 10.57 ms.
Lean supplies the geometric division, the actual component
exchanges and the return to a complete colouring.

### Five labels and a rim budget

Run `python3 -B branch_budget.py MICROMATH CURRICULUM DK OUTPUT`.
The [two laws](branch_budget.py) use equality flags and a short
integer sum. For the first, the five flags say which consecutive
labels agree. No two adjacent flags can both hold. The law checks
the three possible positions of the constant block containing
site zero. Lean uses the full distance-two exclusion to show
the neighbouring blocks have different labels.

For the second, give a mark two coins if private and one if
shared. A state retains the preceding two marks. Let r count
consecutive marks at the end of that state. When there is no
run of three, the coins paid in four steps satisfy

    3 × paid + 2 × r(before) ≤ 16 + 2 × r(after).

The endpoint terms cancel under composition. Four trips around
any cyclic rim can be grouped into blocks of four. Marking all
sites with pentagons as private recovers the bound of two thirds
on their number. Lean uses overlapping triples and counts the
shared pentagons separately in its
[geometric argument](../../../../lean/fourcolor-classical/compositional/README.md#a-budget-for-branching-faces).

Readback checks both laws on all 1,024 inputs. The control
omitting the block extending right from zero fails. Dedukti
checks the join. Both checkers accepted the same ordinary
stream in two runs, with 28,812 instructions, 272,416 bytes,
and 190,192 bytes with Zstandard. The second median over five
checks was 2.17 ms.

### Reusing the spacing and price laws

The [separated companions argument](../../../../lean/fourcolor-classical/compositional/README.md#when-branches-cost-nothing)
uses the same [spacing implications](#petal-transfer-and-spacing)
and [rim budget](#five-labels-and-a-rim-budget). The new step
in Lean supplies their geometric hypotheses by comparing paths
of lengths four and five. There is no new Micromath certificate
for that geometric step.

### Four positive rims

Run `python3 -B positive_rims.py MICROMATH CURRICULUM DK OUTPUT`.
The [four laws](positive_rims.py) use one bit per place on a
cyclic rim of length seven through ten. No two set bits can
be two places apart. At seven, adjacent set bits are excluded
as well. There must be more than d − 6 set bits.

The output predicate for lengths seven to nine recognizes the
exact [four profiles](../../../../lean/fourcolor-classical/compositional/README.md#four-possible-positive-rims)
under the dihedral action. Each law rules out satisfying the
hypotheses and missing the listed profiles. At ten the
hypotheses are already contradictory. The control dropping
the heptagon profile fails. Readback tests every law and the
presence of every claimed orbit on all 1,024 inputs using
canonical representatives.

Dedukti checked the join. The two checkers accepted the
identical ordinary proof twice, with 141,170 instructions,
1,338,052 bytes and 994,967 bytes with Zstandard. The median
of five checks in the second run was 7.51 ms. This measures
classification. Lean supplies the geometry and the argument
for longer rims. Repairing a positive rim is a separate step.

### One edge of an exchange

Run `python3 -B ternary_edge.py MICROMATH CURRICULUM DK OUTPUT`.
The [edge laws](ternary_edge.py) encode two endpoint colours,
two arc membership flags and the choice of half of a pairing.
Each of the three pairings has its own law. The endpoints
must differ and an arc cut must separate the two halves.
The updated endpoints still differ, retain their pair labels
and give the predicted ternary difference. Omitting the
inside endpoint test fails the control.

The decoder compares both hypotheses and failure predicate
on all 1,024 assignments per axis. Dedukti checked the join.
Both checkers accepted the same ordinary proof twice, with
105,960 instructions, 1,012,346 bytes and 754,255 bytes with
Zstandard. The median of five checks in the second run was
5.75 ms. This measures the local law. The
[whole-word invariant, scans and geometric supply](../../../../lean/fourcolor-classical/compositional/README.md#five-steps-between-companions)
are checked in Lean.

### Two middle vertices

Run `python3 -B middle_edge.py MICROMATH CURRICULUM DK OUTPUT`.
The [pentagon test](middle_edge.py) uses one bit for each
equality of consecutive labels. If two consecutive equalities
are forbidden then some pair of consecutive comparisons are
both changes. The same assertion fails on a four-cycle.
The hexagon test fixes vertex zero, chooses its two distinct
neighbours and takes one more step away from zero on each
side. Site three is adjacent to both reached sites.

Readback checks both halves of each claim on all 1,024
assignments. Dedukti checked the join. The two checkers
accepted the same proof twice, with 17,283 instructions,
163,789 bytes and 109,203 bytes with Zstandard. The median
of five checks in the second run was 1.63 ms.
[Lean](../../../../lean/fourcolor-classical/compositional/README.md#two-paths-through-adjacent-middles)
supplies the input labels, connects these observations to
geodesics and proves the colouring consequence.

### Choosing both wings

Run `python3 -B wing_choice.py MICROMATH CURRICULUM DK OUTPUT`.
The [two Boolean laws](wing_choice.py) take two four-bit masks.

* In a wing, select a colour in the first mask which leaves
  a different colour in the second. Both lists being nonempty
  and their union having at least two colours suffice.
* At the join, bit i in each mask records acceptance of the
  same ordered pair of central colours. Select the first bit
  present on both sides. The negative control allows the two
  diagonal pairs on one side and the two off-diagonal pairs
  on the other. Each projection is full but the intersection
  is empty.

Readback checks the conditions and the actual first successful
choice on all 1,024 assignments including unused inputs.
Dedukti checked the join. Two builds produced the same
35,726 instructions and 338,166 bytes, or 235,302 bytes with
Zstandard. Both checkers accepted the stream. The second
build took a median of 2.58 ms per check over five runs.
[Lean](../../../../lean/fourcolor-classical/compositional/README.md#two-wings-with-one-exterior)
proves how the masks arise on the sphere and why exchanges
reach a successful choice. The Boolean proof covers the
selection rules only.

### Counting contacts

Run `python3 -B pentagon_incidence.py MICROMATH CURRICULUM DK OUTPUT`.
The [cyclic bounds](pentagon_incidence.py) refer to edges at
a pentagon and last positions at a heptagon. If every pair of
marked pentagon edges meets, three consecutive edges are free.
If three successive positions are never all marked on the
heptagon, it has at most four marks. A prefix counter tracks
whether the number of marks so far has reached each threshold.

Readback checked both hypotheses and conclusions over all 1,024
assignments including unused positions. The control tightening
four marks to three failed as required. Dedukti checked the join.
Both runs produced 21,153 instructions and 199,552 bytes, or
132,752 bytes with Zstandard. Both checkers accepted the stream.
The second run took a median 1.91 ms per check over five checks.
[Lean](../../../../lean/fourcolor-classical/compositional/README.md#four-contacts-per-bare-pentagon)
supplies the geometric hypotheses, arbitrary-degree bound and
Euler comparison.

### Weighted incidence

Run `python3 -B weighted_incidence.py MICROMATH CURRICULUM DK OUTPUT`.
The [first rule](weighted_incidence.py) combines a run of three
free edges, payment at both internal positions of every such run,
and payment where two marked edges meet. At least three of the
five sites receive two units each. The second rule gives even
central weight when both incident edges are saturated and a
weight of one requires a neighbouring zero. Removing this last
hypothesis fails on the constant triple of ones.

Readback checked all 1,024 assignments including unused positions.
Dedukti checked the join. Both runs emitted the same 22,568
instructions, 212,804 bytes or 148,940 bytes with Zstandard.
Both checkers accepted the stream. The second run took a median
1.95 ms per check over five checks.
[Lean](../../../../lean/fourcolor-classical/compositional/README.md#why-adjacent-sevens-can-be-allowed)
supplies the geometry and sums the weights on arbitrary rims.

### Three sevens

Run `python3 -B three_sevens.py MICROMATH CURRICULUM DK OUTPUT`.
The [three linked Boolean deductions](three_sevens.py) concern
a pair of two-element selections among three sites, the allowed
bare neighbours around a hexagon and the impossibility of degree
one at every vertex of a three-vertex simple graph. Weakening
the second selection to one site gives a false target. The
readback checks both sides of each serialized implication,
and the replay includes a broken join.

Two runs yielded the same 19,893 instructions and 187,583 bytes,
or 125,359 bytes with Zstandard. Both checkers accepted the
result. The second median over five checks was 1.85 ms.
[Lean](../../../../lean/fourcolor-classical/compositional/README.md#three-sevens-anywhere)
supplies the graph interpretation, induction and colouring.

### Rim payment

Run `python3 -B rim_payment.py MICROMATH CURRICULUM DK OUTPUT`.
The [local inequality](rim_payment.py) uses pentagon flags p,q,r
and payments x,y in {0,1,2}, encoded by sums of two bits.
The premises are p+r ≤ 1, qy = 0 and x+y ≤ 2. Let C(p,q,x)
be 2−q if p is set, zero if only q is set, and x otherwise.

    3q + y + C(p,q,x) ≤ 2 + C(q,r,y)

Two consecutive applications share the middle credit literally.
The program reads back the two hypotheses and failure tests
for every one of the 1,024 assignments. Removing p+r ≤ 1 gives
a false target. Both streams reject it. A broken projection
also fails. Both checkers accepted both streams on the same
challenge `23c2fd2d29f6b3d2b16af6afa626dfc359ea2926a5feb168163bd298445b0b6b`.

| Derivation | Instructions | Bytes | Zstandard | Median of five checks |
|---|---:|---:|---:|---:|
| Separate | 44,008 | 416,719 | 187,335 | 2.93 ms |
| One proof and a checked shift | 22,181 | 209,602 | 148,109 | 1.89 ms |

Both runs agreed on the streams. Times are from the second run.
[Lean](../../../../lean/fourcolor-classical/compositional/README.md#count-a-rim-once)
supplies the graphs, sums around arbitrary rims and the Euler
argument. The comparison measures this local inequality alone.

### Two rim estimates

Run `python3 -B rim_loss.py MICROMATH CURRICULUM DK OUTPUT`.
The [first estimate](rim_loss.py) places a large neighbour at
zero and another in positions one to five on a six-cycle.
Nonconsecutive requests avoiding both positions and their
neighbours have size at most one. Omitting the second large
neighbour fails the control. The second estimate checks the
[three-position inequality](../../../../lean/fourcolor-classical/compositional/README.md#two-pentagon-neighbours)
given the forced sharing when both flanks are pentagons.

Readback checks each premise and failure bit on all 1,024
input assignments. Dedukti checked the join. Both runs produced
the same stream of 26,584 instructions and 251,007 bytes,
170,297 bytes with Zstandard. Both checkers accepted it.
The second run took a median 2.15 ms over five checks.
Lean supplies the geometric repair and cyclic summation.

### Rim margin

Run `python3 -B rim_margin.py MICROMATH CURRICULUM DK OUTPUT`.
The [three laws](rim_margin.py) check both local estimates
and the necessary equality condition, the opposite pairs on
an eight-position rim and the forced periodic marks on a
nine-position rim. The local arithmetic uses three pentagon
flags and a four-bit unused amount. Readback checks both sides
of each implication on all 1,024 inputs against direct integer
arithmetic. Dropping the shared pentagon condition fails the
control.

Dedukti checked the joins and both checkers accepted the
linked stream. Two runs produced 39,943 instructions and
377,212 bytes, or 265,199 bytes with Zstandard. The second
median over five checks was 2.90 ms. Comparing binary
thresholds instead of counting repeated copies of bits
reduced the initial 260,857 instructions. This changes
the challenge encoding. It carries no claim of shorter
proofs for a fixed challenge.

[Lean](../../../../lean/fourcolor-classical/compositional/README.md#why-four-large-vertices-suffice)
supplies the geometric hypotheses, cyclic summation and wheel
repairs.

### Rim floor

Run `python3 -B rim_floor.py MICROMATH CURRICULUM DK OUTPUT`.
The [four implications](rim_floor.py) classify low-cost rims
of lengths seven through ten. The first leaves one large
neighbour exposed. Six pairs of bits encode degree five, six
or large at the remaining sites. The other three use binary
flags and count 66, 656 and 555 windows. Readback tests both
operands against direct integer arithmetic for all 4,096
assignments to the first twelve bits and verifies independence
of the remaining eight. Omitting the double hexagon alternative
from the octagon fails the negative control.

After Dedukti checked the joins, both checkers accepted the
combined proof. Two runs produced 265,733 instructions and
2,589,268 bytes, or 1,964,937 bytes with Zstandard. The last
median over five checks was 13.90 ms. Sharing the three
threshold counts changed the encoding from a first version
with 308,861 instructions. The two versions have different
challenge bytes.

[Lean](../../../../lean/fourcolor-classical/compositional/README.md#when-two-hexagons-ask-for-help)
proves how the adjacent requests constrain one another, the
charge estimates, the exchange tests and actual reconstruction.

### Large-neighbour budget

Run `python3 -B rim_capacity.py MICROMATH CURRICULUM DK OUTPUT`.
The [two laws](rim_capacity.py) account for transfers on a
three-position link segment and detect the two possible
placements of the split fan at a seven-valent vertex. In the
first, the saved amount has four bits. Its full permitted
range in the argument is zero through ten. In the second, fix
one large neighbour and use two bits per remaining position.
The readback compares both operands with integer calculations
on 4,096 assignments and checks independence of the unused
inputs. Dropping one placement fails the negative control.

Two runs gave the same proof with 240,155 instructions,
2,333,512 bytes raw and 1,845,156 bytes with Zstandard. The
last five checks had a median of 12.50 ms. Dedukti checked
the join and both Micromath checkers accepted the stream.
These numbers concern the two implications only.
[Lean](../../../../lean/fourcolor-classical/compositional/README.md#keeping-several-neighbours)
supplies the cyclic sum, the actual exchange and reconstruction
and the application to a spherical map.

### Packing prices

Run `python3 -B rim_packing.py MICROMATH CURRICULUM DK OUTPUT`.
The [three arithmetic laws](rim_packing.py) bound the cost of a
minimum-degree vertex with its neighbours, the increase when a
neighbour disappears, and the remaining budget for the regular
spanning cases. Degree uses three bits, cost five and order four.
The degree table is constant at zero beyond degree four.
Readback compares the operands for all 4,096 assignments and
checks independence of padding. Replacing 51 by 50 fails at
degree two and cost 17.

The three proofs use 11,567, 12,081 and 32,632 instructions
before export. With their Dedukti-checked join the ordinary
stream uses 56,293 instructions, 532,646 bytes raw and
369,447 bytes with Zstandard. Two generations and a replay
with the same upstream recipe in the newer toolchain gave
identical proof bytes. Both Micromath checkers accepted the
result. The last five checks took a median 3.50 ms each.
The [Lean argument](../../../../lean/fourcolor-classical/compositional/README.md#surviving-large-vertices)
supplies the induced subgraphs, the choices of vertices,
the induction on darts and the colouring.

### Marked pentagon sides

Run `python3 -B rim_sides.py MICROMATH CURRICULUM DK OUTPUT`.
The [five Boolean inputs](rim_sides.py) mark the sides of
a pentagon. When marked sides are disjoint, there are at
most two marks and the sum of the half-incidence costs is
at least eight. An endpoint of a mark costs one. An unmarked
position between two pairs costs four. Other positions cost
two. Readback checks both operands on all 32 patterns and
independence from padding. Strengthening eight to nine fails.

The cost and matching proofs use 26,616 and 8,002 instructions
before export. With the Dedukti join the checked stream uses
34,629 instructions, 327,609 bytes raw and 232,251 bytes with
Zstandard. Two generations using the same recipe in the two
toolchains gave identical bytes. Both Micromath checkers
accepted the result. Median check time was 2.55 ms over
five runs in the newer environment. The
[Lean proof](../../../../lean/fourcolor-classical/compositional/README.md#why-a-bare-pentagon-costs-four)
supplies the geometry and the summation over the map.

### Two colour lists

Run `python3 -B tandem_join.py MICROMATH CURRICULUM DK OUTPUT`.
The [join proof](tandem_join.py) takes two sets of four possible
colours at opposite ends of one edge. They admit distinct
representatives exactly when both are nonempty and their union
contains at least two colours. Both sets refer to one fixed
choice at the centre. Independent readback tests each operand
on all 256 pairs of sets, including independence from padding.
Dropping the union condition fails for equal singleton sets.

The two implications use 12,359 and 14,172 instructions before
export. The Dedukti join yields 26,542 instructions, 250,029
bytes raw and 162,952 bytes with Zstandard. Two generations
gave identical bytes. Both checkers accepted the proof. Median
check time over five runs was 2.04 ms in the newer environment.
[Lean](../../../../lean/fourcolor-classical/compositional/README.md#bare-pentagons-form-disjoint-pairs)
derives the sets from the seven interior vertices and proves
the separate exterior exchange and reconstruction steps.

### One middle colour

Run `python3 -B capped_path.py MICROMATH CURRICULUM DK OUTPUT`.
The [path proof](capped_path.py) takes the lists of colours
still permitted at c,d,e after exterior constraints. Project
the two ends onto their permitted choices for d. The
intersection with the list at d is nonempty exactly when a
complete assignment exists. Separate successes on the two
edges can use incompatible choices at d. That false variant
is rejected. Readback tests both operands on all 4,096 list
triples, including independence from padding.

The two proofs use 34,875 and 25,081 instructions before
export. The Dedukti join yields 59,967 instructions, 567,178
bytes raw and 403,150 bytes with Zstandard. Two generations
gave identical bytes. Both checkers accepted the result.
Median check time over five runs was 3.64 ms in the newer
environment. [Lean](../../../../lean/fourcolor-classical/compositional/README.md#why-the-last-shared-pair-disappears)
supplies the geometry and verifies the ten-site exterior
exchanges and the count.

### Spacing contacts

Run `python3 -B stair_cost.py MICROMATH CURRICULUM DK OUTPUT`.
The [two counts](stair_cost.py) use single positions and
pairs of consecutive positions. A cover of five positions
needs at least three contacts. On seven positions disallow
overlaps and a singleton immediately after any contact.
At most three contacts fit. Omitting that last restriction
admits four. Readback checks both operands on all 16,384
assignments of the longest row and checks padding independence.

The two proofs use 15,588 and 40,294 instructions before
export. The Dedukti join yields 55,893 instructions, 531,160
bytes raw and 390,249 bytes with Zstandard. Two generations
gave identical bytes. Both checkers accepted the result.
Median check time over five runs was 3.44 ms in the newer
environment. [Lean](../../../../lean/fourcolor-classical/compositional/README.md#why-twelve-pentagons-need-direct-contact)
justifies the excluded pattern using a four-triangle strip
and proves the general count at arbitrary degree.

### Hexagons beside pentagons

Run `python3 -B flank_rate.py MICROMATH CURRICULUM DK OUTPUT`.
The [flank tests](flank_rate.py) mark the last neighbour as large
and encode each remaining degree as five, six, or at least seven.
At degree seven a total below forty forces one of the strings
655655, 556556, 556655, 556555, or 555655. At degree eight the
total is always at least forty. Dropping the first string breaks
the test. Readback checks both operands against direct arithmetic
on all 16,384 assignments of the longer input, including redundant
encodings, and verifies independence of the padding bits.

The two proofs use 86,159 and 113,579 instructions before export.
The Dedukti join yields 199,749 instructions, 1,923,566 bytes raw,
and 1,519,122 bytes with Zstandard. Two generations gave identical
proof bytes. Both checkers accepted the result. Median checking
time over five runs was 10.32 ms. The geometric reason for the
payments and the colouring argument are in
[Lean](../../../../lean/fourcolor-classical/compositional/README.md#why-one-pair-of-links-suffices-with-six-large-vertices).

### Signed edge receipts

Run `python3 -B edge_receipts.py MICROMATH CURRICULUM DK OUTPUT`.
The [four laws](edge_receipts.py) verify the local arithmetic
of the [six-large-vertex argument](../../../../lean/fourcolor-classical/compositional/README.md#why-all-six-large-vertices-cannot-tie).
Three check the balance at a pentagon with one large neighbour,
at other pentagons and at hexagons. The fourth checks a triple of
successive positions at a large vertex, including what equality
forces. Readback recomputes both operands directly from the
signed receipt rule for all 4,096 assignments of the longest
input and checks padding independence. Omitting the exclusion
of three consecutive pentagons breaks the first law.

The individual proofs use 126,980, 87,331, 330,968 and 55,908
instructions before export. The Dedukti join gives 601,202
instructions, 6,401,444 raw bytes and 4,572,342 bytes with
Zstandard. Two generations gave identical proof bytes and both
checkers accepted them. Median time over five checks was 33.39 ms
in the newer environment. The geometric supply of the exclusions,
the exchanges, global cancellation and dart induction are in Lean.

### Weighted rim tests

Run `python3 -B rim_quote.py MICROMATH CURRICULUM DK OUTPUT`.
The [two laws](rim_quote.py) test when a sum of local three-site
prices falls below 215. At a seven one position is large and
contributes 50. At an eight no position is large. The proof
builds the threshold from the individual prices. Readback uses
the earlier signed receipts and compares both operands for
every bit assignment, including the unused bits. Dropping the
new bend repairs breaks the seven-position law.

The separate proofs use 69,780 and 310,953 instructions before
export. The Dedukti join yields 380,744 instructions, 3,969,716
raw bytes and 2,937,835 bytes with Zstandard. Two generations
gave identical proof bytes, accepted by both checkers. Median
time was 21.83 ms over five checks with the newer environment.
[Lean](../../../../lean/fourcolor-classical/compositional/README.md#how-to-pay-for-a-bare-pentagon)
supplies the geometry and verifies the exchanges, the refund at
hexagons and the global inequality.

### Two moving positions

Run `python3 -B moving_slot.py MICROMATH CURRICULUM DK OUTPUT`.
The [generator](moving_slot.py) takes an arbitrary sixteen-bit
relation S on two four-colour choices and two exterior colours t,s.
A joint restoration needs S(i,j), i different from j, i different
from t and j different from s. Eliminate j and then i by trying
the three nonzero palette differences at each step. The two
implications prove this gives exactly the joint test.

Readback checks both operands on all 1,048,576 assignments.
For example, with exterior (0,1) and S containing just (0,2)
and (2,1), the left side alone accepts 2 and the right side alone
accepts 2. Neither pair is usable. This also supplies a failing
control for the projected test.

The two modules cost 45,766 and 39,627 instructions before export.
The linked proof has 85,404 instructions, 808,875 raw bytes and
595,211 bytes with Zstandard. Two generations gave identical proof
bytes, accepted by both checkers. Five checks gave a median 5.01 ms
in the newer environment. This is a finite identity for an arbitrary
relation. [Lean](../../../../lean/fourcolor-classical/compositional/README.md#how-to-move-a-boundary-before-repairing-it)
supplies an actual single moving position and proves the full
exterior reconstruction and pair application.

### When a restoration survives shortening

Run `python3 -B rim_shortening.py MICROMATH CURRICULUM DK OUTPUT`.
The [two laws](rim_shortening.py) use four sets of colours. F and G
are forbidden before and after the change. P and Q allow a restored
colour to pass the continuation. If G is contained in F and P is
contained in Q, a colour in P outside F is still in Q outside G.
Conversely, if G contains a colour outside F, take both continuations
to be the difference G minus F. The old test succeeds and the new
one fails. Thus containment of forbidden sets is exact for transfer
under every relaxation of the continuation.

Readback checks both operands for all 65,536 quadruples of sets,
including all settings of the four unused bits. The failing control
changes a flank so that the only usable colour is lost.
[Lean](../../../../lean/fourcolor-classical/compositional/README.md#why-one-calculation-covers-both-orientations-and-shorter-rims)
proves that the two incident edges stay fixed in the wheel application.

The two modules cost 10,149 and 11,965 instructions before export.
The linked proof has 22,125 instructions, 209,215 raw bytes and
139,169 bytes with Zstandard. Two generations gave identical proof
bytes, accepted by both checkers. Five checks gave a median 1.77 ms
in the newer environment.

### Four tight link tests

Run `python3 -B tight_link.py MICROMATH CURRICULUM DK OUTPUT`.
The [four implications](tight_link.py) classify low costs on a
seven with an exposed large neighbour, an eight with and without
one and an isolated nine. Two bits per free position on the seven
encode 5, 6 or large. A set pentagon bit overrides the other bit.
The exposed position costs 50. A pentagon two steps from another
pentagon on the seven pays the shared rate. That last rule depends
on a [geometric reduction in Lean](../../../../lean/fourcolor-classical/compositional/README.md#why-eight-large-vertices-suffice).

The challenge states that a cost at most 225 implies one of
the specified patterns. It includes the lower bound of 225 on
the exceptional seven. Readback checks both operands from cyclic
neighbour counts on all 4,096 settings of the first twelve bits
and verifies repetition over the unused bits. Omitting the
exceptional link breaks the seven-position implication.

The component proofs use 286,301, 136,719, 348,309 and 345,128
instructions before export. The Dedukti join gives 1,116,472
instructions, 14,968,578 raw bytes and 7,892,771 Zstandard bytes.
Two runs gave the same proof bytes. The median of five checks
was 69.62 ms with the staged lowerer. Both checkers accepted the
combined proof. Link geometry, the exchanges and induction are
in Lean. These figures measure just the four finite implications.

### Matching incidences at pentagon branches

Run `python3 -B branch_links.py MICROMATH CURRICULUM DK OUTPUT`
and repeat with a fresh output directory and `--addition` to
compare two encodings. The [construction](branch_links.py) uses
three cyclic links, their mirrors and multiplicities 1, 2 and 2.
The two directed implications compare the counts of each ordered
four-degree observation at the sending and receiving ends. A
third implication identifies the possible pentagon branch up to
rotation.

The direct version adds one indicator at a time in two six-bit
counters. The shorter one numbers occurrences of each observation
starting at zero. There are more than k occurrences exactly when
one has number k. It forms the disjunction over the original
positions and the appropriate rank at each position. The
external builder computes these ranks. Readback decodes the
emitted expressions and checks both operands on all 1,024
inputs against counts obtained directly from the links. A
missing incoming occurrence breaks the control.

| Encoding | Joined instructions | Bytes | Zstandard bytes | Median of five |
|---|---:|---:|---:|---:|
| Counters | 1,099,790 | 13,603,998 | 8,078,400 | 67.42 ms |
| Occurrence ranks | 41,854 | 395,571 | 273,077 | 2.91 ms |

Both checkers accepted both streams. Repetition gave identical
proof bytes within each encoding. The 96.2% instruction saving
compares equivalent Boolean observations with different
challenge syntax. It includes a change in how the count is
represented. [Lean](../../../../lean/fourcolor-classical/compositional/README.md#why-a-pentagon-branch-needs-a-leaf)
also proves the integer charge obstruction, the geometric move
and the native consequences for arbitrary pentagon clusters.
Those results are outside this size comparison.

### Contacts between two tight links

Run `python3 -B gap_reading.py MICROMATH CURRICULUM DK OUTPUT`.
The [two laws](gap_reading.py) read seven positions with one bit
per position, plus a three-bit contact index. A one denotes a
large neighbour and a zero a pentagon. The premise requires
exactly two large neighbours at cyclic distance three, including
the contact. The unused index seven makes the premise false.

One law puts the other large neighbour last, leaving the contact
at position two or three, counting from zero. The other shows
that both positions at distance two from the contact are
pentagonal. Readback checks both operands on all 1,024 inputs.
Restricting to one orientation fails the control.

The joined proof has 94,894 instructions, 898,589 bytes and
675,584 Zstandard bytes. Both checkers accepted it. The median
of five checks was 5.36 ms. A second lowering produced identical
bytes. [Lean](../../../../lean/fourcolor-classical/compositional/README.md#why-tight-links-cannot-touch)
proves that the two readings fit the actual adjacent links
and checks the exchanges on the ten-position boundary.

### Weight at a selected vertex

Run `python3 -B independent_load.py MICROMATH CURRICULUM DK OUTPUT`.
The [three laws](independent_load.py) fix the number of private
neighbours at zero, one or two. Seven bits give the selected
weight u and three give the large neighbour count d. The
premise imposes the link bounds and p ≤ d ≤ 4. The conclusion
requires u ≤ 75 and p ≤ d ≤ 4 and tests the resulting charge
against 375, with three units reserved when u = 75.

Readback evaluates both operands for all 1,024 inputs to each
law using the integer formula. Reserving four units fails at
u = 75, d = 2, p = 1. Both checkers accepted the joined proof
of 41,157 instructions, 389,369 bytes and 260,392 Zstandard
bytes. The median of five checks was 2.79 ms. The two lowerings
produced identical bytes. [Lean](../../../../lean/fourcolor-classical/compositional/README.md#four-independent-large-vertices)
supplies the graph, counts the shared neighbours and carries the
independence condition through induction.

### Two separated positions

Run `python3 -B moving_slot.py MICROMATH CURRICULUM DK OUTPUT --apart`.
Use the same sixteen-bit relation S and two exterior colours as in
[the adjacent case](#two-moving-positions). The separated positions
have no connecting edge, so any constraint between them comes
from S. The operation must allow the diagonal. For instance, both
replacement vertices may have colour 0, with S allowing only (1,1).

The [generator](moving_slot.py) proves both directions between
sequential elimination and a joint witness. Both operands were
checked on all 1,048,576 assignments. The projected test still
fails on the two-row control. The linked proof used 89,894
instructions, 850,873 bytes and 616,844 Zstandard bytes. Both
checkers accepted the proof. The median of five checks was
5.24 ms. Both lowerings produced identical bytes. Replaying the
adjacent case reproduced its previous proof byte for byte.

This identity concerns restoration for a fixed exterior relation.
[Lean](../../../../lean/fourcolor-classical/compositional/README.md#five-connected-pentagons)
proves that the two sites can be moved in the actual graph. It
also permits whole-component exchanges between restorations.

### Votes at the ends of runs

Run `python3 -B end_weight.py MICROMATH CURRICULUM DK OUTPUT`.
The [generator](end_weight.py) uses five pentagon flags and
five activity flags. It checks that twice the loss is at most
three plus the bill to neighbours. The hypothesis allows up
to one marked position, a consecutive pair, or at least one
marked position that is a leaf. Removing this restriction fails
at positions 0 and 2, both active. The second law bounds the
votes at a seven-cycle by four if no three consecutive positions
all vote.

The operand checks cover all 1,024 assignments. The two
lowerings produced the same linked proof. Both checkers
accepted it at 57,796 instructions, 546,569 bytes and 403,215
Zstandard bytes. Median check time over five replays was 3.5 ms.
[Lean](../../../../lean/fourcolor-classical/compositional/README.md#eight-pentagon-clusters)
proves the hypotheses from geometry, prevents duplicate charges,
and proves the count for arbitrary degrees.

### Prices on a cyclic rim

Run `python3 -B centre_price.py MICROMATH CURRICULUM DK OUTPUT`.
The [generator](centre_price.py) checks the three-position bill
inequality at the least permitted price, and proves that equality
requires identical flank flags and at least one mark among the
three sites. It reads back both operands for all 1,024 assignments
of three flags and seven binary digits of the bill. Without the
two-flank ceiling, a marked centre with two marked flanks and a
bill of 51 breaks the inequality.

Both lowerings emitted the same proof at 70,856 instructions,
670,763 bytes and 478,962 Zstandard bytes. Both checkers accepted
it. The median of five checks was 4.1 ms in the migrated environment.
[Lean](../../../../lean/fourcolor-classical/compositional/README.md#one-centre-and-three-exceptions)
proves that the hypotheses hold and that the flank terms cancel
for every rim length.

### Three transfer rates

Run `python3 -B region_price.py MICROMATH CURRICULUM DK OUTPUT`.
The [generator](region_price.py) checks the pentagonal, hexagonal
and strict large-centre inequalities described in the
[proof guide](../../../../lean/fourcolor-classical/compositional/README.md#two-centres).
The input is three marks and seven bits for the bill. Readback
compares both operands for all 1,024 assignments per inequality.
A bill of 50 with all three marks set breaks the strict inequality
when the two-flank cap of 49 is removed.

Both lowerings produced the same linked stream. Both checkers
accepted it at 98,818 instructions, 935,233 bytes and 684,771
Zstandard bytes. Five checks gave a median of 5.53 ms with the
migrated lowerer. Lean proves the geometric price bounds, the
strict global alternative, the cut maps and the induction.

### Trimming repeated rows

Run `python3 -B trim_cover.py MICROMATH CURRICULUM DK OUTPUT`.
The [generator](trim_cover.py) uses the first five bits to identify
copies of a single neighbourhood. The other five say which rows
cover a given marked vertex. If all copies agree there, retaining
only the first n copies preserves any coverage of at least n.
This holds simultaneously at every vertex since the deletion rule
only reads the first five bits. The three tests use n = 1, 2, 3.

Readback checks the two operands for all 1,024 inputs per test.
Without agreement, rows 1–3 could bear the same label while only
2 and 3 supply hits. Keeping just the first two would lose a hit.
Both lowerings gave the same linked stream. Both checkers accepted
64,998 instructions, 615,078 bytes or 438,268 Zstandard bytes.
The median of five checks with the migrated lowerer was 3.93 ms.
[Lean](../../../../lean/fourcolor-classical/compositional/README.md#overlapping-covers)
proves that one can trim arbitrary covers, then handles the signed
weights, the induction and the colouring.

### Capacity at a heptagon

Run `python3 -B wing_allocation.py MICROMATH CURRICULUM DK OUTPUT`.
The [three linked laws](wing_allocation.py) use a cyclic word of
seven bits, with 1 marking pentagons. The three unused input bits
are free. Five or more marks without four consecutive marks leave
exactly two gaps, at cyclic distance three. At most two positions
are middles of 01010. If two exist, exactly three positions are
marked. Checking only the inner 101 would allow three middles in
1010101. This is the false-target control.

Both operands of each law were checked on all 1,024 inputs.
The two lowerings produced identical proofs with 68,462
instructions, 648,236 bytes or 463,705 Zstandard bytes. Both
checkers accepted the stream. Median time over five checks with
the migrated lowerer was 4.01 ms. [Lean](../../../../lean/fourcolor-classical/compositional/README.md#opposite-wings)
proves that actual requests have this five-place pattern and
uses the resulting capacity in Hall's theorem.

### Net votes

Run `python3 -B wing_budget.py MICROMATH CURRICULUM DK OUTPUT`.
The [generator](wing_budget.py) marks pentagons around a heptagon.
V counts the marked positions other than centres of 111. A counts
centres of 01010 and S counts the remaining centres of 101. The
three linked proofs establish V ≤ 4, A ≤ 2 when V < 4, and A < S
when V ≥ 4. Together they imply 3V + A ≤ 11 + S by arithmetic.
The readback evaluates both operands of each law on all 1,024
inputs, including the three free bits. Counting all 101 centres
as possible arrivals fails on 1010101.

Both lowerings produced the same accepted proof of 84,284
instructions, 797,945 bytes or 593,945 Zstandard bytes. Median
check time over five checks with the migrated lowerer was 5.10 ms.
[Lean](../../../../lean/fourcolor-classical/compositional/README.md#directed-requests)
proves that actual arrivals are bounded by A and actual departures
are at least S. Lean also handles the two distinct exchange
repairs, their geometric hypotheses and the global sum.

### Cyclic fees

Run `python3 -B cyclic_fee.py MICROMATH CURRICULUM DK OUTPUT`.
The [circuits](cyclic_fee.py) add fees in binary on the rims
of a pentagon, a hexagon, a heptagon with a large neighbour,
octagons with one or zero large neighbours and an isolated
nonagon. Three more
tests bound the load per selected vertex with zero, one or
two private neighbours respectively. On low rims the exclusions imply the charge bound.
On high rims exceeding the bound implies one of the explicit
repair patterns. The high tests at eight and nine go directly
to the repair alternatives where Lean factors through a
previous rim estimate.

Readback checks the two serialized operands of each law against
integer calculations on all 4,096 settings of the used bits,
including the effect of every padding assignment. Removing
the extra hexagon exclusions or the five-site repairs fails,
as does reducing 522 to 521 in the two-private case. Dedukti
checked the join.
Both lowerings gave the same proof accepted by both checkers,
3,030,161 instructions, 40,958,715 bytes or 22,570,889 Zstandard
bytes. The median of five checks with the migrated lowerer was
193.93 ms. The earlier six-test stream used 2,415,764
instructions. Both the fee and the claims changed here. The [Lean argument](../../../../lean/fourcolor-classical/compositional/README.md#five-independent-large-vertices)
supplies the geometric restrictions, arbitrary-degree bound,
actual repairs, global conservation, selection and induction.

### Marked flanks

Run `python3 -B mixed_cover.py MICROMATH CURRICULUM DK OUTPUT`.
The [two circuits](mixed_cover.py) bound the bill at a large
rim site between large neighbours. They walk around the site
itself, with the original centre at position zero and the two
flanks at positions plus and minus one. The centre is arbitrary.
The bounds are 155 at degree seven without four consecutive
pentagons, and 240 at degree eight. Readback checks both operands
against integer sums on 8,192 bit patterns and all padding choices.
Lowering either bound by one fails. So does dropping the pentagon
restriction at seven or allowing a flank to be five at eight.

Dedukti checked the join. Both lowerings produced the same
454,919 instructions, 4,769,948 bytes or 3,540,142 Zstandard bytes.
Both checkers accepted the proof. The migrated run took a median
25.59 ms per check over five checks. [Lean](../../../../lean/fourcolor-classical/compositional/README.md#mixed-neighbourhood-covers)
supplies the two flanks in the rotation, the remaining degrees,
the signed sum over overlapping sets and colouring by descent.

### Reserved rim space

Run `python3 -B reserved_space.py MICROMATH CURRICULUM DK OUTPUT`.
The [three implications](reserved_space.py) prove that at most
one claim uses a given slot, and that a mark leaves room for at
most one direct pentagon at degree eight and two at degree nine.
Readback checks both operands on all 1,024 binary inputs. Each
bound is attained. Relaxing the third mark's clearance, permitting
an adjacent pair at eight or releasing the last reserved position
at nine breaks the corresponding bound.

Dedukti checked the join. The two lowerings gave identical streams
of 31,625 instructions, 299,315 bytes or 178,100 Zstandard bytes.
Both checkers accepted them. The migrated run took a median of
2.52 ms over five checks. [Lean](../../../../lean/fourcolor-classical/compositional/README.md#disjoint-large-stars)
derives the spacing rules from the actual repairs, sums over an
arbitrary rim and proves the spherical colouring result.

### Overlapping rims

Run `python3 -B overlap_count.py MICROMATH CURRICULUM DK OUTPUT`.
The [three implications](overlap_count.py) concern one slot of a
rim with two kinds of claims, the four cyclic distances between
a pair of marked positions on an octagon and the arithmetic of
the Euler shortfall.

For the third implication take A to be the number of neighbours
other than pentagons, B the number of shared pentagons and C the
space remaining after reserving one slot per unshared pentagon
and two per arriving bare pentagon. Encode A in four bits,
saturating at eight or above, and keep only the nonzero flags
of B and C. These substitutions give a lower bound on 5A+2B+C.
At A=7 require at least one flag. The implication bounds
36−5A−2B−C by six times the clipped score. [Lean](../../../../lean/fourcolor-classical/compositional/README.md#overlapping-rims)
proves the exact unbounded arithmetic, including the parity premise,
and supplies the geometry.

Both operands were read back on all 1,024 binary inputs per law.
Omitting the private-slot condition, the opposite distance or the
parity premise invalidates the corresponding conclusion. Each
bound is attained. Dedukti checked the join. The two lowerings
produced identical streams of 40,485 instructions, 381,541 bytes
or 266,659 bytes with Zstandard. Both checkers accepted the stream.
Median check time over five runs on the migrated build was 2.75 ms.

### Sharing a rim

Run `python3 -B hook_spacing.py MICROMATH CURRICULUM DK OUTPUT`.
The [three implications](hook_spacing.py) bound the claims on one
position of a large rim and count the remaining direct claims on
rims of lengths nine and ten. In the first law the two direct
positions are two apart, the two possible last visits are successive
and a visit excludes both direct claims. In the short cases the first
five positions are clear. A pair at distance two on the remaining
arc cannot both be direct claims.

Both operands were read back on all 1,024 binary inputs per law.
Allowing a visit to coincide with a direct claim or dropping the
distance-two exclusion breaks the corresponding conclusion. Each
bound is sharp. Dedukti checked the join. The two lowerings gave
the same 29,560 instructions and 278,988 bytes, or 155,893 bytes
with Zstandard. Both checkers accepted the stream. Median time on
the migrated build was 2.18 ms over five checks.
[Lean](../../../../lean/fourcolor-classical/compositional/README.md#sharing-a-rim)
supplies the clear positions, proves the unbounded sum and
reconstructs the colouring.

### Paying for shared hexagons

Run `python3 -B rim_credit.py MICROMATH CURRICULUM DK OUTPUT`.
The [window test](rim_credit.py) charges a pentagon immediately
after a large vertex on the outgoing side of one window and on
the incoming side of the next. A second test assigns each private
pentagon to an available hexagon. These are local implications.
[Lean](../../../../lean/fourcolor-classical/compositional/README.md#paying-for-shared-hexagons)
proves their geometric premises, cancels payments around arbitrary
cycles and reconstructs the complete colouring.

Both operands were read back on all 1,024 binary inputs per law.
Dropping the double-claim restriction or allowing a private pentagon
between two pentagons breaks the corresponding bound. Both bounds
are tight. Dedukti checked the join. The two lowerings gave the
same proof with 25,235 instructions and 237,755 bytes, or 168,069
bytes with Zstandard. Both checkers accepted it. The median of
five checks on the migrated build was 1.96 ms.

### Trimming triples

Run `python3 -B trim_triples.py MICROMATH CURRICULUM DK OUTPUT`.
The [first law](trim_triples.py) considers five consecutive rim
positions. A triple takes a unit at its middle and one at its
first end if shared, or its other end otherwise. No position can
pay twice or pay while private. The second law checks that omitting
the first site of each triple eliminates distance-two pairs and
accounts for exactly two units per dropped site. These are units
of the count F+U, each worth three units of the geometric bill.

Both operands were read back on all 1,024 binary inputs per law.
Allowing both ends to be private breaks the first bound. Dropping
the selection rule breaks the second. Dedukti checked the join.
Both lowerings produced the same 25,837 instructions and 244,554
bytes, or 157,367 bytes with Zstandard. Both checkers accepted the
proof. The migrated median was 1.98 ms over five checks.
[Lean](../../../../lean/fourcolor-classical/compositional/README.md#trimming-triples)
supplies the geometric hypotheses, cyclic sum and colouring proof.

### Ends of runs

Run `python3 -B run_ends.py MICROMATH CURRICULUM DK OUTPUT`.
The [three laws](run_ends.py) check the shift from a middle to
a first position, the bound of two events on a three-position
window, and the common flank on a five-cycle. The last law
requires two large positions with pentagons on both sides.
They force at least three pentagons and exactly one common flank.

All 1,024 binary inputs per law were decoded from the challenge
and compared with the two intended operands. Removing the triple
condition, permitting three ends, or dropping the two large positions
invalidates the respective implications. Dedukti checked their join.
Both lowerings produced the same 41,395 instructions and 391,821
bytes, or 266,694 bytes with Zstandard. Both checkers accepted the
proof. The migrated median was 2.69 ms over five checks.
[Lean](../../../../lean/fourcolor-classical/compositional/README.md#counting-the-ends-of-runs)
proves the hypotheses from geometry and the global counting theorem.

### Disjoint rim pairs

Run `python3 -B pair_claims.py MICROMATH CURRICULUM DK OUTPUT`.
The [three implications](pair_claims.py) bound incident paired
edges together with a private claim, account for a dropped first
position using one of two edges, and reserve two slots per mark.
Each uses four of the ten input bits. Readback compares both
operands over all 1,024 assignments including the unused bits.
Removing disjointness, dropping the triple condition, or allowing
successive marks invalidates the corresponding implication.
Each limit is tight.

Dedukti checked the join. The two lowerings gave identical proofs,
21,209 instructions, 200,759 bytes or 129,399 with Zstandard.
Both checkers accepted the proof. The migrated median over five
checks was 1.78 ms. [Lean](../../../../lean/fourcolor-classical/compositional/README.md#pairing-shared-pentagons)
supplies the geometry and proves the full cyclic bounds.

### Sharing fifteen units

Run `python3 -B leaf_payment.py MICROMATH CURRICULUM DK OUTPUT`.
The [heptagon law](leaf_payment.py) takes seven pairs of bits for
pentagon status and isolation. The second bit matters only at a
pentagon. The first claim bounds the sum by 30 when four consecutive
pentagons are forbidden. The second gives the two ends of a transfer
*separate* readings of a facing vertex. Agreement and a permitted
return direction suffice to recover at least 15. Dropping agreement
fails. Readback compares both operands of each implication over
all 16,384 settings of the first fourteen bits and every padding.

Dedukti checked the join. The two lowerings gave identical proofs,
387,760 instructions, 4,206,000 bytes or 3,023,887 with Zstandard.
Both checkers accepted the stream and rejected the change from 30
to 29. The migrated median over five checks was 22.35 ms.
[Lean](../../../../lean/fourcolor-classical/compositional/README.md#thirty-units-per-heptagon)
supplies the witnesses, the geometric agreement and the global sum.

### Three pentagons

Run `python3 -B three_fives.py MICROMATH CURRICULUM DK OUTPUT`.
The [support law](three_fives.py) uses one bit for each of the
17 proper nonfilling rims modulo colour renaming. A nonempty
support must answer every change of colour pair by a compatible
second change. For the selected interval it must admit **all**
three exchanges, switching either pair or both. The two conclusions
force every member of the six-site language and exclude every
other member of the input domain. Fourteen patterns survive,
giving 27 words when only the first and last names are fixed.

Readback separately tries all interior lists, scans clockwise
intervals using transpositions and checks every closure condition
and both conclusions on all bit assignments including padding.
Dropping closure admits a counterexample. Both stock and independent
checkers accepted the joined stream and rejected the altered goal.
The two checked lowerings produced identical proofs with 31,897
instructions, 299,402 bytes and 217,307 bytes under zstd level 3.
Five stock checks gave median times of 2.27 and 2.42 ms. These
are measurements of the two finite implications. The [geometric
application and hand proof](../../../../lean/fourcolor-classical/compositional/README.md#six-sites-around-three-pentagons)
explain the role of actual components and why six distinct contact
edges become necessary.

### Stripe returns

Run `python3 -B stripe_returns.py MICROMATH CURRICULUM DK OUTPUT`.
The [incidence proof](stripe_returns.py) checks six appearances
per vertex and two per edge in the twelve graphs of the
[three-switch argument](../../../../lean/fourcolor-classical/compositional/README.md#a-fill-or-a-new-stripe-in-three-switches).
Orient a proper edge so its second colour is nonzero. Its first
endpoint has one two-bit component label per switch order. Its
second needs at most one label. If the ends are 0 and the switched
colour they must use the same label for that order.

The readback changes the endpoint colours directly on all 1,024
inputs and compares each hypothesis and failure condition.
Omitting the label range or the agreement constraint breaks
the respective count. Dedukti checked the join. Both checkers
accepted the joined proof and rejected the altered goal. Both
lowerings emitted the same 108,566 instructions, 1,031,008 bytes
raw or 797,374 bytes with zstd level 3. Five stock replays gave
median times of 6.22 and 6.03 ms. Lean proves the connectivity,
size inequality, whole-component moves and restoration.

### Shared binary choices

Run `python3 -B shared_bit.py MICROMATH CURRICULUM DK OUTPUT`.
The [two laws](shared_bit.py) address distinct parts of
[coordinated switching](../../../../lean/fourcolor-classical/compositional/README.md#paths-and-barriers-for-shared-switches).
On a proper edge, allowing a nonzero translation at each end
preserves properness and the edges of that difference if the
bits agree on every edge of that difference. For two arbitrary
binary relations with one common bit, require both outer choices
to have support and forbid contradictory demands on the bit.
Choose zero if both relations permit it, otherwise one. Both
relations then hold for this very same value.

Readback checks the guards and conclusions on 1,024 inputs.
Dropping the common-component rule or testing the two supports
alone fails. Dedukti checks the join. Stock and independent
checkers accept the proof and reject the false target. Both
lowerings emitted byte-identical streams of 26,021 instructions,
246,900 raw bytes or 170,820 with zstd level 3. Median stock
check times over five runs were 2.03 and 2.09 ms. The arbitrary
graph argument and the geometric application are in Lean.

### Prescribing a second coordinate

Run `python3 -B batch_coordinates.py MICROMATH CURRICULUM DK OUTPUT`.
The [coordinate rules](batch_coordinates.py) use distinct nonzero
differences d and e. On each end of an edge, add d exactly when
the e-bit differs from the requested value. This keeps the d-bit,
realizes the new e-bit and leaves a proper edge precisely if
one of those two bits separates the ends. Repeating the operation
with a new request has the same result as making only that request.

Readback checks both guards and failures over all 1,024 inputs.
Allowing equal directions fails each control. Dedukti checks the join.
Stock and independent checkers accept the linked proof and reject
the false target. The two lowerings gave identical streams of 144,707
instructions, 1,396,288 bytes or 1,072,576 with zstd level 3. Median
stock times over five checks were 7.82 and 7.75 ms.
[Lean](../../../../lean/fourcolor-classical/compositional/README.md#a-distance-law-for-component-switches)
proves that the changed vertices are whole components, the exact
round count, the odd-walk criterion and the application on spheres.

### Diameter switches

Run `python3 -B diameter.py MICROMATH CURRICULUM DK OUTPUT`.
The [two laws](diameter.py) use four bits for a directed row
and six for membership of the switched component on the rim.
There are six rows and their reverses. From an intermediate word,
separating the two runs of the complementary pair gives a word
outside the required language. On every row, switching the
indicated run while missing its opposite gives the next word.

Readback checks both statements on all 1,024 inputs and detects
the missing guards. Dedukti checks composition. Both checkers accept
the linked proof and reject the false target. Two lowerings gave
identical streams of 94,172 instructions, 891,472 bytes or 672,178
bytes with zstd level 3. Median stock checks took 5.80 and 5.34 ms.
[Lean](../../../../lean/fourcolor-classical/compositional/README.md#reversible-diameter-switches)
proves that the disk supplies the separation, that the six
steps invert on whole fields and that a pair of linked diameters
can be reached using linearly many switches in a trapped class.

### Two rounds and seven terminal pairs

Run `python3 -B bond_arcs.py MICROMATH CURRICULUM DK OUTPUT`.
The [circuit](bond_arcs.py) takes four free bits describing
the intermediate rim after the first round and six bits for
the second mask. For a proper result, a fill requires a split
in the row table. Conversely a split with the mask confined
to one colour pair suffices. The circuit tries the 24 ordered
choices of distinct colours on the missing triangle. Readback
uses the unions of the three allowed lists instead.

Both implications and their controls were checked across all
1,024 assignments. Dedukti checked composition. Both checkers
accepted the proof and rejected the false target. Two lowerings
produced identical streams of 142,159 instructions, 1,355,288
bytes or 1,051,837 bytes with zstd level 3. Median stock checks
took 7.57 and 7.87 ms.
[Lean](../../../../lean/fourcolor-classical/compositional/README.md#one-connected-cut-for-two-rounds)
proves that a connected cut is enough, establishes its geometry
and reconstructs complete fields. Micromath checks the rim law.

### Binary interfaces

Run `python3 -B contour.py MICROMATH CURRICULUM DK OUTPUT`.
The [triangle rule](contour.py) starts with three colours as
pairs of bits, one requested change per edge and one initial
phase. An edge within a region has zero change. The two edges
between regions agree. Propagating the phase from the initial
vertex realizes all three changes and preserves proper colouring.
The second rule takes two edges across the same two regions.
After meeting one request, the other is met exactly when their
required phase differences agree.

Dedukti checked the join. Truth-table readback tested each
guard and failure formula on all 1,024 inputs and detected both
missing hypotheses. The stock and independent checkers accepted
the linked stream and rejected the false target. Two lowerings
produced identical streams of 66,776 instructions, 637,388 bytes
or 463,482 bytes with zstd level 3. Median stock checks took
4.02 and 3.91 ms. [Lean](../../../../lean/fourcolor-classical/compositional/README.md#independent-interfaces)
proves that these local conditions suffice on the entire exterior.

### Handoff at three spokes

`shared_target.py` proves two Boolean rules. In the first the last
direction is 01 and the first is 10 or 11. The middle colour at a
vertex is specified by the two retained bits. On a retained edge it
fails to be proper exactly when the starting difference equals the
first direction and the target difference equals the last. In the
second rule an odd path requires opposite phases at its ends. The
two ends cannot account for three different missing spokes, even
with fresh endpoint phases relative to the hub in each experiment.

Readback checked both guards and failure formulas on all 1,024
inputs each, including comparison against a direct enumeration of
possible middle colours. Both weakened guards failed. Dedukti checked
the join. Both lowerings produced the same 32,352 instructions,
307,196 raw bytes and 216,509 bytes at zstd level 3. Median stock
check times over five runs were 2.27 and 2.37 ms. Both checkers
accepted the proof and rejected the false target.
[Lean](../../../../lean/fourcolor-classical/compositional/README.md#shared-targets)
supplies the paths, parity intersections and embedded applications.

### Flank invariance

`flank.py` proves two implications used in the two-fan argument.
Vertices avoiding the same three distinct colours agree. On a
two-edge path restricted to two colours, properness makes the
ends agree. Weakening either guard fails. Readback checked both
guards and both conclusions for all 1,024 inputs each.

Dedukti checked the join. The two lowerings gave identical proofs
with 67,202 instructions, 639,024 bytes and 469,635 bytes at zstd
level 3. Median checking time over five trials was 3.99 ms for each.
Both checkers accepted the proof and rejected the false target.
[Lean](../../../../lean/fourcolor-classical/compositional/README.md#when-every-pair-succeeds)
supplies the paths, exchange induction and three actual openings.

### Keeping a spoke

`persistent.py` takes the nonzero difference to 01 by labelling
the two colour pairs. If a previously unique site now agrees
with another, that other site and any witness to the opposite
low bit in the same pair both had its old partner colour. For
the last round, updating just the low bits in one pair preserves
properness on an edge. A selected colour absent after the round
is already absent at that end after the partial change.

Readback checked both premises and both failure predicates on
all 1,024 inputs each. Both weakened guards failed. Dedukti
checked the join. The two lowerings gave the same 35,816
instructions, 339,062 bytes and 235,694 bytes at zstd level 3.
Median stock checks over five runs took 2.44 and 2.51 ms.
Both checkers accepted the stream and rejected the false target.
[Lean](../../../../lean/fourcolor-classical/compositional/README.md#keeping-a-spoke)
proves the counting argument, lifting, composition and geometric
application.

### Counting runs at a mixed contact

[Three laws](joint_angles.py) cover the numerical parts of
[the mixed pentagon](../../../../lean/fourcolor-classical/compositional/README.md#the-same-pentagon-must-see-both-kinds-of-large-face)
and the [two larger receivers](../../../../lean/fourcolor-classical/compositional/README.md#where-two-octagons-share-a-load).
Each law has an explicit local hypothesis. Lean supplies their
geometric meaning and the application to a sphere. These are
separate Boolean proofs, outside the complete classical replay.

* On a pentagon with no three consecutive fives, the crossing
  expense D is at most four and the income plus six covers 12 + D.
  Use a bit for five and, at the other positions, a bit for seven.
  The baseline income of two per non-five plus one per bordering
  five sums to ten less two per adjacent pair of fives. Add the
  extras for the third symbol. Compare the resulting counts,
  keeping only the first four thresholds for D after checking its cap.
* On an eight without five consecutive fives or two triples separated
  by individual gaps, the upper charge fits twenty unless the runs
  are four and two. Then the upper charge is exactly 22.
* On a nine without six consecutive fives the upper charge fits thirty.

For the last two laws start at five units per position. A run of
length at least two with endpoints saves two at each end. A lone
five saves one. A gap saves four plus another unit if it cannot
receive. Thus total savings are 4A + B, where A counts gaps and
starts of nonsingleton runs and B counts lone fives and gaps
unable to receive. A solid ring of fives has no start. This is
why the same counting circuit works on both larger rings.

Run in this directory with the Micromath checkout, the pinned
curriculum lowerer directory, the Dedukti executable and fresh
output directories.

```sh
python3 -B joint_angles.py "$UM" "$B" "$DK" angles
python3 -B joint_angles.py "$UM" "$B" "$DK" direct-angles --direct
```

| Encoding | Instructions | Bytes | zstd level 3 |
| --- | ---: | ---: | ---: |
| Sum site by site | 579,390 | 6,175,481 | 4,440,188 |
| Count runs | 257,082 | 2,506,888 | 1,961,037 |

The challenges have different syntax. For **both**, readback from
the serialized expressions checks the numerical totals and the
separate guard and failure predicates against direct cyclic walks
on all 1,024 assignments. The three laws share ten input bits.
Unused bits are free. Every input to each individual law occurs
under this projection. Dedukti checks the join. The stock and
independent checkers accept both proofs. Both reject each of
three altered claims, decreasing the pentagon allowance to five,
omitting the eight's exception, or removing the nine's guard.

The run-based challenge has SHA-256
`20903a44e0d71c034dadaad5b6f1645de8acf848aebd0e4c7008f389a334f239`
and its proof has SHA-256
`45c4005d704c9b6f9f4ed90717456b2284ecf26b8e706265c34cff349f504b4e`.
The corresponding direct hashes are
`ed79f8afd5bbc43b97525f3068dd5d75f3e58151e0baaffd6b7304f3301bde62`
and `0061ad5d947768334e96f52675dd7bed69694b3910e596e7860068ef4d6b1818`.

### Counting missing payments

[Six comparisons](coin_capacity.py) implement the numerical part of
[the large vertex allowance](../../../../lean/fourcolor-classical/compositional/README.md#ten-large-vertices-and-an-incidence-test).
They cover the five and six with their low-vertex restrictions, a
seven with a specified large neighbour, an eight with one or zero
large neighbours and a nine with none. At a large receiver the
claim says that an overrun forces one of the specified repair
patterns. Lean supplies the geometry of each repair, cancellation
over the sphere and the decreasing induction.

The direct circuit adds up the payments in binary. The second
circuit measures how much of a possible payment of 18 is missing
at each large receiver. At a seven combine the k missing payments
from large neighbours with the reduction in the allowance. For
k from one through seven the combined contributions are
18, 35, 37, 41, 47, 65 and 83. At a six the constant offsets of 18
on spokes to low neighbours can also be grouped by counting large
neighbours. Use threshold comparisons on these nonnegative rows.

Run in this directory with fresh output directories.

```sh
python3 -B coin_capacity.py "$UM" "$B" "$DK" direct-coin --direct
python3 -B coin_capacity.py "$UM" "$B" "$DK" coin
```

| Encoding | Instructions | Bytes | zstd level 3 |
| --- | ---: | ---: | ---: |
| Binary sums | 2,282,701 | 29,165,760 | 17,226,293 |
| Grouped offsets and missing payments | 1,279,089 | 17,383,189 | 9,083,118 |

Each challenge uses at most twelve active input bits. Readback
recovers the totals, hypotheses and failure predicates separately
for every assignment, verifies padding independence and checks
that each payment row is exclusive. Dedukti checks the join. The
stock and independent checkers accept both proofs. Both reject
each of six altered claims that tighten a low bound or omit repairs.
The 44% instruction saving concerns these comparisons only.

The challenge and proof SHA-256 digests for the second circuit are
`9f031dd23a4e3f5acd093ff801efed876efe8c82dd7c2be01fb298666611615a`
and `037f7dde289fd7c1641f59ac8bbce7fc2459b25912e2c5d2fba090b3956cf1a9`.
For binary sums they are
`607c8262149f2521a04092aa5e49e55bcab822eff70b0ad085c9f942843f3e68`
and `0217bf879a9a33e0a3cee9ae24da35ada22d376e0638926b2f8474acdde32bca`.

### Checking shared outer contacts

The `--joint` variant of [the same program](coin_capacity.py) checks
the [larger incidence bound](../../../../lean/fourcolor-classical/compositional/README.md#eleven-large-vertices-by-sharing-outer-contacts).
At a seven, the comparison includes the effect of replacing either
private payment in 665566 by the shared fee. The drop is 29−21.
For 566566 and its reverse the relevant five has two flanking sixes
and the drop is 29−6. Thus a bill above the limit, after ruling out
the other repair patterns, forces the indicated private contacts.
Both encodings read back the separate predicates and integer totals
on all 4,096 assignments. The geometric argument for sharing the
outer corner and the disk repairs remain in Lean.

```sh
python3 -B coin_capacity.py "$UM" "$B" "$DK" direct-outer --joint --direct
python3 -B coin_capacity.py "$UM" "$B" "$DK" outer --joint
```

| Six local tests | Instructions | Bytes | zstd level 3 |
| --- | ---: | ---: | ---: |
| Binary sums | 2,306,312 | 29,800,570 | 17,281,655 |
| Missing payments | 1,915,078 | 26,242,331 | 13,882,875 |

Both checkers accept both proofs and reject all six corresponding
alterations. Dedukti checks each join. The SHA-256 digests of the
challenge and proof for missing payments are
`9872fce2bda4580ac66ef8b40827a9bd86dd483ae93347f25436a4cba4838e01`
and `45a3a4f8c41b565a3d7dfbc97f55bc63645c817ef7d519dff3f5f2fd9467704b`.
For binary sums they are
`3e9ffd8056f1acad99f1e7ec0136edce546bdce73f03249f39a1c0590f8eeff2`
and `1ad35758af3d5351be6bd1b437a05d5798fc5b9504443ecc6901bb5018e2c5be`.

### Ten choices at a missed exit

Consider a properly coloured six-cycle on which all four colours occur
and position zero never has a unique colour. Number the positions from
zero. Name the colours in order of first appearance. The last five
positions must contain four colours and one repeated pair. There are
ten patterns with different endpoints at positions 1 and 5, followed
by three with equal endpoints.

```text
label      0      1      2      3      4      5      6      7      8      9
pattern 010123 012103 010203 012023 010232 012303 010213 012013 012032 012302
label     10     11     12
pattern 010231 012031 012301
```

Split the four colours into two pairs. Mark where the pair containing
the first colour occurs. Each mask below has four runs around the
cycle. Compare the colours at the starts of the first and third runs,
and at the starts of the second and fourth. Give each equality sign
+1 and each inequality sign −1. Multiply the signs. The score is zero
if no partition fits, and at most one fits. Scanning the thirteen
patterns gives this table.

| Mask | Positive labels | Negative labels |
| --- | --- | --- |
| 101001 | 6 | 0 |
| 111010 | 6 | 2 |
| 101110 | 3 | 2 |
| 101011 | 9 | 2 |
| 101100 | 6, 11 | 10, 7 |
| 101101 | 4 | 8 |
| 110110 | 1 | 7 |
| 100101 | 3 | 7 |
| 110100 | 3 | 8 |
| 110101 | 11 | |
| 100110 | 11, 9 | 8, 12 |
| 110010 | 9 | 5 |

For a Kempe-closed family on the exterior, the scores in each row
sum to zero. Disjoint paths in the two pairs cannot both connect
opposite run starts. Switch the component of one separated start,
giving priority to the first comparison when both are separated.
Connectivity for this partition stays fixed. The same choice undoes
the switch and the score changes sign. Nine two-term rows therefore
equate the counts of labels 0 through 9. Row 110101 rules out label
11. The two remaining rows rule out labels 10 and 12. Lean proves
the [orbital and geometric statements](../../../../lean/fourcolor-classical/compositional/README.md#where-the-last-vacancy-can-go).

[Micromath](hexagon_choices.py) proves the twelve pointwise identities
in the table. Reflection around position zero exchanges five pairs of
rows. Reflection reads run ends instead of starts. Each step within
a run flips between its two colours, and the total number of these
steps is 6−4 = 2. Thus the product of signs is unchanged. The shared
proof obtains five rows by reversing the five free inputs to earlier
proofs. Dedukti checks the join. Readback tests the guard on all 1,024
inputs with the first colour fixed, then the signs and indicators on
all 78 admissible inputs in the original order.

```sh
python3 -B hexagon_choices.py "$UM" "$B" "$DK" run-choices
```

| Same challenge | Instructions | Bytes | zstd level 3 |
| --- | ---: | ---: | ---: |
| Twelve separate proofs | 542,058 | 5,372,417 | 3,913,693 |
| Seven proofs and five reflections | 311,890 | 3,058,564 | 2,260,623 |

The two checkers accept both proofs and reject all twelve individual
sign reversals and an incorrect substitution. The 42.5% instruction
saving applies to this local table. The SHA-256 challenge digest is
`3a637c4af5333bb41279f45c07d1752b968166bfbe2ef4a02b8557c78376c6b3`.
The shared proof digest is
`827331db9eee8344f18f8a991ae6458989e41c1d394adcac2153de01ce1643c5`.

### When the five petals cannot be coloured directly

Walk around the outside of a pentagon surrounded by hexagons. Write
the ten colours alternately as corner and hat. Petal i must avoid
corner i, hat i and corner i+1. The five petals must also form a
proper cycle. Suppose both 0 and 1 occur on the corners and no other
corner colours occur. There are three corner patterns up to rotating
the starting position and swapping 0 and 1. Mark a hat when it is
2 or 3. At a change of corner the hat must be marked, and the petal
has to take the other marked colour.

The following list gives **exactly** the obstructions with the
exterior held fixed. Positions start at zero.

* **00001**. Write a,b for hats 3 and 4. The petals fail if a=b
  or if the first three hats are 111, 1aa or bb1.
* **00011**. Write a,b for hats 2 and 4. If a=b, the two long-arc
  hats 0 and 1 block exactly when they are 11 or aa. If a and b
  differ, failure means hat 3 is 0 or the long-arc hats are ba.
* **00101**. Colouring succeeds exactly when hat 0 is marked and
  hats 1 through 4 alternate.

One can check these rules with pencil and paper. Start with the forced
petal at a change. At the next site with equal corners there are two
choices before comparing with the previous petal. If the previous
colour occurs in that pair, take the other one. If both remain possible,
the next step has the whole of its own list available. A gap fails
exactly when the last step leaves only the colour already forced at
the far end. The longest gap has three steps.

[The proof generator](annulus_obstruction.py) computes the joint
relation between the first and last petals and tests closure. It
proves equivalence to the three rules for all five cyclic placements.
Readback compares the serialized formulas with direct petal tuples and
the obstruction conditions for all 1,024 possible hat assignments at
each placement. The three shapes have 108, 108 and 48 proper assignments.
Respectively 60, 34 and 44 block direct filling. The
[Lean argument](../../../../lean/fourcolor-classical/compositional/README.md#moving-inward-through-a-pentagonal-star)
then changes the exterior using genuine Kempe components.

```sh
python3 -B annulus_obstruction.py "$UM" "$B" "$DK" run-annulus
```

| Same challenge | Instructions | Bytes | zstd level 3 |
| --- | ---: | ---: | ---: |
| Fifteen separate proofs | 499,432 | 4,939,390 | 1,505,419 |
| Three proofs and twelve rotations | 102,872 | 975,811 | 740,474 |

Dedukti checks the typed joins. The stock and independent checkers
accept both streams and reject all fifteen reversed tests and a
miswired projection. The 79.4% instruction saving is local to these
fifteen placements. The challenge SHA-256 is
`3ceacd34fb712fdadfa7be6138dc75e9c92e7cf42e5d59e6155ab62243602500`.
The shared proof SHA-256 is
`709cb212a4d1953b0a0efa943b628bc7f0b7637d36fc06789d7842e14df23cea`.

### One insertion law for two rim sizes

A chosen colour should stay unique while we add vertices to a pentagon.
For an insertion between x and y, reserve c and take the first colour
outside `{x,y,c}`. With four colours this is always possible, even
when x and y coincide. If an ear is inserted on a new edge, use the
actual output of the first insertion in the second.

[The generator](core_insert.py) compares its six and eleven diagrams
with the [Lean expressions](../../../../lean/fourcolor-classical/MettapediaFourColor/LocalPortPackSpots.lean).
The 82 permitted requests reduce to 48 distinct applications. One
proof has three arbitrary two-bit colour inputs. The other 47 instances
supply wires, repeated wires or compound expressions in place of
those inputs. Every substitution is proved in the stream.

```sh
python3 -B core_insert.py "$UM" "$B" "$DK" run-insert
```

| Same Boolean challenge | Instructions | Bytes | zstd bytes |
|---|---:|---:|---:|
| Separate applications | 861,625 | 8,610,728 | 2,581,970 |
| One proof with substitutions | 27,328 | 256,848 | 204,450 |

Readback compares the colour expressions over all 1,024 assignments to
the core and checks 5,904 full proper extensions with the specified
singleton. Dedukti checks the typed joins. The stock and independent
checkers accept both proofs, reject a false target and reject a
miswired projection in the shared proof.

The 96.8% instruction reduction covers the insertion step. The
[general expression theorem](../../../../lean/fourcolor-classical/MettapediaFourColor/LocalPortPackInsert.lean),
the existence of the pentagon description in a saturated class and the
geometric application are in Lean. The local challenge SHA-256 is
`7be04167b7fa507fe30547725a769755414e7833bf69d884395dfdaf91442eb1`.
The shared proof SHA-256 is
`26f1e58f124d39da0374cfb0927d0d01b2144a9111c4cb9661d48174303299b3`.

### Transmitting a colour through five successive pairs

[The transfer](paired_path.py) uses the same three-colour avoidance
function as the insertion law. A pair sees a hub colour H and a side
colour X. Write A for the incoming colour and B for the final terminal.
If A is H or X, choose the second colour outside H, X and B. Otherwise
copy A. Choose the first colour outside H, X and the second colour.

Micromath checks three facts. The pair is legal. Its output differs
from B exactly when A differs from B or A is forbidden. When H and X
differ, an arbitrary legal alternative avoiding B implies the same
test. The output of each pair becomes the actual input of the next.

```sh
python3 -B paired_path.py "$UM" "$B" "$DK" run-pairs
```

| Same Boolean challenge | Instructions | Bytes | zstd bytes |
|---|---:|---:|---:|
| Five separate proofs | 500,663 | 4,981,515 | 3,518,331 |
| One proof and four substitutions | 101,196 | 972,568 | 777,283 |

The twenty input bits name two terminals, the hub, five independent
side colours and a trial pair. Readback evaluates the actual definitions
over all 1,048,576 assignments and compares all five prefixes against
the end test. Sharing saves 79.8% of the instructions locally. Both
checkers accept the two streams and reject the false target and the
miswired substitution. The earlier insertion proof is byte-identical.
The [unbounded law](../../../../lean/fourcolor-classical/MettapediaFourColor/LocalPortPairedLaw.lean)
and [simultaneous reconstruction](../../../../lean/fourcolor-classical/MettapediaFourColor/LocalPortPairedNetwork.lean)
are proved separately in Lean. No part of this test presumes the
required exterior is available in every graph.

Challenge SHA-256
`e382b51f2faee5bf3a6c65b6b3826fcf466110f5ca19a47ea013408a76fd83c9`.
Shared proof SHA-256
`252a3bd9e37a0c61a97b48bb926e8faa0f5de7ec4964221a362978b3061b3085`.

### Two rounds or three

[edge_frames.py](edge_frames.py) gives two proper exterior
colourings of the same spherical triangulation with vertices 0 and
3 erased. Both give 213213 on the six neighbours in order
2, 1, 4, 5, 10, 7. Both have the same three opposite-link answers.
The two links from the middle vertices of the arcs are present.
The link from vertex 2 to vertex 5 is absent.

A round adds the same nonzero two-bit value to any union of current
components of that difference. Fill the erased vertices together
at the end. Each displayed round actually uses one component.

| Start | First round | Second round | Third round | Minimum number of frames |
| --- | --- | --- | --- | ---: |
| FOUR | Add 2 at 13 | Add 1 at 10 and 11 | Finished | 4 |
| FIVE | Add 2 at 2 and 6 | Add 1 at 1 and 2 | Add 2 at 4 | 5 |

A frame compares the three old and new edge differences on one
triangle. The [general argument](../../../../lean/fourcolor-classical/compositional#when-a-repair-must-change-direction)
forces at least four distinct frames in each solution and rules out
one round. To rule out two rounds for FIVE, Micromath checks that
**every** proper destination on the full graph realizes all nine
pairs of old and new edge differences on exterior edges.

Read the two bits of each of the 29 final colours. For each of the
three nonzero linear projections of these bits, and each original
name a, some exterior a edge must have equal projected bits.
Its new difference is nonzero and belongs to the kernel of that
projection. The three kernels give the three possible new names.
In particular the challenge leaves every colour in the destination
free, including both new centre colours.

The shared proof runs the first test once. Interchanging the bits
and replacing the first bit with their parity give two invertible
substitutions of all 29 colours. The checker sees the same three
statements on the same 58 inputs as in the direct proof.

```sh
python3 -B edge_frames.py "$UM" "$B" "$DK" run-frames
```

| Check of the nine comparisons | Instructions | Bytes | Zstd bytes |
| --- | ---: | ---: | ---: |
| Three direct proofs | 584,199 | 5,852,781 | 4,562,961 |
| One proof and two substitutions | 182,347 | 1,763,385 | 1,418,668 |

The 68.8% instruction reduction is local to this challenge. The
readback reconstructs all the edge predicates from the serialized
terms. The stock and independent checkers accept both proofs and
reject the changed goal. The shared proof also has a broken projection
control. Python checks the embedding, short cycles, the two starting
fields, actual connected components, resulting complete colourings
and attained frame counts. The geometric arguments and the general
phase lower bounds are proved separately in Lean. The finite check
is not part of the complete Micromath theorem.

Challenge SHA-256
`566d3e7365a31add3f489f20afaec6dbc4e1b1d445a20d7f607f56f1660fd8f6`.
Shared proof SHA-256
`71da56f47e0924c858bfe6c74f0e98f6a856e3b9b0c6382eab5b1e7b0d01cda0`.

### One bit per connected part

[Changing the opening](../../../../lean/fourcolor-classical/compositional#changing-the-opening-in-a-locked-kempe-class)
gives an example where two strips meet at a common pole. The graph
starts from a triangulation generated with Brinkmann and McKay's
plantri. The [script](loom.py) includes the neighbour orders.

Represent the four colours by two bits. Fix a nonzero direction s.
At site i choose a bit telling whether to add s to its colour. An
edge constrains the bits just when its old colour difference is s.
Its endpoints must then agree. This handles both colour pairs of
the direction together. For each connected part of the constrained
edges, the claim is the Boolean identity

```text
    all the edge equalities hold
        iff
    all site bits are 1 or all site bits are 0.
```

[The prover](loom.c) joins two trees at the edge between their roots.
It carries a root bit and two expressions for the rest of each tree,
all ones and all zeros. The join has just six Boolean inputs. Chords
can use another leaf bearing the original site variable. In particular
the two strips use exactly the same variable at vertex 6.

Every challenge includes all six starting rows, three directions per
row and 48 connected parts in all. Readback checks both sides of each
identity, including the multiplicity of the original edges. Each
checker's negative control substitutes a variable from a different
part in the first conclusion. Setting exactly the first part to 1
makes the altered claim false.

```sh
python3 tools/fourcolor/micromath/embedded/loom.py "$MICROMATH" "$OUTPUT"
```

| Vertices | Proof of the same identities | Instructions | Bytes | zstd bytes |
|---:|---|---:|---:|---:|
| 21 | Each part directly | 140,268 | 1,419,376 | 1,099,964 |
| 21 | Shared join | 17,300 | 167,775 | 107,135 |
| 33 | Each part directly | 374,343 | 3,890,588 | 2,938,344 |
| 33 | Shared join | 23,278 | 226,296 | 144,829 |
| 177 | Shared join | 93,994 | 938,675 | 571,686 |

The local reductions are 87.7% and 93.8% by instruction count.
Only the shared proof was run at 177 vertices. The stock and independent
checkers accept the five proofs and reject them on the altered goals.
The geometry, row transitions and repairs are checked separately by
the script. Lean handles the arbitrary-length exchange theorem and
its reconstruction. These proofs do not enter the full classical stream.

### The first different side

In the [mixed fan](../../../../lean/fourcolor-classical/compositional#three-exchanges-on-a-mixed-fan),
a path can shield the beginning of a row. One component exchange changes
just that initial run. Micromath checks how to colour the entire fan
after this choice. Lean proves when the path forces that exchange to
work, and handles the other branches.

Use colours 0,1,2,3 in binary. Both ends are 0, the hub is 1, and
the middle and the initial post are 3. The first side started at 2.
One bit for each later side tells whether it started at 2 or 3.

| Original side | Run still active before pair | New side | Following post | Petals |
|---|---|---:|---:|---|
| 2 | yes | 1 | 2 | 2,3 first, then 0,3 |
| 3 | either | 3 | 1 | 0,2 |
| 2 | no | 2 | 1 | 0,3 |

The first 3 ends the run. The left petal after the first pair is
always 0. The right petal depends only on the original side. To check a
pair one needs its side bit, the preceding side bit and the incoming run
bit. The [producer](mixed_fan.c) uses these three actual wires at each
step and joins the conclusions. A second schedule proves four pairs
at once. The statement in each comparison is identical.

| Petals | Groups of four pairs | Individual pairs | Raw bytes for individual pairs | Zstd bytes |
|---:|---:|---:|---:|---:|
| 8 | 6,298 | 4,938 | 47,923 | 30,854 |
| 48 | 19,314 | 7,658 | 76,103 | 47,945 |
| 112 | 22,346 | 12,010 | 121,191 | 72,583 |

The middle two columns count ordinary proof instructions.
[Readback](mixed_fan.py) reconstructs the hub wheel, the outer cycle
and the two contacts per petal from the challenge. For n pairs these
give 10n+8 edges. Both checkers accept both schedules and reject an
added requirement that the final post differ from the hub. When every
free side starts at 3 the last post equals 1. These measurements cover
the finite reconstruction circuits only.

```sh
python3 -B mixed_fan.py "$UM" "$OUT"
```

### Two pins on an odd ring

In the [widened cut](../../../../lean/fourcolor-classical/compositional#splitting-a-widened-cut)
two independently coloured regions can meet along any number of
heptagons. Adjacent panels have to agree on their entire common path.
The same inner construction works on longer odd rings.

The outer word is `h x₁ h ... xₙ h d e`, with h,d,e distinct. Each
inner site touches both ends of the corresponding outer edge and the
hub h. The last three inner colours are e, the unused colour, d.
The intervening pairs have to avoid the left pin L and finish off e.
Initially L=d. Use + for XOR of two-bit colours.

| Free site x | Next pair | New left pin |
|---|---|---|
| h or e | (h+e+L, L) | L |
| Either of the other colours | (e, h+e+x) | h+e+x |

Only two values of L can occur. The first line keeps that bit and the
second replaces it. The statement even permits x=h when checking the
new edges, though a proper outer boundary would exclude it.

The [statement builder and reader](ring_pair.py) recover the actual
pins and every colour inequality from the challenge. Each pair has
different colours off h and x, starts off L and ends off e. Each new
left pin is the preceding output wire. The [producer](ring_pair.c)
first proves two pairs together, then proves a single pair and joins
the implications on that wire. Both runs share their respective local
rule across the whole ring. They check the same statement for each size.

| Ring | Pairs per rule | Instructions | Raw bytes | Zstd bytes |
|---:|---:|---:|---:|---:|
| 7 | 2 | 272,705 | 2,821,435 | 2,094,763 |
| 7 | 1 | 105,695 | 1,055,677 | 775,828 |
| 27 | 2 | 275,088 | 2,850,071 | 2,156,904 |
| 27 | 1 | 108,210 | 1,085,572 | 816,287 |

Both checkers also reject the extra requirement that the final pin
differ from d. Setting every free site to e keeps d throughout.
These are finite instances of the ring law. Lean proves arbitrary
length and the assembly of the panels. The counts here are separate
from the complete theorem.

From this directory use a fresh output directory and the stock
Four Colour checkout.

```sh
python3 -B ring_pair.py "$UM" "$OUT"
python3 -B double_return.py
```

The second command is a separate [geometric replay](double_return.py).
Start with six sites around two vacancies. Each of twenty exterior
vertices carries twelve bits. Widen a cut crossing twenty edges and
fill its twenty panels, lifting all bits by the same linear formula.
The resulting sphere has 222 vertices. Widening again at one new hub
gives 292. Disk growth checks the embedding, then the code checks
minimum degree five, facial triangles, absence of induced four-cycles
and triviality of pentagonal cuts.

Read consecutive pairs of bits, alternating the order to keep one
coordinate while changing the other. The six boundary words in the
[next section](#six-labels-around-a-disk) repeat. Each step changes
a union of whole components and the code checks both paths of the
required pairing. At every visit six phases later an edge difference
has changed inside. After twelve phases the complete field returns.
From the start, switching a different component of twelve vertices
allows both missing centres to be coloured. This tests one proposed
schedule, leaving other choices available. A separate complete
colouring of the first sphere exhibits the hidden two-phase effect
using components of 30 and 93 sites.

### Six labels around a disk

The [six-label rule](../../../../lean/fourcolor-classical/compositional#the-six-label-rule)
constrains a closed walk of binary labels on any triangulated disk.
Here it is applied to the [28-vertex example](forest_frames.py)
with the two centres erased, leaving 26 vertices and 44 triangles.
There are 156 free bits. For each of six consecutive pairs, including
the last and first, the bits together must separate the ends of every
edge. Write the three XORs of opposite labels as L,M,N. At each
vertex read the two bits (L+M,M+N). Count a boundary edge if its
first bit changes and its endpoint with first bit zero has second bit
one. The conclusion is that this count is even.

The [prover](six_column.c) builds two proofs of this same implication
using the stock Boolean library. Both share the local rule across
faces and prove each swap and cancellation in the sum of the 44
triangle equations. The direct rule works with the eighteen bits of
a triangle. The shorter one first proves a statement about twelve
differences on two of its sides. The third side is determined. Two
of the three opposite sums of the difference pairs agree, leaving
at most two vertex labels. An implication on just six bits then
gives even parity. This reasoning is independent of the order in
which the triangles are attached.

| Proof | Instructions | Bytes | zstd bytes |
|---|---:|---:|---:|
| Direct rule | 642,418 | 7,175,056 | 5,339,020 |
| Opposite sums | 149,266 | 1,540,862 | 1,194,935 |

The 76.8% instruction reduction is local. The challenge contains
only the input projections, Boolean gates, hypotheses and boundary
conclusion. It assumes no triangle theorem or distinction between
which edges should cancel. Each interior edge disappears by an actual
checked equality. The [driver](six_column.py) reconstructs the guards
and boundary terms from the serialized challenge. Both checkers
accept both proofs and reject a boundary missing edge 1–2. The
driver supplies an explicit assignment disproving that altered claim.

The long rim sequence W,V,B,C,D,A from the Lean argument has odd
parity and cannot close. The short sequence W,V,A can close after
two circuits. The six integers in RETURN encode that assignment
using bit i for vertex i. The driver checks every consecutive pair,
including the last and first, against all 69 exterior edges, and
checks that the columns really change on the first return. These
concrete checks and the embedding check are separate from the
universal Boolean implication on this disk.

Run from this directory with the pinned Micromath checkout and
a fresh output directory.

~~~sh
python3 -B six_column.py "$MICROMATH" "$OUTPUT"
~~~

Challenge SHA-256
`9deacf77d2383995db8ebdd6daca809d92a90ede48dc6deea6c8db2bd8d13769`.
Opposite sums proof SHA-256
`3a0ff636451f3c264f369c99014f966abfb714b69461daf0c0dd2d00c1aecff6`.

### When every old component is a tree

Could two rounds suffice if every two-colour component in the
exterior is a tree touching the rim? [This example](forest_frames.py)
shows that even those starts can require three. Use its edge list
on vertices 0 through 27. Erase vertices 0 and 3. In the following
start the two zeroes in their positions are placeholders.

```text
p      0120320332101210023022113103
rim    vertices 2,1,4,5,10,7 with colours 213213
```

Name an edge by the XOR of its old endpoint colours. For each
nonzero name a there are 23 exterior edges on 26 vertices forming
three trees. Follow each tree starting at the first unvisited rim
vertex and number them in order.

| a | Tree numbers on the rim |
| --- | --- |
| 1 | 012210 |
| 2 | 011211 |
| 3 | 001221 |

In two rounds with distinct directions a then b, **some binary
projection of the final colours must separate every old a edge**.
Take the projection with kernel {0,b}. After the first round the
a edges still have difference a, and the second round preserves
the projection. An idle round covers shorter sequences.

Here is a hand check against all such projections. Assign opposite
bits along each of the three trees. Fix the bit at vertex 2 to
zero by complementation. This leaves two tree choices and the
bits at the two centres, giving 16 assignments per name. For
each, discard it if any of the eight triangles meeting a centre
is monochromatic in the bit. Three vertices with the same bit
can use only two colours. The same argument excludes every
monochromatic odd cycle.

| a | Rim bits | Bits at 0,3 | Odd cycle |
| --- | --- | --- | ---: |
| 1 | 010111 | 10 | 2 |
| 1 | 001001 | 11 | 1 |
| 1 | 000101 | 10 | 3 |
| 2 | 010010 | 11 | 4 |
| 2 | 001001 | 11 | 1 |
| 3 | 011101 | 01 | 5 |
| 3 | 010010 | 11 | 4 |
| 3 | 010100 | 01 | 6 |

These are all the surviving assignments. Each line below closes
from its last vertex to its first.

```text
1   3  7  6  8 15 27 26 24 11  4  0
2   1  9 14 20 22 21 23 24 10  5  0
3   2  3 10 13 12  8  1
4   3 10 11 23 26 25 16 12  6  1  0
5   4  5  3  7 13 24 23 18 14  8  1
6   2  7 10 24 25 27 21 18  9  4  0
```

Three individual component switches do work. Add 2 at {5,9,11},
then 1 at {5,10}, then 2 at {7}. Give the centres 0 and 3,
respectively. This attains five relative triangle frames. With just
four changes to the start, the same rim and the same answers to the
three opposite-link tests admit a two-switch solution attaining four
frames. The [path theorem](../../../../lean/fourcolor-classical/compositional#choosing-the-paths-for-a-repair)
explains what else must agree. Neither field is permanently trapped.

```sh
python3 -B forest_frames.py "$UM" "$B" "$DK" run-forest
```

The check uses the three-projection construction above with all
56 inputs free. Stock Micromath and the independent checker verify
the nine comparisons for every proper final colouring. Python
reconstructs the target from serialized terms and separately checks
the embedding, the forests, the hand proof, and the two histories.
The controls change the goal and break a substitution.

| Same 56-input challenge | Instructions | Bytes | Zstd bytes |
| --- | ---: | ---: | ---: |
| Direct | 589,045 | 5,894,080 | 4,598,888 |
| Shared | 188,874 | 1,829,359 | 1,472,483 |

Challenge SHA-256
`4545c6ebad76854b43c13f057b5013c0c797cbbb56c93aa83d8aa51a5fa864ab`.
Shared proof SHA-256
`07086145b5c26a8b997996a5aefe91fa5e036f926963e746bf7086fb0330de96`.

### One triangle test in both directions

Put the four colours into two pairs. Three distinct colours always
meet both pairs. Conversely if at most two colours occur, some split
puts them all in a single pair. Thus checking the three splits is
equivalent to checking the three edges of a triangle.

[The proof](palette_lock.py) uses the low bit, the high bit and
their parity for these splits. Number the vertices of two adjacent
eight-cycles alternately from the two rows. Every triple of
successive vertices modulo 16 is a face. If its two outer vertices
are in the same pair, its middle vertex is in the other pair.
The eight even starts give the transfer in one direction, the
eight odd starts give the reverse. All occurrences of a vertex
use the same two input bits, including the wrap at the end.

```sh
python3 -B palette_lock.py "$UM" "$B" "$DK" run-palettes
```

| Proof of the same sixteen equivalences | Instructions | Bytes | Zstd bytes |
| --- | ---: | ---: | ---: |
| Sixteen separate proofs | 449,546 | 4,460,372 | 984,157 |
| One proof and fifteen substitutions | 30,564 | 291,845 | 222,640 |

The readback recovers each triple from the joint challenge, checks
the formula wiring and compares all 64 assignments per face with
the three explicit partitions. Dedukti checks the joins. Both
Micromath checkers accept the streams and reject a changed conclusion
and a miswired shared projection. These savings concern the face
law. The [Lean proof](../../../../lean/fourcolor-classical/compositional#how-far-a-repair-has-to-reach)
applies it to arbitrary histories on spherical triangulations.

Challenge SHA-256
`509e17e8a80058526e034117382fc0dc1bf3e2b4e26a9eea3cb7526eb82b84dd`.
Shared proof SHA-256
`0191c19d8a3f1fedcb6f78e6b7d1c626103f6839f818eb418f2df4dda3af6e1b`.

### The five-site repair

[The instance and the proof generator](five_site.py) use 28 vertices
and 78 edges. Initially only edge 0–3 is bad. The two endpoints have
colour 0. To separate them, vertex 0 asks for 3. The walk 0–4–1–6
has colours 0,3,1,0 and forces vertex 6 to abandon the default 1.
It asks for 2. Vertices 4 and 2 give up their colours for 1, and
vertex 1 gives up 1 for 0. This is the
[shared request rule](../../../../lean/fourcolor-classical/compositional#four-detours-around-two-pentagons)
with a different naming of the four colours.

Two universal Boolean statements determine the cost of this repair.

* A proposed field is proper and differs from the original in at most
  five places if and only if it is exactly this field.
* For every function f from four colours to four colours, there is no
  proper field that at each site either keeps the original colour d
  or substitutes f(d). Each site can make that decision independently.

The second claim has no size limit on the region changed. It allows
non-injective functions. Neither claim bounds the length of a history
of exchanges. The Python readback checks both statements with 56 bits
for the destination and eight for f. The sphere, short-cycle and
request checks are separate from the Boolean proof.

```sh
python3 -B five_site.py "$UM" "$B" "$DK" run-five-site
```

The two proofs link into 377,056 instructions, 3,708,373 bytes or
2,927,197 bytes compressed with Zstd. Both checkers accept the
original and reject the changed conclusion. These are local costs.

### Two openings and one necessary revisit

See [the exchange criterion](../../../../lean/fourcolor-classical/compositional#when-a-repair-must-revisit-a-vertex)
for the relationship between the directed cycles and Kempe moves.

```sh
python3 -B two_openings.py "$UM" "$B" "$DK" run-openings
python3 -B shift_sleeve.py "$UM" "$B" "$DK" run-sleeve
```

| Linked proof | Instructions | Bytes | Zstd bytes |
|---|---:|---:|---:|
| Two openings and the crossing rule | 421,819 | 4,255,645 | 3,303,747 |
| Agreement on the disk and two repairs | 234,166 | 2,285,643 | 1,760,174 |

[Two openings](two_openings.py) uses 116 independent bits for arbitrary
lists of colours at 29 vertices and one bit for the end removed.
Each list is nonempty and lists at adjacent vertices are disjoint.
Singleton lists include every proper target. In a cycle
`i → j → k → ... → i`, request at i the old colour at j, at j
the old colour at k, and so on. If the old colours at i and k
differ, j cannot give i a reciprocal exchange. Each listed cycle has
such a triple. The readback checks every link, colour and removal
condition. Micromath rules out avoiding all the active cycles.
The second module proves the exact crossing rule with symbolic
endpoint colours, shifts and region memberships. The readback tests
all 4,096 assignments.

The graph test also computes the fields reachable with no return.
It replays both four-switch repairs with just one site revisited.
Allowing **one extra visit in total** is stricter. By exhaustive
search it fails at opening 0 and works at opening 3 with the extra
visit at any of 0, 7, 9, 11, 13. This last distinction is a program
check. The Lean proof counts the number of distinct sites revisited.

[The disk](shift_sleeve.py) has 46 vertices and 128 edges. Give each
vertex a nonempty subset of its three colours other than the original
one. The first module shows that the lists cannot be disjoint across
every edge. The second module checks equality and inequality tests on
two completed fields on 54 vertices under arbitrary injective names for
the four colours. The [surface check](port_surface.py) builds both
spheres by attaching triangles to a disk and closing the last face.
It also checks minimum degree five, facial triangles, a chord in every
quadrilateral and a degree-five centre for every induced pentagon.

The challenges are checked with the stock and independent C checkers.
Both reject the changed target. These are separate mathematical tests
and have no effect on the instruction count of the complete theorem.

| Test | SHA-256 |
|---|---|
| Openings challenge | `67d8f36c1f9c918fb772055253a9ce6465d5ce2f3230a63f8ee999a3b38f5559` |
| Openings proof | `61a934f48ec1db2bdb5e22dcfb21bb891195a5223a6d3a83396b79ec12ab316c` |
| Disk challenge | `51c8057f068dc7946437bc1608ea751930242355358dce7a7acd85c5aa9297bd` |
| Disk proof | `388babe8066ece702941316c3804282456c4744944e7367cd81fb0d3a9c6eb0d` |

### One vacancy, five possible parents

In a forest of vacant degree-five vertices, insert a leaf while its
parent is still vacant. The [Lean proof](../../../../lean/fourcolor-classical/compositional#overlapping-fans-and-the-order-of-filling-a-forest)
derives the forest from the embedding and propagates a single actual
colouring through the moves.

[The local law](vacancy_turn.py) uses the four positions A, B, C, D
following the parent in cyclic order. When all four colours occur, the
two link bits say whether A and C are connected in their two colours
and whether B and D are connected in theirs. The hypothesis excludes
two simultaneous links in that case. No link information is needed
when a colour is missing.

| Input | Exchange | Colours left on the four positions |
|---|---|---|
| A colour is missing | None | A B C D |
| Four colours, A and C unlinked | Switch at A | C B C D |
| Four colours, A and C linked | Switch at B | A D C D |

In each case insert the first unused colour in order 0, 1, 2, 3. The
proof checks that the exchange is legal and that the actual chosen
colour is absent. Lean proves the link hypothesis and realizes the
exchange on the whole component. Micromath sees link bits as inputs.

The five orientations share the same five two-bit colours and use two
link bits each. These are five alternative choices of parent in a
single challenge. A new move after a recolouring requires fresh link
information. The readback checks the choices on all 1,048,576 assignments.
For each orientation the guard admits 1,024,000 of them. The 24,576
excluded assignments have four distinct colours and both links set.
An incorrect substitution and a false target are rejected.

```sh
python3 -B vacancy_turn.py "$UM" "$B" "$DK" run-vacancy
```

| Proof of the same five implications | Instructions | Bytes | Zstd bytes |
|---|---:|---:|---:|
| Five direct proofs | 292,485 | 2,873,186 | 1,029,305 |
| One proof and four substitutions | 59,787 | 572,837 | 440,767 |

Sharing removes 232,698 instructions (79.6%) in this local comparison.
The complete Four Colour certificate has a separate measurement.

Challenge SHA-256
`c472d8b21efa7f474d9b674523021450fb6f1cde6e87a041aa4eba8ec9035252`.
Shared proof SHA-256
`74ef9fd04acc7a95039976eeceb2330de5f13433c0128a93b602be7e6c07186c`.

### Turning at the first change of post

For the [striped fan](../../../../lean/fourcolor-classical/compositional#one-connectivity-test-or-two-fixed-moves)
there is another way to connect the ends. Fix a terminal colour L and a
different colour X shared by the hub and all sides. Each pair of petals
sees two successive posts A and B, both different from L and X.
Write spare(T) for the colour outside L, X and T.

The [transfer](stride_pivot.py) reads the actual previous petal c.
At the first column c is the left terminal. No flag needs to be
carried in addition to the chosen colour.

| Condition | First petal u | Second petal v |
|---|---|---|
| c = L and A = B | spare(A) | L |
| c = L and A differs from B | B | A |
| c differs from L | L | spare(B) |

Each row satisfies the edge constraints, including c–u. The output v
differs from L exactly when the input already differed from L or the
posts differ. Consequently the last petal avoids the right terminal L
as soon as the sequence of posts has a change.

```sh
python3 -B stride_pivot.py "$UM" "$B" "$DK" run-turn
```

| Same Boolean challenge | Instructions | Bytes | zstd bytes |
|---|---:|---:|---:|
| Six proofs | 534,233 | 5,321,983 | 2,468,815 |
| One proof and five substitutions | 91,081 | 875,830 | 697,769 |

The first implication has a free incoming colour. The other five read
the previous output and the shared post exactly. Readback checks both
wires and the colouring rule on all 1,048,576 assignments to the twenty
input bits. Of the 1,536 admitted starts with c = L, all 1,512 with
nonconstant posts reach a different final colour. The two constant
sequences for each ordered pair L, X account for the remaining 24.

Dedukti checks the typed joins. Both Micromath checkers accept both
proofs and reject the false target and the broken substitution.
The earlier five-pair shared proof retains its hash. The 83.0% saving
concerns these six implications. Lean proves the
[arbitrary-length rule](../../../../lean/fourcolor-classical/MettapediaFourColor/LocalPortStrideExact.lean)
and its geometric use separately.

Challenge SHA-256
`0c9b33a63031bbdca4e4c0877cf912aae54a793f0d9450fea0095a2ad85ae7ad`.
Shared proof SHA-256
`f9a5a912d1281af8230130fa3924d9843cc72a3acb7a352235db6a141322401a`.

### Selecting the beginning of a repair row

[The selector](ray_selector.py) reads eleven mark bits and five
independent length flags. Start with six active positions and
continue for one more position per initial true flag. All neighbour
lookups wrap on that actual circle. A mark scores once if it starts
a triple of marks clockwise or counterclockwise. If the score
exceeds twice the length minus twelve, the selector returns a
unique start followed, counting the start, by at least d − 3 marks
on a length d circle. Use position zero when the whole rim is marked.
Otherwise choose a marked triple immediately after a gap.

```sh
python3 -B ray_selector.py "$UM" "$B" "$DK" run-selector
```

| Same Boolean challenge | Instructions | Bytes | zstd bytes |
|---|---:|---:|---:|
| Generic law and six separate proofs | 533,675 | 5,293,092 | 4,042,556 |
| Generic proof and six substitutions | 158,838 | 1,537,309 | 1,251,284 |

The six substitutions set the lengths to 6 through 11. All marks
remain free. The local saving is 70.2%. Readback evaluates the
actual endpoint flags, start flags, overload and failure predicates
against a cyclic scan for every length and word. The 4,032 circular
words with a specified origin include 118 overloads. The stock and
independent checkers accept both streams and reject the false target
and the damaged projection in the shared proof. The
[unbounded interval argument](../../../../lean/fourcolor-classical/MettapediaFourColor/LocalPortRayCircle.lean)
and the [embedded colouring proof](../../../../lean/fourcolor-classical/MettapediaFourColor/StraightRayGain.lean)
are separate Lean theorems. This local comparison does not change the
full Four Colour instruction count.

Challenge SHA-256
`abfb8cb1f013610093b43eaa5c1423353768c02db104c40a62a7deba66f26d7e`.
Shared proof SHA-256
`347f512c7692d90a5c8258f88b2216ba15261f5cf270727965c1dd96314641fd`.

## Twenty turns and a hidden switch

One switch away from the rim can make a short repair possible where
arbitrarily many turns on the rim fail. The
[family and proof](../../../../lean/fourcolor-classical/compositional#twenty-turns-around-one-vacancy)
use four pictures and five rotations. The replay builds the annuli
independently, compares them with the Lean edge lists, checks the
short cycles, and reconstructs every component that can move any
rim site in the twenty pictures. It also checks the two singleton
changes and the final full colouring.

```sh
python3 -B tools/fourcolor/micromath/embedded/spin.py
python3 -B tools/fourcolor/micromath/embedded/spin.py --proofs "$MICROMATH" "$OUTPUT"
```

Use a fresh output directory for the second command. For each of
the four original pictures, group edges by the three partitions
of four colours into two pairs. A bit at a site indicates whether
it switches. On each nontrivial connected part the following are
equivalent for every assignment of these bits.

* The endpoint bits of every active edge agree.
* All sites in the part switch, or none do.

The same site variable occurs in every claim concerning that site.
Each edge occurs once per picture. The stream proves the conjunction
of the equivalences. It does not impose one simultaneous switch on
the four pictures. A one-site part needs no edge constraints.

| Vertices | Parts | Independent instructions | Shared instructions | Shared bytes | Shared zstd bytes |
|---:|---:|---:|---:|---:|---:|
| 92 | 67 | 2,072,279 | 39,916 | 388,858 | 282,679 |
| 212 | 227 | 10,424,805 | 77,293 | 764,237 | 545,927 |

The two producers use exactly the same Boolean challenge at each
size. The shared producer uses the [component joining law](loom.c).
Readback compares the formula with the actual edges and sites.
Replacing the first component's root by an outside variable breaks
the claim. Both checkers accept both proofs against their intended
challenge and reject the altered one. These counts concern the
component laws alone. Lean handles the arbitrary-length orbit and
the repair, and the geometric short-cycle checks use the Python
replay and the repeated-layer argument.

| Vertices | Challenge SHA-256 | Shared proof SHA-256 |
|---:|---|---|
| 92 | `8ed8230ce57e29b60b93fe16e0074053e3c48aa209f542bcfd3315e66cba8db1` | `475f3ac365e12519a13857d99d448babb77ff0ae8f67a99e7ce6eae532801305` |
| 212 | `cd4e4a3df97c763905fbff57843f980781b8d2e6f850dc3bf8c0a4688925e390` | `44edc6fd840ad4c0e3dafe04bc55ee3bc3b94fd9929687163075f034b405eb3f` |

## How many turns must be combined?

The [five-field construction](../../../lean/fourcolor-classical/compositional#five-individually-blocked-turns-give-a-colouring)
succeeds on the preceding tubes at every length. Here is why **no
linear combination of four or fewer of the twenty fields** can do
the same job. Arbitrary coefficients modulo three and arbitrary
support are allowed. A colouring by some other operation is outside
this lower bound.

Write c(s) for the total coefficient at repeated position s after
normalizing all the fields. There are four visits to each position.
The five central orientations are

    y(i) = c(i−2) + c(i−3) + c(i−4)    modulo three.

If all five values are nonzero, their sum is zero, so one differs
from the other four. Up to rotation, c is constant on {0,2} and
constant with a different value on {1,3,4}. To see this, the
indicator of {0,2} gives four equal values and one opposite.
Every position of the opposite value is attained by rotation.
The kernel consists of constant vectors, by subtracting consecutive
equations and stepping round the five-cycle by three.

* If both constants are nonzero, five fields are necessary.
* If only the pair has nonzero coefficients, the other three
  positions contain at most one cancelling pair of visits. Look at
  the two triangles below. Columns give the four signs at each
  position in visit order t = 12s + 5k modulo 20, for k = 0,1,2,3.
  Signs may be reversed throughout one row.

        triangle      0      1      2      3      4
        5,13,14      ++++   ++++   ----   -+-+   ----
        1,7,15       ++++   ----   ----   ++++   +-+-

  One row is constant at every position used. Its contributions
  from positions 0 and 2 cancel. Every other contribution is zero.
* If only the triple has nonzero coefficients, choose the overall
  sign so its coefficients are +1. One position may be represented
  by two visits with coefficients −1,−1. This also handles just
  three visits by taking the same visit twice. Call the four
  signs at a triangle a,b,c,d, with a,b at the doubled position.
  A cancellation occurs exactly when a+b=c+d as integers.
  For each of the three choices of doubled position the program
  finds 7,6,6 triangles respectively that force such an equality
  for every choice of visits. Each choice is fixed across all the
  triangles. This last finite step currently uses a computer.

The [generator](five_sum.py) reads the Lean graph and fields, checks
the normalized signs and verifies closure of the 25 cap rows under
the time shifts representing rotations. All the witnessing triangles
use vertices 1 through 90 on the fixed cap. Their edges and colours
are unchanged by adding bands. This input interpretation and the
two constant rows are checked in Python. Micromath proves the
central coefficient restriction, the four-to-one criterion, and
the three sets of equalities at all five placements. The Boolean
readback compares every projected test with direct integer arithmetic
on all 1,024 bit assignments. Lean proves the positive construction
for arbitrary length. The Micromath statement contains the finite
sign tests and does not include that induction.

```sh
python3 -B five_sum.py "$UM" "$B" "$DK" run-five-sum
```

The two proofs answer one identical challenge. The second uses
the three proofs at a single placement and derives the other twelve
by substitution. The window and vote laws are identical in both.

| Proof | Instructions | Bytes | zstd bytes |
|---|---:|---:|---:|
| Direct | 653,142 | 6,494,481 | 4,589,446 |
| Shared | 227,138 | 2,214,614 | 1,663,081 |

Both checkers accept both proofs. Removing an essential triangle
from the target or using the wrong projection in a substitution
is rejected. The 65.2% saving concerns this finite statement only.

* Challenge SHA-256 `bc3b195bb04369788f128877b996cb00ca4a5f453f3f91766b1f78fa2bc5d6e1`
* Direct proof SHA-256 `c181d17f7b3f9d2b44a95a6b0dd534e1f5ec08c48a3d18daf42309430701307b`
* Shared proof SHA-256 `c2f16f5fedc31bff9730ddaf87cc3091268a38a42e13af0e23d84d30f227a33f`

## The square identity for a pair of pentagons

The [one-opening obstruction](../../../lean/fourcolor-classical/compositional#when-all-twenty-turns-fail-together)
and the [two-opening identity](../../../lean/fourcolor-classical/compositional#two-neighbouring-pentagons-escape-every-square-test)
have different verification costs. Run the following in this directory.

```sh
python3 -B swirl.py
python3 -B coupled_square.py "$UM" "$B" "$DK" run-coupled-square
```

[The graph replay](swirl.py) reads the Lean graph, fields, sampling
sites and weights. It checks the spherical construction, short-cycle
conditions, entire twenty-position orbit, all 400 weighted products
and a successful repair leaving the orbit. Changing one sampled
orientation breaks the test. Lean proves the orbit and the obstruction
to every linear combination, including arbitrary repetitions.

[The Micromath challenge](coupled_square.py) uses ten Boolean inputs
at a single triangle. Each input is the square of one orientation.
Each block of five must have all ones or two cyclically consecutive
zeros with three ones. Let x,y say the respective blocks have zeros.
Write X,Y for the two block sums and D for the indicator of x or y.
Distinguish positions r,s in the two blocks. The challenge proves

    D − X − Y − r = D − X − Y − s = 1    modulo three

if and only if both r and s equal the indicator that the triangle
does not meet both centres. Indeed X = x−1, Y = y−1 and
D = x+y−xy. Geometric supply of the blocks and the bridge D,
and lifting the pointwise formula to arbitrary triangle weights,
are in Lean. The finite Micromath statement contains the equivalence
at all 25 placements. Readback tests the gates on every assignment.

| Proof of the same challenge | Instructions | Bytes | zstd bytes |
|---|---:|---:|---:|
| Direct, 25 proofs | 1,394,467 | 13,956,985 | 4,807,808 |
| One proof and 24 substitutions | 63,703 | 609,739 | 494,926 |

Both streams pass both checkers. Requiring agreement at just one end
in the premise, or breaking one projection, is rejected. The 95.4%
instruction saving applies only to this finite statement. The two
streams are separate from the complete Four Colour proof.

* Challenge SHA-256 `daa107d2ea78ffd8f4c6c89bd41e46331fbbdc667afcb1c8602253c7e6d0045d`
* Direct proof SHA-256 `698301a3a763f1494d0de14e8eb79d1247956c872e56876e08bcda64b3946510`
* Shared proof SHA-256 `b5986ab00db9aafb7ffaa896221bf19beb726b9f5941495953129b008c990e54`

## Two proposals and one exception

A useful [colouring rule](../../../lean/fourcolor-classical/compositional#when-two-proposals-suffice-and-where-to-make-an-exception)
lets every vertex choose between two proper exterior colourings.
Here is a limit on the rule and a way around it.

```sh
python3 -B weave_tube.py
python3 -B weave_laws.py "$UM" "$B" "$DK" run-weave
```

[The graph program](weave_tube.py) gives a sphere with two
adjacent degree-five vertices 59 and 60. Removing them leaves
rim 0 to 5. Their neighbour lists on the rim are 0123 and 3450.
The two centres must receive distinct colours. In the following
diagram each capital denotes a ring of nine vertices.

```text
59   (60 0 1 2 3)   4..12   13..21   22..30   A   (B A)^n   B   C   58
                                            31..39       40..48 49..57
```

Here n is any nonnegative integer. Around the first annulus advance
by 1,1,2,2,3 in order. Across each ordinary annulus connect site i
on the left to i and i+1 on the right, modulo nine. For every B to
A seam use the reverse of the A to B incidence. Both poles see their
whole adjacent ring. This triangulates a sphere. Each added pair
contributes eighteen degree-six sites, giving 61 + 18n vertices.
There are sixteen fives, one seven, one nine and otherwise sixes.
The short-cycle checks in the program concern the 61-vertex base.

**Six starts.** Use the two exterior strings FIRST and OTHER and
the two one-component responses from each. In order the rim words are

```text
012012    212010    012102
012021    212021    012121
```

The program verifies a route from the first row to the second up
to colour names. Fold every copy of A and B back onto the original
two rows. Every edge goes to an edge. Pulling back an exchange
therefore switches a union of whole components. For the four
responses and the two-step solution below the program checks more.
Every selected site in a repeated row connects inside its A B pair
to a selected crossing edge. Following such an edge out and back
into the next copy connects the two lifts of its endpoint. The
path to that edge can be retraced in the next copy. Since every
base edge is represented, these lifts form a single component.

**What fails.** Choose any two of the six starts, even the same one
twice. Rename their colours independently. No choice between the two
colours at **each individual site** can restore both centres. This
includes any single Kempe switch from one of the six starts, which
mixes that colouring with a global transposition. It makes no claim
about other starts in their class.

**Why every length fails.** A common permutation can be cancelled,
and exchanging the proposals inverts the relative permutation. There
are 21 × 24 = 504 alignments. Mark a site when it takes the first
proposal. An edge i j with first(i) = second(j) gives the implication
“mark i forces mark j”. The program finds a small list of such
implications, possibly along paths, on the nine sites of A.

1. The end A B C 58 enforces the list.
2. In A B A′, the list on A′ implies the same list on A.
3. On 0 through 39, the list on A rules out every mixture and
   every choice of distinct centre colours.

Induction from the right proves the claim. In 462 alignments the
list is empty. In 22 one implication suffices and in 20 two suffice.
Checking a list only needs directed reachability, including the
already established arrows on A′. There is no bound on path length.

**What works.** Take FIRST and rename OTHER by (2,1,3,0) in image
order. Give 59 and 60 the colours 3 and 1. Use 3 at site 21, where
neither proposal gives 3. Forbid 3 at all its neighbours and follow
the remaining forced choices. The program checks every edge. Pull
this colouring back through the fold. Site 21 has a single copy,
so the cost is exactly one at every length. A different solution
uses two whole switches from FIRST, first by difference 2 at site 1,
then by 3 at site 2, and gives the centres 2 and 1.

**Verification.** [The Micromath replay](weave_laws.py) proves the
three finite implications above. The first nine bits select the
alignment. Four bits encode the two centre colours and up to forty
bits choose the proposals on each piece. The reader checks every
conjunct of the serialized statements on its full set of inputs.
Dedukti checks the join. The stock and independent checkers accept
**2,388,386 instructions**, 32,982,202 bytes raw and 17,639,211 at
zstd level 3. Both reject a target omitting the head's relay
assumptions and a proof with a broken join. The graph, positive
witnesses, symmetry reduction and interpretation of the induction
are separate from this Boolean check. This example contributes no
instructions to the complete Four Colour proof.

* Challenge SHA-256 `c732e8aa965997faf37782ac8ee79283a2df75f2c2b15fb30d4b4fcc20bd6c2c`
* Proof SHA-256 `dc3e61784e28dafe195759f51305a8323f9cb546bc7797ca565e84d60c7514e3`

## Two collections on six sites

The [six-site argument](../../../lean/fourcolor-classical/compositional#two-different-triangle-collections-can-force-one-repair)
lets two different exterior fields use different triangles to
achieve the same nonzero boundary counts.

```sh
python3 -B paired_ribbon.py
python3 -B paired_ribbon_laws.py "$UM" "$B" "$DK" run-pair
```

[The graph replay](paired_ribbon.py) checks one 22-vertex sphere
with minimum degree five. Remove the adjacent vertices 20 and 21.
For rim words 012012 and 012021, choose the following triples in
the respective exteriors. Each triple avoids colour 3.

```text
    1  2  8        0  1  6
    4  5 16        0  5  6
    8  9 15        2  3 10
    9 15 16        3  4 10
```

The odd counts in each column are at sites 1, 2, 4 and 5. Using
only triangles available in both fields leaves no nonzero rim sum.
Neither field admits a nonzero sum supported on just one of the
two four-site arcs. Switching the component in colours 2 and 3
through site 2 permits centre colours 2 and 3.

A second example on this sphere admits that exit only from the
first field. A third has no one-switch exit from either field
and no common nonzero boundary sum to start with. Prepare the
first field by switching 0 and 3 at {8,14}, the other by switching
2 and 3 at {6,11}. The program checks whole components, the two
columns above, and restoration from the first prepared field.
The second still cannot finish in one switch.

[Micromath](paired_ribbon_laws.py) checks the corrected value at
each rim site and the decomposition of every six-bit target over
the two-element field. The script reads back the intermediate
values and the constraints on all ten-bit inputs. Dedukti checks
the join. Both checkers accept **61,499 instructions**, 585,718
bytes raw and 436,422 bytes at zstd level 3. Both reject a target
missing the right correction and a broken join. The geometry,
arbitrary groups and existential choice of field are in Lean.
This small proof is separate from the complete classical replay.

* Challenge SHA-256 `0be25031de28906be8e175c7b8b5211c9e40de2af58d114c732e5f61f2c9067b`
* Proof SHA-256 `44c1337b55ee29e9a9474645dfc75478a9524937ce4c91776e12d7429e203168`

## Parity on triangles

The [hand argument](../../../lean/fourcolor-classical/compositional#when-counting-triangles-gives-a-repair)
gives an odd-count test on any number of triangles. Their order
is immaterial. A single shared switch decision can also prepare
several triangles at once.

```sh
python3 -B ribbon_signal.py
python3 -B signal_laws.py "$UM" "$B" "$DK" run-signal
```

[The graph replay](ribbon_signal.py) checks complete exterior fields,
actual connected components and the restored colourings.

* On 92, 122 and 227 vertices, nine triangles leave odd counts at
  sites 3, 4 and 5. No rim neighbour can change alone. Ordinary
  propagation from an edge fails and no single switch finishes.
  The latter two spheres use the same nine triples. The word
  02103 goes through 12103 to 10103 on both, but the components
  contain 28 and 15 sites on one, 27 and 67 on the other.
* On two openings reading 02013, no parity test initially works.
  To clear four triangles of colour one, switch the component
  through site nine in colours one and three. Its size is two
  on 72 vertices and eighteen on 92 vertices. The same four
  triangles now leave odd counts at sites one and three.
* On 30120, even allowing a preparation that fixes the rim misses
  a two-switch repair. The program eliminates all non-rim columns
  over the two-element field. Across all three singleton colours,
  all three partner colours and all relevant component choices
  it finds no nonzero boundary sum in 30 tests, including identity
  choices. The two switches 30120 → 10320 → 20320 do work. The
  first changes the rim. This tests the limits of a particular
  sufficient condition.

[Micromath](signal_laws.py) checks the finite laws for one triangle,
the two boundary corrections over the two-element field and the
conflict test for two sets of requests on a common component. The
script reads the serialized gates on all ten-bit inputs. Dedukti
checks the joins. Both checkers accept **78,695 instructions**,
749,906 bytes raw and 544,044 bytes at zstd level 3. Both reject
a target allowing independent decisions on a shared component
and a broken join. The arbitrary group argument, geometric supply
of the three fields under failed repair and reconstruction use
Lean. The complete proof stream is measured separately.

* Challenge SHA-256 `015319ee65c240a5b26720eb6746eecb1e65930e67390f6125330eb20a8a28a2`
* Proof SHA-256 `e4a6414a5c02902bcccf8f492509f739354233a059b5ad0611d9a82607a68fa0`

## Two switches at an open pentagon

[The Lean argument](../../../lean/fourcolor-classical/compositional#when-a-free-neighbour-suffices)
uses a triangle whose three corners all avoid one designated colour.
Two agreed colours force agreement at the third corner.

```sh
python3 -B ribbon.py
python3 -B ribbon_laws.py "$UM" "$B" "$DK" run-ribbon
```

[The graph replay](ribbon.py) uses two colourings of the same
92-vertex sphere with its centre removed. Both are program checks.

* On 02013 no single component switch frees a colour. Changing site
  one alone gives 12013. A switch on 25 sites then gives 12313,
  freeing zero. Three triangles around site one certify the test.
* On 21310 no rim site can change alone. Fourteen triangles avoiding
  zero link the first edge to the last. A three-site switch gives
  21010 and the centre takes three.

[The Micromath proof](ribbon_laws.py) checks propagation across one
triangle, disagreement at the two changed ends, and uniqueness of
the available colour on a full rim. The script reads the serialized
constraints back on all ten-bit inputs. Dedukti checks the joins.
The combined proof has **54,441 instructions**, 516,593 bytes raw
and 363,287 bytes at zstd level 3. Both checkers accept it and
reject allowing the fourth colour at one tip or duplicating a
join operand. The induction, geometry and actual component moves
are in Lean. These finite laws are separate from the complete
Four Colour proof.

* Challenge SHA-256 `9d815a002e9b698f5e73d23d95f9b8ac77a4a3e17c443897334b80d720c11c9d`
* Proof SHA-256 `8653d3320fb554bbab5683fbac09ce0d77e65e8033b7fa2fe5db2191c8c38fa1`

## Two parities and a choice of correction

The [period argument](../../../lean/fourcolor-classical/compositional#why-a-corrected-turn-needs-twenty-positions)
gives an obstruction to a short return at a pentagon. Run

```sh
python3 -B pulse.py
python3 -B pulse_laws.py "$UM" "$B" "$DK" run-pulse
```

[The graph test](pulse.py) constructs two triangulated spheres from
annuli, checks short cycles and works with whole connected components
on the exterior of site 0. Rank A,C,B,D as 0,1,2,3. Exchanging a
component toggles its low bit. Subtracting one modulo four then
puts the new rim into the original naming convention. Ignore the
colour at site 0 until filling it.

The first choice starts with the AC component at the first A. Add
everything cut off by it from the intervening B, working without
site 0. The second choice starts with the AC component at the
second A, does the same enlargement, then takes symmetric difference
with the entire set of AC sites. The second choice can use more
than one hidden component. The program checks all the affected
components and the proper colouring after each exchange.

* On the 72-site sphere the first choice follows the corrected
  turn for twenty steps and repeats. There is no single finishing
  switch on any of those twenty openings. On the second step the
  chosen correction is {37,52}. Switching {7,8}, {40,55,66} or
  {43,58} instead enables a finishing switch in each case.
* On the 92-site sphere the second choice repeats after twenty
  turns, again with no single finishing switch anywhere on the loop.
  On either sphere changing the choice at the start permits a
  finishing switch.

[The Micromath proof](pulse_laws.py) checks three Boolean laws.

1. For a proper edge, selection must agree across an edge of the
   chosen pair. The downhill comparison flips just on selected
   internal edges. Reranking flips the comparison just on edges
   incident with rank zero.
2. Given the two sign relations, odd total switch parity and the
   reranking count, the two bits add one modulo four.
3. For every initial pair of bits and every one-hot port, the first
   return of the combined clock is at twenty.

The script reads the serialized challenge and checks the gates on
all inputs. Both proof checkers accept the linked **85,923
instructions**, 814,291 raw bytes and 597,907 bytes at zstd level
3. Both reject dropping the whole-component condition and duplicating
an operand in the final join. Dedukti checks the typed joins.
Lean supplies the geometric counts and the arbitrary-length
induction. The two graph replays are separate from the Boolean
proof and from the complete Four Colour certificate.

* Challenge SHA-256 `f59c191d3261f2fd2b8c2502af3b1902b57b84a992f98ab0bd327264ad6bc3cf`
* Proof SHA-256 `c2e5bc364c5880b737974efb99a71058dcf6286f92d3ad48dbace3ececd501df`

## Two cuts and the three-input obstruction

The [repair theorem](../../../lean/fourcolor-classical/compositional#keeping-the-right-cycles-of-a-blocked-turn)
uses selection along whole cycles. The following pair of runs tests
the geometry and checks the resulting algebraic laws.

```sh
python3 -B strand.py
python3 -B strand_laws.py "$UM" "$B" "$DK" run-strand
```

[The graph program](strand.py) reads the cuts, the reference sphere
and the tubes at lengths zero and one from the Lean definitions.
It computes the actual nonzero components and integrates their sum.
The result agrees at every vertex with the two overlapping changes
proved in Lean for the reference and for arbitrary tube length.

The negative test has its own sphere. Grow seven annuli by the words
2, 12, 210, 111, 201, 111, 110. Use the same indexing as in
[the weighted test](swirl.py) with a ten-site last ring and no diagonal
flip. The script checks sphere growth, short cycles, all twenty
single-rim positions and the two possible turns at each. It also checks
a successful four-turn combination and restores all 102 vertex colours.

#### Finite obstruction

Allow a different ternary coefficient for every cycle of each turn.
The linear form at a triangle is the sum of those coefficients times
the corresponding orientations. Every such form must be nonzero.
The 1,140 triples of distinct turns suffice to test all sums with
at most three inputs since coefficients may vanish.

* Four turns rotate the graph by three sectors. The trits and whole
  components transform by the same rotation. This leaves 228 triples.
* 52 triples vanish at a site independently of the coefficients.
  For each other triple, find a small set of required forms.
  The program uses A,B,A+B nonzero to eliminate A−B. At most seven
  eliminations expose a line of four forms that cannot all be nonzero.
* Use an independent subset of the original required forms as coordinates.
  Their values must be signs. The program expands each remaining form
  in this basis and checks the coefficient vector back against the
  original row. Forgetting the unused sites can only make success easier.
  There are 33 distinct resulting systems, each of rank at most ten.

[The proof producer](strand_laws.py) proves all 33 obstructions on
arbitrary signs. It also proves the local equivalence between a zero
merged orientation and one of the four forbidden joint choices. Each
trit is a difference of two bits. Readback tests every linear form,
the local wires and the whole challenge on all 1,024 assignments.
Graph construction, extraction of forms and the change of basis are
program checks outside Micromath. The general correspondence of two
cuts with a compatible repair on a sphere is proved in Lean.

The linked stock proof uses **461,506 instructions**, 4,580,976 raw
bytes and 2,984,007 bytes with zstd level 3. Both checkers accept it
and reject a missing line constraint and a duplicated operand in
the last join. Dedukti also rejects a duplicated first branch.
This proof is separate from the complete Four Colour certificate.

* Challenge SHA-256 `d6f4ec94ab3211af122b355d718b5b8da21275cb7131a1d9d615c4100fc42d56`
* Proof SHA-256 `f4e1bbf00f8a7e42eea3281d47e093bcaca2cd5801b30f5a6e7c0e4366fa79ac`

## Opposite comparisons on a hexagon

The [two supply tests](../../../lean/fourcolor-classical/compositional#colouring-many-triangular-holes-by-opposite-comparisons)
fill all the triangles of degree five at once. Run

```sh
python3 -B hex_packing.py
python3 -B turn_laws.py "$UM" "$B" "$DK" run-turn
```

[The graph program](hex_packing.py) constructs two types of spheres,
checks them by growing a disk, recognises the holes from degrees and
reads the final colouring back against every edge. It checks the short
cycles as in [the exchange examples](port_surface.py).

| Construction | Vertices | Degree at least seven | Holes | Pass local flag test | Filled together |
|---|---:|---:|---:|---:|---:|
| Two poles, n=5 | 52 | 12 | 10 | 10 | 10 |
| Two poles, n=8 | 82 | 18 | 16 | 16 | 16 |
| Four bands | 72 | 18 | 14 | 6 | 14 |
| Six bands | 102 | 28 | 20 | 12 | 20 |

**Two poles.** Start with a cycle of 2n sites. On one side use
every other site, on the second side use the rest. On either side
put an inner ring alternating p and v around a pole. Below each p
put an adjacent pair of new vertices. They close the triangle with
p, touch the two nearest v sites respectively and meet consecutive
edges of the outside cycle. Each pair sees its common middle site
and has one single contact at each end of the two-edge interval.
The latter two sites are double contacts from the other side.
The pole is only a single contact. Thus every triangle passes the
flag test. For n at least five the poles have degree 2n, the cycle
sites seven, the v sites six and the rest five.

**Bands.** On each ring of six, write the sites A₀ B₀ A₁ B₁ A₂ B₂.
Join Aⱼ to the next ring's Bⱼ. Close both ends by hexagons. Each
hexagonal region gets its own choice of A or B singles and a triangle
of degree-five vertices. Within the bands use opposite comparisons
between successive rings, joining Aⱼ₊₁ to the next Aⱼ₊₁ and Bⱼ to
the next Bⱼ, for j modulo three. On the first cap compare A₀ to A₁
and B₁ to B₂. On the last compare A₁ to A₂ and B₂ to B₀. On each
side three paths are joined into a tree. Any requested differences
can be propagated from one root. This argument works for any length.
The four graph replays are finite tests of the constructions.

**Micromath scope.** [The four laws](turn_laws.py) check necessity of
opposite comparisons, an explicit filling, the flag test with a
constant double bit, and cancellation of the six edge products when
one B pair agrees. Necessity normalises the first outside bit of each
palette to zero by renaming its colours. The emitted wires are read
back on all 1,024 inputs to the common interface. Both checkers accept
the joined proof and reject dropping the shared comparison or breaking
the final substitution. It takes 92,589 instructions and 878,498 bytes.
The graph recognition, arbitrary-size assembly and incidence argument
are Lean results. These local laws are separate from the complete
Micromath stream.

```text
challenge.umd  fd4ead573abdbb1040c27a318df0c7b9c7909bda1f0ae62909ed5781275fdf60
all.ump        aa3f675f563ac7fe67a762f43b5a89bff7e91c207360df491334b594acc2c708
```

## Two independent palette tests

[The Lean theorem](../../../lean/fourcolor-classical/compositional#two-independent-palette-tests-suffice)
allows any number of pair and triangle openings, including shared
rim sites. Each palette gets a single assignment. The initial pair
of assignments may select different positions. A planar interval cut
resolves the disagreements.

```sh
python3 -B opposite_pair.py
python3 -B opposite_belt.py
python3 -B opposite_laws.py "$UM" "$B" "$DK" run-opposite
```

[Two pairs in a 22-vertex sphere](opposite_pair.py) use the
[earlier plantri example](paired_ribbon.py). In order a,b,c and i,j,k
the two rims have triples

```text
20,21     3  1  5       0  4   2
11, 6     5 12  1       7  0  18
```

In one palette assignment, 3–10–16–5 forces 3 and 5 to have
different second bits. The path 1–8–14–19–12 forces 1 and 12
to have the same second bit. The first opening requires 3 to
match 1 or 5. The second requires 5 to match 12 or 1. This would
make 3 and 5 both match 1. Each opening separately is feasible.

Change the palettes and there is a solution. On the first side
two openings touch just two components, so the strict count is
insufficient. The new proposals disagree on the second opening.
Interchanging the colours on the component consisting of site 18
alone reconciles both. One complete answer in site order is
`1010302120232313121032`.

[Mixed belts](opposite_belt.py) have an elementary construction for
any positive n. Use the preceding three-column belt with end caps and
rows L (OP)ⁿ R. L and R use triples with different private palettes.
P uses two adjacent pentagons. O uses four ordinary triangles, with
two ears and a diagonal. The belt has 18n+42 vertices and 3n+8
openings. The program checks all edges, builds a disk face by face,
checks the short cycles and reconstructs the complete colouring for
n = 1 and 5.

On one side take vertical edges in every band. On the other side
take the other inter-row comparison in every opening. This shifts
columns by one in each of n+2 bands. It leaves them fixed in the
ordinary bands. Each side gives three paths. Use two different joins
between paths on its two caps, so both comparison graphs are trees.
The two selections differ at every opening. Propagate bits down
each tree. The 60- and 132-vertex examples have 6 and 10 openings
respectively where the resulting proposals share no working
position at all. For this family a direct solution is to propagate
down the vertical tree on the second side as well. The planar cut
argument also applies without a specified tree.

[Micromath](opposite_laws.py) checks four statements. The first two
read the exact joint test for a pair of adjacent pentagons and
construct the two centre colours. The third checks the cut at
one disputed gap. Either the selected comparison changes on one
side or both alternative comparisons change on the other. The
fourth corrects a missed bit difference while keeping a second
prescribed difference. All wires are read back on the common
ten-bit input. Both checkers accept the joined proof and reject
a version permitting extra jumps and a broken final substitution.
There are 76,655 instructions, 726,695 raw bytes and 503,960 bytes
with Zstandard. This is a separate proof of the local rules.
The sphere and arbitrary-size reconciliation are proved in Lean.

```text
challenge.umd  315b924c02ddc5ffdc35a721c89af9b292a24e2cab64a8110fcce6f4ae9fe70f
all.ump        25361aaf00336d49b78f4957eac1bd0ba74b24e6889dd02c141f15c2f386cb98
```

## Two paths of pentagons

[The Lean argument](../../../lean/fourcolor-classical/compositional#two-triangle-transversals-through-all-the-pentagons)
uses two separate assignments. Each gives a palette bit at every
vertex and a shade on just one palette. Neither palette can fill
a triangle. The assignments need agree on the palette only outside
the degree-five vertices. On triangle-free disagreements the result
preserves **every** agreed palette bit.

[An example with two independent lengths](pentagon_paths.py)
shows why choosing just one input can fail. Let a,b be positive.
Take two cycles X,Y of length n = 2a + 2b + 8. Join each Yᵢ to Xᵢ
and Xᵢ₊₁, cap X with the north pole N and Y with the south pole S.
Subscripts begin at zero and wrap around. In the following words
parentheses with an exponent mean repetition.

```text
             X                       Y                     N S
zeros     (01)^a 1011 (01)^b 1011   (10)^a 0100 (10)^b 1000  0 1
ones      (10)^a 1011 (10)^b 1011   (10)^a 0100 (10)^b 1000  0 1
merged    (01)^a 1011 (10)^b 1011   (10)^a 0100 (10)^b 1000  0 1
```

The script gives the two input shadings and both output shadings
as repeated words and checks all edges. The **palette** of the
output is forced if the agreements are fixed.

* Inside either variable run of X two consecutive zeros would give
  a zero triangle with N. Two consecutive ones at i,i+1 would give
  a one triangle with Yᵢ if it is one. If Yᵢ is zero, the detour
  from Xᵢ through Yᵢ₋₁,S,Yᵢ₊₁ to Xᵢ₊₁ instead closes a one
  five-cycle. Neither odd cycle admits two shades.
* At the last site u of the first run, the path Yᵤ,Yᵤ₊₁,Xᵤ₊₂,N
  consists of zeros and closes with Xᵤ. Therefore Xᵤ is one.
  At the last site v of the second, the path Yᵥ₋₁,S,Yᵥ₊₁,Xᵥ₊₁
  consists of ones and closes with Xᵥ. Therefore Xᵥ is zero.

Alternation forces the whole first run from the first input and
the whole second run from the second. The output differs on 2b
sites from the first proposal and 2a sites from the second. This
is a distance bound with fixed agreements. It gives no lower bound
on the size of one step in a long sequence. The script checks
26, 38 and 102 vertex examples, including the two forcing paths.

```sh
python3 -B pentagon_paths.py
python3 -B pentagon_path_laws.py "$UM" "$B" "$DK" run-paths
```

[Micromath](pentagon_path_laws.py) checks the shade choice and
orientation at a middle and the two possible comparisons at a tip.
At a middle the marked neighbours occupy positions 0 and 2 before
rotation. At a tip a cut enters between positions 1 and 2 and changes
side at most once elsewhere. All ten input bits, the tests and
the selected signals are read back on all assignments. The two
proofs below answer the very same challenge. The second proves the
two laws once, uses eight rotations and includes 1,510 linking
instructions. Both checkers accept both streams and reject a
missing edge constraint and a wrong final projection.

| Check | Instructions | Bytes | Zstandard bytes |
|---|---:|---:|---:|
| Ten proofs | 188,694 | 1,825,502 | 698,965 |
| Two proofs and eight substitutions | 39,346 | 372,945 | 268,475 |

```text
challenge.umd   ad758f823cd35c0a09533a438cf74fc9eebb1a8f7f1134adf4c4ab4bffc9e6c1
direct/all.ump  e7053859356417045e45df2e47574ebc792fee0d4010c9d9960eae447c2be2b6
shared/all.ump  aa539de448f332de1e3afe75dbd22b97fe530cd5f6e756a0cf441ee0c53c253f
```

The arbitrary-length assembly, existence of the separating cut
and transfer to signed matchings remain in Lean. These finite
proofs are separate from the complete classical proof.

## The distant chain

[This example](pentagon_relay.py) uses the sphere of
[the two-proposal obstruction](weave_tube.py). The instruction
below checks the base and two extensions. The length argument is
given here. The geometric family is independent of the Boolean
Micromath check.

```sh
python3 -B pentagon_relay.py
python3 -B pentagon_relay_laws.py "$UM" "$B" "$DK" run-relay
```

The two initial fields FIRST and OTHER take colour 3 at x = 59
and y = 60. The edge xy is the sole fault. Put 3 and a companion
in box 1. Ask for a proper colouring which keeps the initial box
on every site of degree at least six. In a triangle two equal
bits force the third, and an odd cycle in one box is impossible.

* With FIRST and companion 1, the forced 1-cycle is
  `x 1 6 15 14 4 y` closed by yx. With companion 2 it is
  `x 2 10 11 12 13 14 5 y`. Even the excluded companion 0
  fails at `3 x y`. The script lists the forcing triangles.
* With OTHER and companion 1 only sites 49 and 51 through 57
  are left after the initial triangle deductions. If 49 is one,
  then 51 is zero by `40 41 51 58 49`. Also 52 is zero by
  `1 x y 5 14 23 32 41 40 49 58 52 43 34 25 16 7`. This
  contradicts the triangle on 42, 51 and 52. Hence 49 is zero.
  The forced alternation back from 57 to 51 changes **all eight**
  bits along a single path.
* Drop the departing tip 49 and the fault from the old box 1.
  The new posts 41 and 58 belong to the components of y and x
  respectively and have different shades. The
  [three tests](../../../../lean/fourcolor-classical/compositional#three-connectivity-checks-for-exchanging-a-string-of-pentagons)
  pass. The complete colouring below verifies possibility directly.
  Its low bit is the final box.

```text
2102 030323101 212101023 030323231 (212101010 130323232)^(k+1) 021210101 331
```

Insert k extra copies of the pair of rows between 31 and 48 by
folding the band back and forth. Labels 40 and above in the last
occurrence shift by 18k. This gives a sphere with 61 + 18k vertices.
Each inserted band is a reflected or translated copy of the same
triangulated annulus. Each new site has two neighbours on its row
and two on each adjacent row. The displayed colouring works because
every new pair of neighbouring rows is a copy in one of the two
orders with the same edges. The longer odd cycle follows columns
1 and 3 of the nine-site rows down and back, gaining 4k edges.
The other witnesses stay at their respective ends. Every route
from the fault to the changed row crosses all 6+2k bands and the
first column attains that distance.

The two exterior fields are connected by genuine two-colour
switches and a renaming. Under the fold the inverse image of a
component is a union of components, as any continuing edge would
map to a continuing edge downstairs. Switch the pieces of the
inverse image successively. Switching preserves the two-colour
vertex set, so this procedure lifts the nine base switches.

The distance claim requires the restriction on the high bits.
There is also a short solution without it. Open xy in FIRST and
switch the inverse image of the 0,3 component through site 0.
The 0,2 component of y is now just `y 5 6 7`. Its neighbourhood
is unchanged by every insertion. Switching it restores xy.

### Checking the component law

[Micromath](pentagon_relay_laws.py) takes four arbitrary two-bit
component names and the two old post shades. Four names suffice
because only four sites are queried. For each of six assignments
of the fault pair, the three tests are equivalent to existence of
compatible component bits. Complementing all bits normalizes those
at the fault to 0 and 1. There are then just two choices at the
first post, each determining the second. The readback independently
tries all 16 component assignments for each of the 1,024 inputs.

| Proof of the same six statements | Instructions | Bytes | Zstandard bytes |
|---|---:|---:|---:|
| Direct | 171,353 | 1,644,943 | 788,159 |
| One proof and five substitutions | 30,916 | 293,060 | 217,692 |

The latter count includes 1,070 linking instructions. Both
checkers accept the streams and reject the missing anchoring
condition and an incorrect projection. This is a local saving.
The reduction to four queried components is proved in Lean.

```text
challenge.umd   99bdc19f35f0491488b5286779ce90fe07d978e0c6926ed6b07a524a661caec7
direct/all.ump  1c56f03e9eab47c2664fe2a0c5cf703ab4bc2cbfb51246f38dbfdefff1cc472f
shared/all.ump  7507fa5a9e8a56f8cacc9b741d25e065b9654c3d4b28e30d07dbba05e3c8bf6d
```

## Branching overlaps

On a circle of neighbours mark some nonconsecutive sites. Require
opposite bits at the ends of every unmarked edge. A turn is a mark
whose immediate neighbours have different bits. The number of
turns has the parity of the circle size. [Lean proves the general
law](../../../../lean/fourcolor-classical/MettapediaFourColor/HexTurnFlanks.lean).
This test detects collisions of paths at a common vertex.

### How three Boolean rules prove six complete circuits

Write b for the bit at the current position. Carry b unchanged
except when the site is marked and its bit equals the preceding
bit. In that case carry its complement. For each step set the
increment to 1 unless this site is a turn.

1. The carry changes exactly when the increment is 1. This uses
   only three successive bits and two consecutive mark flags.
2. Join arcs with a common carry. Their increments add modulo two.
3. When the last arc returns to the initial carry, the total
   increment is zero. This says the number of non-turns is even.

The [circuit proof](flank_laws.py) instantiates the three rules 54
times and makes 34 applications, sharing some initial intervals
across lengths. [Deduce](deduce.py) takes proofs of A, B and
`not (Z and (A and B))` and derives `not Z` by substitution.
All intermediate uses are checked in the ordinary stream. The
final challenge requests the six closed statements. Merely checking
the individual step formulas would leave the joins unproved.

| Same statements, lengths 5 to 10 | Instructions | Bytes | Zstandard bytes |
|---|---:|---:|---:|
| Direct | 442,721 | 4,408,989 | 3,304,685 |
| Three rules and their applications | 47,694 | 450,000 | 322,488 |

The second count includes 6,756 linking instructions. The readback
checks every input word, each carry and the exact local guards.
Both checkers reject a changed conclusion, a wrong projection and
a duplicated premise substituted for the other. The instruction
saving of 89.2% applies to these six theorems alone.

```text
challenge.umd   21a22f7f740e42d278def0ce317fac998bbb13423fcdc2f24e8305416569ed73
direct/all.ump  7827cccdb069b942f7e172d9f264f7ed68c95098cda7faf00c3babab622eb575
shared/all.ump  6285bc8416cbfd8b4943728b2f4456eaa289cb4a1843d03eadb87be89088675c
```

### The two choices can both fail

[The geometric replay](branch_cases.py) uses a modified version
of the distant chain. Flip edge 15–16 to 6–25. For each inserted
pair of rows flip 31–41 to 32–40, shifted by 18 times the pair
index. There are 61 + 18k vertices and 4 + 2k vertices above
degree six. The program rebuilds and checks each requested
sphere, the small cuts, five disjoint pairs of touching pentagons
and the absence of four-pentagon diamonds and 5–6–6–5 diamonds
with a shared 6–6 edge. These are selected geometric hypotheses.
The examples make no assumption of minimal noncolourability.

Use labels of the initial sphere, shifting the final vertices to
their last occurrence. The only conflict in START is the edge
59–60. Put colours 0 and 2 in palette 1. For the other proposal
change bits at 4, 12 and 60. The two transversals overlap at 4
and leave gaps at 12 and 60. Both proposals are valid for their
respective sides. Release the bit at 4 and every bit at a
pentagon. Keep just the remaining high-degree bits.

| Bit at 4 | Forced odd circuit | Palette |
|---|---|---:|
| 0 | 2 9 19 28 27 17 7 6 5 60 59 | 1 |
| 1 | 3 10 20 21 12 | 0 |

In the first row the equal pairs 1–8, 3–4, 5–6, 8–18 and 0–1
force 7, 60, 0, 9 and 59 in that order. In the second row just
4–13 forces 12. Every other bit on these circuits is fixed.
Thus even arbitrary recolouring within the prescribed palettes
fails. This refutes the proposed unrestricted overlap at one six.

### A successful change on the same map

Open 59–60 and exchange colours 0 and 1 on their entire component
through site 0. Both ends of the fault move together. Name the
new faulty palette 1, now containing 1 and 3. Releasing all
pentagons alone still fails. The pairs 1–6, 2–3, 5–0 and 24–25
force 0, 59, 60 and 15, giving the first circuit below.

A second proposal turns both edges 15–25 and 53–54. Their
flanks have different bits, so with the common exterior fixed
each pair must turn together. The two pairs need opposite choices.

| Decision | Circuit which forbids it |
|---|---|
| Keep 15–25 | 1 59 60 4 14 15 6 in palette 1 |
| Turn 53–54 | 45 54 58 56 46 in palette 0 |

Turning just 15–25 succeeds. Vertex 25 has degree seven. FINAL
gives all four colours on the base vertices, with the upper bit
recording the palette. The assignments pull back along the row
fold. The extra diagonal projects to 32–40, whose endpoint
palettes differ in both experiments. All forced circuits stay
in the fixed end regions.

For another example the program caps an antiprism with two
rings of length 2m. One pole belongs to both sets. On the first
ring every even site is a gap and every odd site has bit 0. On
the second ring every even site is shared and every odd site
has bit 1. The opposite pole has bit 0. Each gap lies between
the first pole and a shared site of the second ring. This gives
m branches at one pole with no competing gap ends.

Run from this directory using the same four arguments as the
other Boolean replays.

```sh
python3 branch_cases.py 0 1 4 5 7
python3 flank_laws.py "$UM" "$CURRICULUM" "$DK" "$OUTPUT"
```

The Python checks concern explicit graphs and colourings. The
general reconciliation, forcing and parity proofs are in Lean.
The Micromath measurement concerns the Boolean circuit laws.

## Closed walks of binary counts

A pentagon has a load, four times the number of fields with a
specified single edge fault in one exterior class. On a directed
return every load would have to be at least as large as the
previous one, with a strict increase somewhere. The contradiction
has a short proof by binary addition.

[Four Boolean laws](count_cycles.py) prove a cell, concatenate two
paths, close a row and stack two rows. A state bit is true for one.
An increment or carry wire is true for zero, so a conjunction says
the entire interval is clear. A row is closed by feeding its first
state bit to its final output. Each row uses the actual output
carries from the preceding row. With no overflow, every increment
and every initial carry must be zero.

The comparison uses pairs (number of links, number of digits)
`(2,1) (2,8) (3,5) (4,4) (5,5) (6,4) (7,3) (9,2)`.
Each path proves exactly the same combined challenge. Direct proofs
handle the eight circuits separately. The shared stream proves the
four laws once with 266 specializations and 129 applications. The
[common proof driver](apply_laws.py) also runs the earlier flank
comparison, whose shared proof has the same digest as before.

| Proof | Instructions | Raw bytes | Zstd bytes |
|---|---:|---:|---:|
| Eight separate derivations | 637,325 | 8,503,362 | 4,452,973 |
| Four laws with all uses | 66,418 | 805,295 | 494,830 |

The shared total includes 33,113 instructions for linking. The
89.6% instruction saving concerns the arithmetic circuits alone.
The [Lean proof](../../../../lean/fourcolor-classical/compositional#a-closed-walk-cannot-hide-a-positive-increment)
covers arbitrary widths, graph counts, the no-overflow bound and
the application to a supplied return. The two systems prove these
claims separately.

The reader checks the actual challenge trees, each addition truth
table, all wires between cells and the top and bottom conditions.
Both checkers accept the derived proof and reject it against a
challenge missing the top condition. With no top condition, all
state bits can be zero while every increment bit and carry is one.
Controls with a wrong projection and a wrong second premise also fail.

```sh
python3 count_cycles.py "$UM" "$CURRICULUM" "$DK" "$OUTPUT"
```

SHA-256 digests

```text
challenge.umd   4484ca8dc73e0be08e12979ea9f37d4ebb63d9b941151f2a526d55b009d79fe6
shared/all.ump  c15b2d70bd5ed7338e4dd0bc5a002977d861ab47cdd4604ee80ba1195ebfb2cb
```

## Choosing both comparisons

In a spherical tiling by disjoint triangles of degree five,
a choice at a hole may affect many other holes. The
[global argument](../../../../lean/fourcolor-classical/compositional#colouring-a-sphere-tiled-by-pentagon-triples)
uses two bit fields, one per palette. Each hole requests a difference
on one side and equality on the other, at the same pair of indices.

[Four local laws](tile_laws.py) recover a varying triple from
wing parities, reduce the incidence product to paired rim terms,
transport a binary dependency to an edit on the other side and
restore a triangle after that edit. In the last law one comparison
is preserved and another is allowed to change. The reader decodes
the joint challenge and checks every wire against a separate
description on all ten-bit inputs. The stock and independent
checkers accept the linked proof. They reject the challenge
allowing a zero edit and the proof with a repeated final premise.

| Instructions | Bytes | Bytes with zstd at level 3 |
|---:|---:|---:|
| 98,186 | 936,571 | 685,612 |

```sh
python3 tile_laws.py "$UM" "$CURRICULUM" "$DK" "$OUTPUT"
python3 tile_demo.py
```

[The construction](tile_demo.py) uses NetworkX for the initial
perfect matchings. It then uses only binary propagation, cuts and
cycles and checks each original edge. For example, take an
icosahedron, subdivide every edge once, and place a triangle of
new vertices in every old face. Join each new vertex to one old
corner and its two adjacent subdivision sites. The 102 vertices
comprise 60 marks, 12 original corners and 30 subdivision sites.
The balanced test would require one side of size 21. Here all
three private sites at every hole are original corners, so the
test that distinguishes sites touched by a pair of marks also fails.
The joint construction handles this sphere and the two examples
with equal palette sizes. The matching and edit counts may depend
on the initial choices.

The demonstration is executable evidence. The universal matching,
rank and spherical reconstruction proofs are in Lean. These Boolean
proofs are separate from the complete Four Colour certificate.

SHA-256 digests

```text
challenge.umd  a7720f530be12e40d1ef5e2339d13d7046408e1bf31cbfb38f0399278178c7c2
all.ump        dfa344820ce565a3c3332cf58765959149d60ba54abc463aa4dc6461b729c2bf
```

## The six effects of a fan

The [spherical argument](../../../../lean/fourcolor-classical/compositional#one-bit-at-a-seam-six-states-along-a-fan)
reads the bits on a fan as steps on a triangle. A step moves one place
and then reverses direction if its bit is one. The state records a
sign and a residue modulo three. [Four proofs](edge_turns.py) establish
associativity, reversal, distinction by an inverse suffix, and the
equivalence between closure and the presence of a spare colour on a
proper five-cycle.

Each residue has a pair of indicators for positions one and two. Both
zero means position zero. The first three assertions exclude simultaneous
ones. A separate computation decodes every observation and guard for
each of 1,024 binary inputs per assertion. Both proof checkers accept
the linked result. Both reject the altered claim that a single repeated
colour suffices on the five-cycle and reject a broken final join.

| Linked result | Instructions | Bytes | Bytes with zstd at level 3 |
|---|---:|---:|---:|
| Four fan laws | 271,150 | 2,674,177 | 2,026,848 |

These measurements concern the local laws. They are separate from
the complete proof stream.

```sh
python3 edge_turns.py "$UM" "$CURRICULUM" "$DK" "$OUTPUT"
python3 island_demo.py
```

[An unbounded example](island_demo.py) begins with a tetrahedron.
Repeatedly put a vertex in every face and join it to the three corners.
Old degrees double and new vertices have degree three. Now trisect each
edge and use the triangular grid of nine small faces in each face.
Finally remove all degree-three vertices and close their triangular holes.

Old vertices are at distance at least three from one another in the
grid. The three neighbours of any removed vertex drop from degree six
to five. They form a triangle. Two such triples may have an edge
between them, but the third corners on that edge are grid centres.
Every other surviving vertex has degree divisible by three. Each small
triangle before deletion is facial by the grid construction, and
deletion adds no edges. This supplies the triangular islands.

With no initial insertions the example has 16 vertices and six edges
joining different triples. With four rounds it has 1,352 vertices,
20 vertices of degree above six, 108 marked triples and 1,620 triangles
far enough away to meet no mark. The example constructs the bits from
degrees, then propagates all 24 initial frames and checks every edge.
These are executable examples. The general theorem about the supplied
graph conditions is in Lean.

SHA-256 digests

```text
challenge.umd  88523d4fac59cd7bea4c2ae7997af1a4cf60f0ffeef1e6bfc466bfc49e764072
all.ump        0f9f83a2b94c69e3871aa98ad17ced4f16b96689da5ed1e0e29099277fdb3c9f
```

## Two requests on a pentagon

Read a trit as the first bit minus the second, modulo three. Use
binary for residues modulo four. Four [Micromath proofs](sign_corners.py)
give the arithmetic for the [subset construction](../../../../lean/fourcolor-classical/compositional#two-subset-sums-on-a-pentagon).

* In a balanced triple the parity of the number of copies of a
  chosen trit is one for a permutation. For a constant triple it
  is one exactly when that value was chosen.
* An update adds zero, adds the old sign to itself, or fills a
  zero. On an already nonzero site, changing sign adds two modulo
  four. The updated support is the union.
* If the two tip digits and twice a bit add to zero modulo four,
  the bit is one exactly for two equal nonzero digits.
* Among five nonzero trits summing to zero, at least one of two
  prescribed disjoint pairs agrees.

The four modules take 34,141, 21,102, 10,883 and 16,296 instructions
before export. Together with the join they use 82,437 instructions,
782,269 bytes and 558,149 bytes with Zstandard level three. Readback
compares each wire and hypothesis with direct arithmetic on all 1,024
bit strings. The broken conclusion claiming agreement at the first
pair alone fails. Both checkers accept the intended stream. The
integration of face sums and the proof reconstructing a colouring
from a subset are in Lean. No subset existence claim is assumed in
these four modules.

```sh
python3 sign_corners.py "$UM" "$CURRICULUM" "$DK" "$OUTPUT"
python3 sign_subsets.py
```

The second command is an **external** test with NetworkX. On the
sphere with pentagon 28,34,31,17,16, start at edges 28–34 and
17–31 with the respective assignments in the script. The search
tries all pairs of permutations of the tip triples consistent
on the common edge. From an entered nonzero edge the rest of a
star is forced once we choose a constant or a translate of the
starting triple. A component of nonzero increments disjoint from
the two tips can be erased. This justifies stopping once no further
star is reached. The minimum number of nonzero constant stars is
four for each start. The explicit repairs also solve the signed
subset problems with 21 and 15 sign reversals.

A separate 12-coordinate linear example satisfies the score
equations at all 18 edges of a nonplanar cubic graph and has no
full row. Its columns are artificial. In particular two holes can
have a common neighbour. This rules out a relaxation that forgets
the local incidence equations.

SHA-256 digests

```text
challenge.umd  39cbccb2b8c33a143437726bf2ef87998cb7a803a86f38b6ab49815bb06465a9
all.ump        0c159f2bb72e96780230f6261c995fcabf61dc8b2e99fac125d30e94a1e2d24a
```

## Two returns and their overlap

[The Lean argument](../../../lean/fourcolor-classical/compositional#paying-for-overlap-on-alternating-circuits)
uses two binary systems of even degree and one constant shift per
alternating circuit. These examples test two restrictions on that
argument. Each graph is a cubic dual of a triangulated sphere, with
54 vertices in the cubic graph.

* [Exit colours](port_pressure.py). At a 5/7 contact there are two
  openings at the same edge. In one, every one of the 748 complete
  colourings up to global permutation uses all three colours at the
  exits of **both** 26-circuits. In the other, exactly one orbit uses
  just two exit colours on the single 52-circuit. Thus a change of
  opening matters even when the mark stays put.
* [Overlap](return_prices.py). At two openings of a different sphere,
  fix the marked colour to 11. Try both remaining colour orders in
  each of 951 orbits. For each colouring the minimum overlap from the
  four frequencies agrees with explicit circuit shifts. A separate
  connectedness test counts circuits in each binary system.

| Mark | Direct change | With shifts | With shifts and one circuit per bit |
|---|---:|---:|---:|
| 28–34 | 4 | 1 | 1 |
| 17–31 | 4 | 1 | 2 |

The numbers count extra edges used by **both** systems beyond the mark.
For the second row, three circuits in total attain the middle entry.
At every vertex the script checks even incidence and the reconstructed
colouring. These are exhaustive program checks on the specified openings.
Alternative openings and longer sequences are unrestricted by these
lower bounds. The [intermediate zero test](phase_overlap.py) measures
a different cost.

[Four Micromath laws](support_bits.py) check propagation of the shift
at a cubic junction, reversal of a mask join after changing coordinates,
the overlap indicator under XOR translation, and the distinction
between a common shift and independently available shifts. The false
converse is a negative control on arbitrary masks. All challenge wires
are compared with direct evaluation on 1,024 binary inputs per law.
The combined proof has 67,504 instructions, 639,947 bytes before
compression and 447,984 bytes with Zstandard. The arbitrary graph
induction and optimization are proved in Lean. The local Micromath
checks do not include either sphere search.

```sh
python3 port_pressure.py
python3 return_prices.py
python3 support_bits.py "$UM" "$CURRICULUM" "$DK" "$OUTPUT"
```

SHA-256 digests

```text
challenge.umd  3f839234335e45c40b80603d4a4c997ba23dbbc010d85826814d950bbc8cf535
all.ump        4900e55a762aa731d402aa903022a93365ad1fec8fc7165ebd091d03540401c4
```

## Four folded cap repairs

[The Lean graph construction](../../../lean/fourcolor-classical/compositional#a-permanent-kempe-lock-and-a-five-round-escape)
extends the open diamonds in Figures 4 and 5 of
[Tilley's paper](https://arxiv.org/abs/1809.02807). The graph has a permanent
two-colour lock. A different move applies a permutation on a subset of
vertices, with a proper complete colouring after every round.

[cap_moves.py](cap_moves.py) proves four finite laws. A two-edge walk
between different rail colours returns to the same colour. A four-edge
walk in two colours locks its endpoints. At a cap, the rail colours,
the near and far colours and one arbitrary row colour obey the two
fold cases. Finally a common palette frame and two cap bits select an
entire sequence on the folded graph. The last assertion checks all
edges of every row, each permutation and every changed site. It
requires different colours at the two endpoints in the final row.

The first ten sites use the vertex order in the graph construction.
Each additional block of six uses pole, left rail, right rail, near end,
middle and far end. The pole and the extra near-to-far edge are active
only for equal rails. A two-round script is padded with one identity.
The two cap bits choose among four scripts. The first eight input bits
name four colours, subject to injectivity in the last assertion. Readback
compares the truth columns of the constraints, images and full colour
assignments against direct evaluation at all 1,024 inputs, including
noninjective frames. The test also reverses the final endpoint comparison
and breaks the join.

| Boolean formulation | Instructions | Stream bytes | Zstd bytes |
|---|---:|---:|---:|
| Compare after choosing the cap pair at each site | 1,070,234 | 14,737,001 | 7,704,921 |
| Share one frame per branch and choose the branch once | 168,061 | 1,608,589 | 1,151,808 |

These are two encodings of the same four finite laws. The saving is local.
The general graph proof including all lifts, unlimited Kempe histories
and the two preliminary alignment rounds remains in Lean.

```sh
python3 cap_moves.py "$UM" "$CURRICULUM" "$DK" "$OUTPUT"
python3 cap_moves.py "$UM" "$CURRICULUM" "$DK" "$DIRECT_OUTPUT" --direct
```

SHA-256 digests of the shared-frame version

```text
challenge.umd  49407e2bb8e8ef7af7dbbe08bd56951ef4a7ec854077304875d9f87e1ff3255e
all.ump        620b6880fb5a9439fb7eac6f82dc569438e2c802e213ff22b9845aebf4d6ac95
```

## Two inputs for one diamond

On the same diamond with two band caps, consider these three rows.
After the core, each six-site block uses the order above. Slot zero
of each block is an inactive pole.

```text
        core        north   south
P       0012121203  021303  021303
Q       0012131203  031202  021303
R       0112132003  022013  022303
```

[The three finite checks](pair_law.py) show why keeping both inputs
helps. For each of P and Q, a single permutation on any subset fails
to separate sites 0 and 1 while preserving a proper assignment. In
contrast R separates them, is proper, and takes at every site either P
or Q renamed by the cycle `(0 1 2)`. The same cycle applies to all
sites. [The Lean proof](../../../lean/fourcolor-classical/compositional#a-single-circuit-for-two-openings)
lifts the three assignments to arbitrary positive even lengths and
shows P and Q are one actual Kempe exchange apart.

For each negative check, keep the first terminal and move the second.
The other direction follows by inverting the permutation and renaming
the output. Six bits encode the first three images, which must be
distinct. Their bitwise sum modulo two gives the fourth image. Fourteen
bits choose the remaining sites. These sixteen sites and their 38 edges
are present for every length. They include the first two path sites
and the far end of the north band, with no requirement that the second
site see the far end. The positive check uses both complete folded bands
and checks every palette frame. Readback tests the Boolean constraints
on all 2^20 inputs. The controls reverse the terminal test and break
the proof join.

| Local encoding | Instructions | Stream bytes | Zstd bytes |
|---|---:|---:|---:|
| Compare all resulting names directly | 207,498 | 2,005,372 | 1,507,892 |
| Compare only across a change of side | 154,316 | 1,467,768 | 1,085,917 |

```sh
python3 pair_law.py "$UM" "$CURRICULUM" "$DK" "$OUTPUT"
python3 pair_law.py "$UM" "$CURRICULUM" "$DK" "$DIRECT_OUTPUT" --direct
```

SHA-256 digests of the second encoding

```text
challenge.umd  f8f6aaf77b2e77b8ceb26f3e9abc1196430ee4691d44faa090572bfaf88d5a28
all.ump        3aebd85e66fc81d82805bd13a8647b3d15405bf1b15d9a6fe4ee4b97b05c6865
```

## The six by six belt

[The adaptive game](belt_law.py) joins two six-cycles. Place Yᵢ between
Xᵢ and Xᵢ₊₁. Each request gives a proper six-cycle with three distinct
names at alternating sites or two equal names at opposite sites.
The [geometric proof](../../../lean/fourcolor-classical/compositional#a-belt-of-twelve-triangles)
supplies real requests on smaller maps and lifts one common permutation
to the whole chosen cap.

The upper test takes three bits for the first triangle answer on Y.
An even rotation puts an opposite pair at positions 1 and 4 whenever
one exists. Three more bits describe a fresh triangle or equal-pair
answer on X. Four bits encode the last two free names in another Y
answer if required. The request choice depends only on earlier answers.
The test checks a common permutation on all twelve crossing edges and
properness on both rims. Readback visits all 70 normalized reply
histories. Dropping the last request produces a false claim.

For a lower bound, normalize the first request to index zero on X.
If it asks for a triangle, answer 031323. Name 3 faces every Y site.
A rotation of 012013 on Y satisfies either request at the chosen index
and uses all four names. If the first request asks for equality, answer
012021. The periodic Y reply 012012 satisfies every request. Both X
names 1 and 2 face all three Y names and would need the same remaining
name. A bit selects the first request, three bits select the second
index and six bits describe the first three images of an arbitrary
permutation. This obstruction concerns the guarantees of the game.
No fixed pair of physical caps is claimed to force these replies.

| Permutations considered for the upper test | Instructions | Stream bytes | Zstd bytes |
|---|---:|---:|---:|
| All 24 | 161,710 | 1,549,726 | 1,198,920 |
| Eight chosen from the joining argument | 143,046 | 1,359,645 | 1,052,878 |

Both joined streams include the lower bound against all permutations.
The two Boolean challenges differ. These local sizes are separate from
the complete proof.

```sh
python3 belt_law.py "$UM" "$CURRICULUM" "$DK" "$OUTPUT"
python3 belt_law.py "$UM" "$CURRICULUM" "$DK" "$FULL_OUTPUT" --full
```

SHA-256 digests of the eight-permutation version

```text
challenge.umd  149486f812a88a42e1004b222be59b01577c3f1d4b6b46ce27bc9a0d38ec6dfb
all.ump        35a42ba80c38416968e2887183404e99d3631af91fcfec1074d76b55b05e8525
```

## Two sliding hexagons

[The six-cycle law](ear_law.py) treats the set of extendible rim
colourings on each side as a separate symbolic input. For each of the
31 proper rim words up to permutation, its bit says that one complete
colouring realizes that whole word. No assumption of independence
between positions is used.

A contraction requires at least one of its possible replies. A
directed crossing on an admitted word requires a reply from some
opposite return. A failed join forbids each compatible pair of words.
The conjunction is impossible for each of the two interfaces.

| Split sites | Contractions per side | Returns tested per side | Compatible pairs | Clauses |
|---|---:|---:|---:|---:|
| 0 | 9 | 57 | 41 | 173 |
| 0 and 3 | 5 | 30 | 54 | 124 |

The script reads the chosen contractions and crossings from the Lean
sources and recomputes their answer sets. It recomputes the join pairs
by all 24 permutations and reads every signed clause back from the
serialized challenge. Micromath checks the resulting two Boolean
theorems in a single stream. [Lean](../../../../lean/fourcolor-classical/compositional#sliding-an-induced-six-cycle)
proves that the hypotheses hold for the actual exterior colourings in
the reduction and supplies the geometric operation. This stream
contains only the finite implications.

```sh
python3 ear_law.py "$UM" "$CURRICULUM" "$DK" "$OUTPUT"
```

The joined proof uses 180,591 instructions, 1,740,367 bytes and
1,354,179 bytes with Zstd. Controls remove the first contraction
requirement or reuse one operand in the final join. Both are rejected.

```text
challenge.umd  ede33d5843bfef5ea47bb550a212b7aee2f8ad96e1c5053e15a8ab0f07e5bbac
all.ump        d13902da58b31fbb82ceb7099716fd329ce02ae93141c330397695b8abcc3b80
```

## Three steps through a hexagon

[The strip calculation](hex_layer_law.py) uses 153 Boolean variables,
one per word in two six-cycle supports and one seven-cycle support
(31 + 31 + 91). A shared colour permutation acts on each whole
word. The challenge asserts that the following conditions together
with disjoint six-cycle supports are inconsistent.

| Condition | Clauses |
|---|---:|
| Contracted two-pole diagrams on both sides | 42 |
| Required path contraction on the new rim | 1 |
| Opposite returns on the two original disks | 178 |
| Opposite returns on the new disk | 153 |
| Simultaneous restorations of three vertices | 123 |
| No common six-cycle word | 31 |

The script recomputes each requested answer set, checks all joint
restorations and reads the signed clauses back from the emitted
challenge. The single proof needs no join. Both checkers accept it
and reject the altered challenge omitting the path contraction.
[Lean](../../../../lean/fourcolor-classical/compositional#forty-degrees-on-a-separating-hexagon)
supplies the geometry and actual witnesses.

```sh
python3 hex_layer_law.py "$UM" "$CURRICULUM" "$DK" "$OUTPUT"
```

The stream uses 459,945 instructions, 4,932,510 bytes and 3,631,931
bytes with Zstd.

```text
challenge.umd  a07d5810cb7071b327a88fd1381f0177726616a1585587dcc80591335b496bc9
all.ump        68b74cde53379f64d88a413dea46403138163c910eae4478306fdaee05a9e5f2
```

**Why move three sites?** In a separate Python control, expose only
two consecutive sites with two contacts each. Start with disjoint
supports of sizes 16 and 15 on the hexagon. Keep every seven-cycle
word whose possible restorations lie in the first support, then
repeatedly remove words with a missing return. The 47 survivors
meet the path condition and project onto exactly the first support.
The two original supports meet all 21 diagram requirements and
all directed return tests. These are abstract sets. No claim is
made that planar disks realize them.

## Two choices at one six-spoke neighbourhood

A directed edge supplies a rooted record. Write the degrees of the
neighbours of its source in cyclic order, starting at its target.
Beside each entry write the corresponding list at that neighbour,
pointing back at the source. Replace every degree at least seven in
these lists by 7. The lengths of all the lists are retained.

The [Lean proof for twelve large vertices](../../../../lean/fourcolor-classical/compositional#when-twelve-vertices-can-absorb-exactly-all-the-curvature)
uses a bit on the unordered **pair** of records at the ends of an
edge. Could the same marking method use just the record at the source?
The answer already depends on the distinction between eight and nine.

[Three spherical triangulations](circle_spheres.json) have 87, 96 and
86 vertices. Each has exactly twelve vertices of degree above six.
A row in the file gives the neighbours of a vertex in cyclic order,
with vertices numbered from zero in each map. In any one of these
maps a rooted record determines its partner. Across the three maps
there are 124 records, 19 of which meet two different partners.
There are 73 unordered pairs.

**What Micromath proves.** Give each pair a bit. At a record with
two partners, count a discrepancy if the two bits differ. Requiring
all the [ring products](#the-six-effects-of-a-fan) to close with at most
two discrepancies is equivalent to **one specific assignment of all
73 bits**. This assignment has two discrepancies. It follows that
there is no common marking rule on single records. A single record
alone could only give zero discrepancies.

Both discrepancies have the same centre. Rotate the first spoke two
positions forward to see the second one. The clipped record is

```text
source         5       6       6       6       7         5
neighbours     65576   657666  666666  666657  66555575  67755

degree 8       1       1       1       1       1         1
degree 9       0       1       0       1       1         1
```

Look at the fourth entry of the first neighbour's list. The 7
there stands for 8 in the first case and 9 in the second. Restoring
this one degree decides both disputed bits. Each row of bits closes
by hand. Move one step on a triangle, reversing direction after
each 1. Both rows return to the start with the original direction.

**What the program checks.** [The encoder](circle_choices.py)
checks the rotation systems, triangular faces, connectivity and Euler
count. It builds 29 cyclic constraints. The readback recovers the
equivalence from the serialized challenge and checks every input
pattern of each ring, including one unconditional ring. It verifies
all 19 comparisons and the truth table of the bound on their sum.
The graph-to-formula translation is outside the proof checker.

The program also reconstructs actual colours. Start with three
different colours on one face. Across a marked edge copy the colour
of the opposite vertex. Across an unmarked edge use the missing
fourth colour. All revisits and edges agree. These three inputs
exhibit the limitation of this specific clipped observation. Other
operations, global choices and more detailed observations remain
available.

Both checkers accept the equivalence and reject the altered assertion
that no assignment meets the bound. The proof takes 606,364 instructions,
7,039,189 bytes or 4,726,687 bytes with Zstandard at level 3. This
separate result makes no change to the complete proof stream.

```sh
python3 -B circle_choices.py "$UM" "$CURRICULUM" "$DK" "$OUTPUT"
```

SHA-256 digests

```text
challenge.umd  7a0a24deff43118f0216644f6182c79d67bf142036c109a516839687f7c32be5
all.ump        2a492ba67fc7298be3e40021da7835c990aa1e91484b89a96b5bfd4301f9e4be
```

## Two switches and three marks

[Three Boolean laws](band_effects.py) isolate the joint choice in
the [nonagon repair](../../../../lean/fourcolor-classical/compositional#a-nonagon-with-three-pentagons).
Two switches act on the two colour pairs. Write X and Z for the
switches at the ends of the interval and Y for their middle effect.
Let L and R indicate the pairs of the inner endpoints.

1. A triple is attainable exactly when X xor Z = (L xor R) AND Y.
2. Take eight arbitrary bits, one for each possible triple. Bit
   X + 2Y + 4Z says whether the whole result is useful. Some attainable
   result is useful exactly when bit 0 or 5 is set, or one of a further
   pair is set. Use 2 and 7 for equal ends, 3 and 6 for unequal ends.
3. At least three marks on nine cyclic sites occur exactly when the
   marks contain one of the seven gap patterns 006, 015, 024, 033,
   114, 123 or 222 under rotation or reflection.

Readback checks the gates against a direct evaluation of all 1,024
inputs. The altered claim that any nonempty acceptance set works fails
already for equal ends and only bit 3 set. Both checkers reject that
claim and a broken proof join. The accepted stream has 181,975
instructions, 1,748,752 bytes or 1,360,678 bytes with Zstandard at
level 3. These laws are separate from the complete stream. Lean
supplies the graph interpretation and checks the seven closures.

```sh
python3 -B band_effects.py "$UM" "$CURRICULUM" "$DK" "$OUTPUT"
```

SHA-256 digests

```text
challenge.umd  f30acebb81545a6b4bc6182c67dba2fad837d3f46fed4765ee84ad4ba7d879ef
all.ump        d17915899bfb177734aa7642a8ea2fd4bd4a621065f3adc92c332250c66a67ed
```

## The price of an odd return

On a rim where all the neighbours have degree six, the local data
for the charge calculation admit seven modes. A step from mode
`i` to mode `j` has an upper cost `2w` in
[the Lean table](../../../../lean/fourcolor-classical/MettapediaFourColor/StraightIsolatedMachines.lean).
The bound needed on a seven-cycle is 120. Charging 18 per step
gives 126. Where can the missing six come from?

Use half units of the table, so the target saving is three.
Define the debt of a step by `D = 9 + p[j] - p[i] - w`.

```text
mode          0  1  2  3  4  5  6
p             4  7  6  6  3  0  6
A even        0  3  2  2  3  3  3
A odd         3  2  3  3  3  3  0
B even        0  0  1  1  0  3  0
B odd         0  1  0  0  3  0  0
r             0  1  2  0  0  0  0
```

* For either A or B, the increase from the old mode and phase to
  the new mode and **opposite** phase is at most D. These are the
  first two laws.
* Within modes 1, 2 and 3, the third law says
  `3D ≥ 1 + r[j] - r[i]`.
* The last law checks the split. Exactly the modes outside 1, 2 and
  3 have a pair of A or B values three apart.

Start at any such separated mode, in the phase with the smaller
value. An odd return raises the value by three. Otherwise the entire
circuit lies in the middle three modes. At length at least seven
the third law forces a total integer debt of at least three. In
both cases summing cancels p. Even length can fail, as the steps
0 to 6 and back have total weight 18.

[The executable proof](rim_accounts.py) checks the inequalities
on the 36 permitted steps. Readback tests every input vector on
every designated arithmetic wire. Using the same phase on both
sides of a step gives a false claim. Both checkers reject that
challenge and a stream with a broken final join. Both accept the
342,864-instruction proof, 3,379,360 bytes or 2,596,407 bytes
compressed at Zstandard level 3. This is a separate proof. The
[Lean circuit theorem](../../../../lean/fourcolor-classical/MettapediaFourColor/StraightIsolatedOdd.lean)
also proves the summation argument and feeds the actual seven-sided
charge bound.

```sh
python3 -B rim_accounts.py "$UM" "$CURRICULUM" "$DK" "$OUTPUT"
```

SHA-256 digests

```text
challenge.umd  23d1a2009c63b10dc8ae1ad5b9c8bfd73300d2d63ab357651f5e8fbdb25214b0
all.ump        b48ed1bcc330ee2675f19fde50aa904aa250c57f417598fa379d222c0f075db8
```

## Starting at a high neighbour

On a rim containing another high vertex the charge calculation
uses eight states and two possible heights for each state. Divide
all charges by two. With the rows in the order used in
[Lean](../../../../lean/fourcolor-classical/MettapediaFourColor/StraightRidgeHeights.lean)
the heights are

```text
  state       0    1    2    3    4    5    6    7
  even        0   -2   -2   -3   -4   -6   -6   -7
  odd        -3   -2   -3   -3   -3   -3   -6   -7
```

[The proof](ridge_accounts.py) checks all 34 allowed transitions.
For a step from i to j at phase p, the charge plus the height at
i is at most three plus the height at j in the opposite phase.
For two steps through **the same j**, the intermediate height
cancels. The sum of the charges plus the initial height is at most
six plus the final height in the original phase. Keeping the same
phase on both ends of a single step fails already for the step
from 0 to 5 of charge zero starting in the even phase.

Readback checks the designated wires on all 1,024 inputs. Both
checkers accept the 321,350-instruction proof and reject the
incorrect phase and broken join. The proof takes 3,168,179 bytes,
or 2,493,265 bytes at Zstandard level 3. This separate artifact
checks the step and composition inequalities. The
[geometric argument](../../../../lean/fourcolor-classical/compositional#a-pentagon-next-to-a-high-edge)
in Lean derives the table bound from local readings and closes
the circuit.

```sh
python3 -B ridge_accounts.py "$UM" "$CURRICULUM" "$DK" "$OUTPUT"
```

SHA-256 digests

```text
challenge.umd  d6e173e06ecd4220af8b5c33fdc62adfe93deaf21c6f7f91be569b620d1e3067
all.ump        f62b7e3b9208b420a6e399d2f6dd563e6c4109b1bc66d4704cce202b4ec2c3cd
```

## Two accounts on one rim

The [Lean circuit argument](../../../../lean/fourcolor-classical/compositional#six-centres-forced-by-euler)
needs three one-step inequalities. The input to each step is an
ordered pair of modes. A mode keeps the two flags for a high vertex
and for a degree other than five, two phase heights, and a third
height independent of phase.

[ExcessExport.lean](ExcessExport.lean) reads all 3,388 allowed
transitions. The [challenge builder](excess_accounts.py) keeps the
largest charge for each ordered pair. There are 30 modes and 222
such pairs. Replacing a charge by this upper bound is sound because
the flags and both endpoint heights remain fixed.

For either initial phase, a step at a five keeps the phase and costs
at most 36 plus the change in phase height. Every other step switches
phase and costs at most 6 plus that change. In the third account the
bound is the change in height alone at a high vertex and 19 plus that
change elsewhere. A phase change depends on the **source** of the
transition, so the two accounts cannot choose their endpoint flags
separately.

Readback checks the designated wires on all 1,024 binary inputs
for each law. Both checkers accept the joint proof and reject the
incorrect fixed-phase rule and the broken join. The combined proof
takes 2,060,686 instructions, 26,094,240 bytes and 15,113,093 bytes at
Zstandard level 3. This is a separate finite proof. Lean verifies the
underlying transitions directly and proves their actual geometric
supply and summation. The exporter and the grouping code are outside
both kernels.

From this directory, with the compositional package built, run

```sh
here=$PWD
(cd ../../../../lean/fourcolor-classical/compositional &&
  lake env lean "$here/ExcessExport.lean") > "$EXPORT"
python3 -B excess_accounts.py "$UM" "$CURRICULUM" "$DK" "$OUTPUT" "$EXPORT"
```

SHA-256 digests

```text
challenge.umd  7bd631c22ab91b0e73cd3a564dec303ee87858881743603135167acc243fb86b
all.ump        2168216a9b1e469d60ebbaac34611482868048206b6f78a0fef1027792bc2f13
```

## Whole Kempe orbits

For a degree-seven vertex with three successive neighbours of degrees
5, 6, 5, the [Lean argument](../../../../lean/fourcolor-classical/compositional#a-strict-increase-along-a-five-six-five-sector)
uses an inequality on each boundary word and a second inequality
after adding the prices over all component switches for one division
of the palette. The signed terms in an orbit must stay together.

[The challenge builder](orbit_prices.py) reads the candidate price
table, checks its row decision tree and enumerates proper nine-site
words with first colour fixed. It counts interior assignments and
checks the colour symmetries. Up to renaming there are 652 words with
no full completion. Of 12,492 noncrossing return diagrams on these
words, 6,120 allow a full completion somewhere in the orbit. The
other 6,372 give 1,545 distinct orbit multisets with the split
retained. Cancelling opposite terms, sorting and dividing by a
positive common factor leaves 89 word sums and 237 orbit sums.
After sharing and discarding zero sums, the proof has 126, 140 and
58 rows of widths 4, 8 and 16 respectively.

For each signed term t, add the unsigned nine-bit number 256 + t.
All carries are kept. After padding by signed zeros the highest bit
tests whether the original sum is nonnegative. Readback checks the
designated wires on all 1,024 inputs to each circuit. Both checkers
accept the proof and reject a strict inequality at equality and a
broken join. The combined proof takes 1,765,241 instructions,
24,069,418 bytes and 12,949,990 bytes at Zstandard level 3.

The checked Micromath theorem covers the sums in the challenge.
Enumeration, grouping and the interpretation as graph statements
are outside its kernel. Lean proves the word and orbit inequalities
directly and supplies their geometric use.

From this directory run

```sh
python3 -B orbit_prices.py "$UM" "$CURRICULUM" "$DK" "$OUTPUT" \
  ../../../../lean/fourcolor-classical/MettapediaFourColor/LocalPortPriceData.lean
```

SHA-256 digests

```text
challenge.umd  62726dbcec3d32fd04bdc4f91c0f3fbb69602ed7d3e0309ee582b70bac238a59
all.ump        e34330ed037b31bd765822c6ff1c78a94ed1ccfceaab5fa3cbd638cfaa63c57e
```

## Two laws on one sector

The [pivot argument](../../../../lean/fourcolor-classical/compositional#a-forced-pivot-or-a-full-repair)
uses a second price schedule on the same nine sites. This time the
budget counts conflicts at HZ and a signed charge at U. The price
check still acts on whole orbits. The [joint builder](pivot_prices.py)
uses the five displayed boundary words to define the charges and
checks the sign change for every alternative. The other eight names
determine the selected colour. They already use the full palette.

A fourth Boolean theorem handles the single-site choice. Name the
currently selected colour zero. Use four bits for the available colours,
three for the nonzero colours on the repeated flank and three for those
on all other exterior neighbours. Assume zero is available, the flank
contributes at most one colour and each missing colour occurs on a
neighbour. Either another colour is available or the remaining neighbours
supply at least two distinct colours. The reader checks the hypotheses
and conclusion on all 1,024 inputs.

The pivot calculation has 46 distinct word sums and 104 orbit sums
after normalization. There are 148 nontrivial sums, 21 shared with the
growth calculation. The union has 451 rows in groups of 166, 208 and
77. Both checkers accept the combined challenge and reject a strict
inequality at equality and a broken join.

| Challenge | Instructions | Bytes | Zstandard level 3 |
|---|---:|---:|---:|
| Growth | 1,765,241 | 24,069,418 | 12,949,990 |
| Pivot with the choice rule | 905,634 | 10,776,906 | 6,813,667 |
| Both together | 2,448,977 | 33,576,299 | 18,182,621 |
| Saved by the joint proof | 221,898 | 1,270,025 | 1,581,036 |

These savings compare the two separate finite proofs with one combined
challenge. They include changes to the selector and the proof search.
The graph interpretation, enumeration and grouping remain external
to Micromath. The complete classical stream is unchanged.

From this directory run

```sh
d=../../../../lean/fourcolor-classical/MettapediaFourColor
python3 -B pivot_prices.py "$UM" "$CURRICULUM" "$DK" "$OUTPUT" \
  "$d/LocalPortPriceData.lean" "$d/LocalPortPivotData.lean"
```

Use a fresh output directory and add `--pivot-only` for the separate
control. SHA-256 digests for the combined run

```text
challenge.umd  fc761cd9106c1d8fc65b1fedc815e618c5c57dd349adcebd8ca1a697ee344f1a
all.ump        535efdff89a5a8f9afb3868cd2ee8fad4ff1b34bee73c79e8d90148de9af498e
```

## One proof around a seven

[The Lean argument](../../../../lean/fourcolor-classical/compositional#one-private-pentagon-per-seven)
derives four kinds of forbidden window from embedded graph operations.
[This proof](private_seven.py) checks their consequence on a circle.
Each of seven positions records a six, a nonprivate five, a high
vertex or a private five. A private five has just one high neighbour,
the centre. Hence it cannot sit next to a high vertex in the circle.

From a private mark, scan the next three positions. Another mark in
that interval forces a turn, an adjacent pair flanked by sixes, a
separated pair with an outer six or the double end `5 5 6 6 5 5`.
Seven scans cover every unordered pair exactly once. Removing the
last test admits the circular word `P 6 6 P 5 6 5`. This is a witness
against the weakened deduction on symbols. Realizability as a graph
is a separate issue.

| Proof of the identical challenge | Instructions | Bytes | Zstandard bytes |
|---|---:|---:|---:|
| Seven independent scans | 86,689 | 818,121 | 373,425 |
| One scan and six substitutions | 12,012 | 112,992 | 80,398 |

Both checkers accept both proofs. They reject the altered goal and
a shared proof with a wrong projection. Readback tests every guard
on all assignments to the twenty Boolean inputs, six unused. The
86.1% instruction saving applies only to the cyclic implication.
Neither the six disk repairs nor Euler counting enters this stream.

```sh
python3 -B private_seven.py "$UM" "$CURRICULUM" "$DK" "$OUTPUT"
```

SHA-256 digests

```text
challenge.umd   47a3fce440aa2d43d8578c4ddd07809636864cc15bdbde394503502c1307d6e8
direct/all.ump  dca681d3d6865f4717a16cb9e85a8a88531989af24a62314c8d08636142aa8ac
shared/all.ump  cae98c516a29cc6c93e2d3b365d078879709502b9321455e6ee1ad0f8b29f3ee
```

## Clockwise assignment on a triangle

[The geometric argument](../../../../lean/fourcolor-classical/compositional#six-disjoint-pairs-of-pentagons)
assigns high neighbours to three adjacent pentagons. A single
pentagon can use a tip opposite its two partners. Each side
also has an offer shared by its endpoints. A tip contributes zero
or one unit. A side contributes zero, one or two, since only its
two endpoints can use it.

[The checked rule](triangle_accounts.py) is the same at each corner.
Take the tip when present. Otherwise take the clockwise side if
possible, leaving it to the next corner if that corner has no other
option, the side has just one unit and the anticlockwise side is
available.

All three choices fit together if each corner has an option, each
pair has two units between them and the three together have three.
The converse checks **any** proposed choices. Two one-unit sides
and nothing else pass all the singleton and pair tests while
violating the joint condition. Removing the three-way checks
therefore gives a false goal.

| Same challenge | Instructions | Bytes | Zstandard bytes |
|---|---:|---:|---:|
| Three separate proofs | 83,598 | 790,456 | 449,552 |
| One proof with two rotations | 29,663 | 280,187 | 202,647 |

A bit chooses which implication to prove. Readback checks both
directions, including the derived choices and the arithmetic meaning
of the guards. The two checkers reject the weakened goal and a
misrouted projection. These proofs concern the abstract offers.
Lean proves existence geometrically, including why a surviving map
cannot contain the three-way shortage. The two arguments use
different representations. This comparison does not change the full
classical proof size.

```sh
python3 -B triangle_accounts.py "$UM" "$CURRICULUM" "$DK" "$OUTPUT"
```

SHA-256 digests

```text
challenge.umd   424360020e61d68f7e64a20c926359f953dac507f3fcf7e48c6e70a14be8758d
direct/all.ump  280eb25cb43d0a11b11da552477c119b87886414fdcf223c4e84356c74cd60f2
shared/all.ump  9d3bdff71b65ffd624b683a04e6f78d0e952ce2fc465a71d41303ac60ea29d75
```

## Choosing a short arc

[The selector](short_arcs.py) takes eight marks and two control bits.
One mode asks for two marks at distance two or three among five
consecutive positions if at least three are marked. The other modes
read a circle of seven or eight positions. The origin is marked,
has a nonadjacent marked partner and there are at most five blanks.
Test the origin first. Only the opposite position on an eight
can escape these tests, and then one of its two distance-three
partners must work. The selector takes the first successful test.

The proof checks that some output is selected under the stated
guards. Readback compares the guards, candidates and selected
indices to the explicit position arithmetic for all 1,024 inputs
at each of eight origins. Two marks at positions zero and three
of a seven defeat the version restricted to distance two.
Both checkers reject this altered goal and a broken projection.

| Same challenge | Instructions | Bytes | Zstandard bytes |
|---|---:|---:|---:|
| Eight separate proofs | 147,711 | 1,414,462 | 686,705 |
| One proof with seven substitutions | 20,240 | 191,619 | 140,150 |

These are local costs. The assignment to high vertices, the sum over
windows of an arbitrary circle and the geometry of the indirect arm
are [proved in Lean](../../../../lean/fourcolor-classical/compositional#three-steps-around-the-rim).
The full classical stream is unchanged by this example.

```sh
python3 -B short_arcs.py "$UM" "$CURRICULUM" "$DK" "$OUTPUT"
```

SHA-256 digests

```text
challenge.umd   690f8f5712979fcd7bb4c381523bce88c5a904680fb04200dc97e809797a0e23
direct/all.ump  ddf6d268b9d98963ee42c49f108cc535438a8806965d0dc294910e04a4361e24
shared/all.ump  e2dcf474948cba2f4ef13d7ff1513bb5044723e91d81e657475cad86d77e9da6
```

## Two opposite openings

[Opposite pairs](opposite_pairs.py) treats the eight-site boundary of
a six with two opposite pentagon pairs, each extended by a pentagon.
For colours a,b,c,d,e on one half of the rim, keep h when

* h differs from a and e,
* three distinct colours x,y,t can be chosen with x avoiding a,b,h,
  y avoiding d,e,h and t avoiding b,c,d.

The other half uses the same test. A filling exists exactly when the
two answers share a colour h. This is a joint condition on the arms.

Anchor the first and last boundary colours to 0 and 1. Of 547 proper
words, 222 fill immediately. To handle the remaining 325, a support
bit records that a word occurs in a putative closed family avoiding
all fillings. Request a partner at the gap following site 4 or 0.
At each possible partner, choose one of the two colour pairs whose
exchange gives a filling or reaches a previously handled word. A
support containing the source must therefore contain one of the
listed nonfilling replies. An empty list rules out the source.

The second encoding identifies words related by a half-turn and a
permutation of the palette. A bit then means that **some** word in
the class occurs. The two gaps are preserved as a set. Readback
recovers the implications from the emitted challenge and checks the
partner condition for every individual word, including all members
of each class. It independently fills the seven interior vertices
using their full adjacency. The proof checker verifies that the
implications admit no nonempty support. Deleting the first implication
admits the singleton on its source. Both checkers reject this altered
challenge.

| Local encoding | Bits used | Instructions | Bytes | Zstandard bytes |
|---|---:|---:|---:|---:|
| Fixed anchor | 325 | 49,941 | 468,180 | 361,297 |
| Half-turn and palette | 90 | 15,681 | 145,956 | 103,151 |

These are two different Boolean challenges for the same disk.
The 68.6% instruction reduction is local. The exterior interpretation,
geometric supply and induction are
[proved in Lean](../../../../lean/fourcolor-classical/compositional#fourteen-unrestricted-high-vertices).
This comparison makes no change to the full classical proof stream.

```sh
python3 -B opposite_pairs.py "$UM" "$CURRICULUM" "$DK" "$OUTPUT"
```

SHA-256 digests

```text
direct/challenge.umd  47b9441db6812c5f475e272abbac9166494d19e368d6d5d0808af28f50bced7b
direct/all.ump        a2f9a5177123bd4c1f6dedd39c7fbe83dc396c24266d7c481039652786deb3d9
shared/challenge.umd  8e62f03aa5e7a4131fbfe9fa234d436334e5865686b1c00233f0420cb5c5f878
shared/all.ump        a38e7d5d683b1024125c21a765a60ba459eaa9ae73b411795841c16170ab8cd8
```

## Three arms at a triangle

[Triad choice](triad_choice.py) treats three mutually adjacent
pentagons. Each central vertex sees two of the three shared outer
vertices and one tip. First fix **one** choice of the three shared
colours. Each arm reports the colours of its centre that are
compatible with both of its shared neighbours and allow a colour
on its tip. After choosing distinct centre colours, the three tips
can be completed separately.

If a shared colour repeats, every centre sees it. Write the remaining
three colours in the same order in every row. Each list must be
nonempty, each pair must offer at least two colours together and
the union must have size three. Three copies of the list {0,1}
show exactly why the last test is needed.

If the shared colours are distinct, each centre can use its own
missing colour or the common fourth colour. Each list must be nonempty
and at most one can require the fourth colour. The first two bits of
each row encode these options. The third is ignored.

The tenth bit selects the case. Each of six arm orders tests
equivalence of the list condition with selecting a complete witness.
Readback checks the predicates and the first valid witness on all
1,024 inputs per order. Both checkers reject the weakened challenge
that relies on pairwise choices. The two streams have the same target.

| Proof | Instructions | Bytes | zstd bytes |
|---|---:|---:|---:|
| Six proofs | 309,124 | 3,031,678 | 2,095,925 |
| One proof and five substitutions | 51,492 | 490,418 | 375,948 |

The 83.3% saving concerns this local choice. The
[Lean disk proofs](../../../../lean/fourcolor-classical/compositional#twelve-movable-reserves)
also establish boundary reachability and the geometric implications.
The Micromath choice theorem does not assume or prove reachability.
The full classical proof stream is unchanged by this comparison.

```sh
python3 -B triad_choice.py "$UM" "$CURRICULUM" "$DK" "$OUTPUT"
```

SHA-256 digests

```text
challenge.umd   87d0689ea9d7c6ed19ccb6e41ff16fd7724a4d6f096a82cf0ae3bc00bd5219cd
direct/all.ump  34e13d6a4d7068022806152495335177e278285d36e56bf71a801ce33fc06028
shared/all.ump  228a736325ab42df1c43e891034464189132399d274dfe84806c750fe440333f
```

## Adding three opening counts

A seven with consecutive neighbours of degrees 5,6,6,5 gives an
[identity of opening counts](../../../../lean/fourcolor-classical/compositional#three-openings-merge).
Comparison with any one of the inputs is needed when a branch returns.
The circuit proves one induction step for the arithmetic, with
no fixed limit on the number of digits in that argument.

Write Y = X + A + B, choosing X as the branch followed. Read from
the least significant end. Two binary wires carry the two successive
additions. Their sum is the total carry. Keep the comparison of the
low digits of Y and X and two bits saying whether the low parts of A
and B are nonzero.

* With a carry, at least one side has contributed.
* With no carry, Y is at least X on these digits. Strictness is
  equivalent to a contribution from at least one side.

The empty prefix satisfies the invariant. The circuit checks that
the next digits and two full adders preserve it. After the last carry,
equality is possible exactly when both sides are empty. Dropping
the second carry gives a false induction step, rejected by both
checkers. Readback tests the gates on 1,024 inputs in each of the
six orders. The shared proof uses one digit theorem and five
substitutions.

| Proof | Instructions | Bytes | zstd bytes |
|---|---:|---:|---:|
| Six proofs | 145,604 | 1,389,713 | 371,133 |
| Shared | 25,209 | 238,477 | 175,591 |

The saving of 120,395 instructions applies to this comparison alone.
Lean proves the geometric identity, the pairing of fields, composition
and the loop consequence. The Micromath target here is the digit
invariant, separate from the complete Four Colour proof.

```sh
python3 -B opening_sum.py "$UM" "$CURRICULUM" "$DK" "$OUTPUT"
```

SHA-256 digests

```text
challenge.umd   29d9430c200f3f02c0dbc9554f445f61cf0662e1ed1a1c7a91b9ae4f284b9ffd
direct/all.ump  9e80936cdd200ab1dcf356a6e95da61a22dbf116c656969ea58f41bcb952ece4
shared/all.ump  721048a1346ca3fea6535703768e8798e8763e3ad971e04f684d3668cfbafc4c
```

## Paired changes on a wheel

Give a wheel centre 0 and its six rim vertices colours 1 2 3 1 2 3.
For the split into pairs 0,1 and 2,3 the two 1s are connected via
the centre and each 2 is connected to its adjacent 3. A round
flips whole components. Its mask on the rim reads a b b a c c.
Rotating this list gives the other two pairings.

In either bit of the colour, each mask bit contributes the same
change twice. The parity of the six entries is preserved. The
circuit allows arbitrary initial bits, the three mask bits and a
common increment bit. Readback checks all 1,024 assignments per
rotation. Both checkers reject a mask that splits one pair.

| Proof | Instructions | Bytes | zstd bytes |
|---|---:|---:|---:|
| Three proofs | 155,669 | 1,500,091 | 531,424 |
| One proof with reindexing | 52,277 | 503,023 | 380,094 |

This saves 103,392 instructions in the parity test. Lean establishes
the [actual components and two-round escape](../../../../lean/fourcolor-classical/compositional#two-rounds-and-a-stack).
The local comparison does not change the full proof count.

```sh
python3 -B paired_wheel.py "$UM" "$CURRICULUM" "$DK" "$OUTPUT"
```

SHA-256 digests

```text
challenge.umd   81091592728dde4ce4cc08a34bb987725dbd7ad22c39383bf6fd0bc59a1a0bb7
direct/all.ump  ac448aad3f22476f9e3c002ad13098d7b41ef808b2d4034a8d1480f36f703f68
shared/all.ump  0fc6b35d12ba3bc202e108f838fe6373748a8f71ab4f20f40d1aa74d2ca85c8d
```

## Sliding a pentagon seam

Cut a labelled ten-cycle at two opposite gaps and read the two
five-site runs. Ask that the whole rim be proper and that each
run close to a proper pentagon using all four colours. If the
two first letters agree, advancing the cut by one position
preserves the answer. Each panel receives the letter it lost.

[The script](panel_slide.py) proves the equivalence at all five
cuts. Each of the twenty input bits belongs to one of the ten
sites, which each carry a pair of bits. Readback tests every labelled
word, including improper words. At a given cut 8,400 words pass
the panel test, of which 3,600 have the required equality.
Both checkers reject the version that drops this equality.

| Proof | Instructions | Bytes | zstd bytes |
|---|---:|---:|---:|
| Five direct proofs | 332,592 | 3,264,770 | 1,302,087 |
| One proof with reindexing | 68,780 | 654,622 | 515,977 |

This saves 263,812 instructions on the same local challenge.
[Lean uses the slide in a positive decomposition of a Kempe class](../../../../lean/fourcolor-classical/compositional#two-pentagons-in-a-decagon).
The full Micromath certificate count is unchanged by this experiment.

```sh
python3 -B panel_slide.py "$UM" "$CURRICULUM" "$DK" "$OUTPUT"
```

SHA-256 digests

```text
challenge.umd   b530f9a7aa8165644f71d3b03cd22b7f88347c50da0c959e52b082d1721b850f
direct/all.ump  dfeef76463bdfd6a92bc3f2aaa8ba55780731a366a7354725bd03c9984002bc3
shared/all.ump  a92fd8aafddb46d7e1886de28831ffc868a8e7096f3e2202f8b99879b1ed8117
```
