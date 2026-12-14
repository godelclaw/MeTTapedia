# A colouring from ten short schedules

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

The [one-page explanation](../../../../papers/benxiv/goertzel_4cp.pdf#page=9)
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
