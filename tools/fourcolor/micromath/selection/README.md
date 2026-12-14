# Which distinctions does a colouring need?

The [hand argument](../../../../papers/benxiv/goertzel_4cp.pdf) is on
pages 4–8. The [Lean proof](../../../../lean/fourcolor-classical/MettapediaFourColor/FiveSixEighteen.lean)
starts from embedded geometry. Here the stock Micromath Boolean fragment
checks the local implications, the derived positions, a concrete sphere and
a compositional seam law. The [receipt](receipt.json) gives separate
costs for each proof.

## Six centres determine the positions

Consider a centre x that sees three other centres and misses just y,z.
The **gap** stream proves that if y and z each have two mutually
nonadjacent contacts and the relevant squares have a chord, there is
an induced pentagon x,a,y,z,b. The ten bits describe all unordered
pairs among the five centres other than x. The proof uses the squares
through x and one missing centre, and the squares through the y,z edge
and two neighbours of x. The exported proof uses 52,502 instructions.
Readback checks all 1,024 assignments, including 36 satisfying its
premise. [The contact proof](../../../../lean/fourcolor-classical/MettapediaFourColor/SixContactCycle.lean)
shows why this pentagon cannot be filled and why a six-cycle results.

The **diagram** proofs use three symbolic rows indexed modulo six.
C denotes a centre, H a shared five, P a private five.

| Vertex | Neighbours | Role |
|---|---|---|
| C(i) | C(i±1), H(i−1), H(i), H(i+1), P(i) | i modulo 3 |
| H(i) | C(i−1), C(i), C(i+1), P(i±1) | 3 |
| P(i) | C(i), H(i±1), P(i±2) | i+1 modulo 3 |

The translator reads the three neighbourhood definitions in
[SixContactFrame](../../../../lean/fourcolor-classical/MettapediaFourColor/SixContactFrame.lean)
and independently generates the 96 directed incidences. Changing a
private edge in the source text must break the comparison. The proof
compares all edge constraints with pairwise inequality of the four
names. The direct proof costs 123,537 instructions and the regrouped
proof costs 4,867 on the identical diagram statement. No example
numbering enters this input. The geometric proof that the positions
exhaust the graph remains in Lean.

## Independent check on a concrete rotation

Take the [18-vertex rotation](../../../../lean/fourcolor-classical/MettapediaFourColor/EighteenContact.lean).
Its six centres in order are 1, 5, 4, 11, 16, 7. Give them roles
0, 1, 2, 0, 1, 2. A private neighbour gets the next role modulo three.
All shared neighbours receive role 3. Assign one arbitrary two-bit name to
each of the four roles, using the same name at every occurrence.

The whole field is proper exactly when the four names are distinct.
Each edge tests one of the six unordered inequalities. Conversely the
edges 1–5, 5–4, 4–11 witness the three pairs among roles 0, 1 and 2.
Vertex 0 touches 1, 5 and 4, witnessing all three pairs with role 3.

The graph-independent statement in Lean is
[ContactBelt.on_roles](../../../../lean/fourcolor-classical/MettapediaFourColor/ContactBelt.lean).
The test on a pair of roles is required precisely when an edge realizes
that pair. This works even if a role repeats or an edge lies inside a
role. Such an edge would ask a name to differ from itself.
The geometric hypotheses for the periodic choice prevent this.
The result characterizes assignments that factor through the chosen
roles. There is no claim that every possible colouring has this form.

| Proof of the identical Boolean statement | Exported instructions |
|---|---:|
| Direct Boolean derivation on eight input bits | 125,105 |
| Project and regroup the same inequalities | 4,867 |

Both challenges have identical bytes. Each contains the conjunction
over the original 96 incidences, including repeats. The builder orders
the two endpoints of an inequality consistently in both proofs.
The second prover keeps inequality terms opaque. It projects the facts
from one conjunction and rebuilds the other one, in both directions.
A missing fact makes the construction fail. The saving is local to this
description of a fixed field on the example.

## What might be forced before choosing colours?

The contact graph keeps only the vertices of degree six and their mutual
edges. A vertex splits if it has two nonadjacent neighbours in that graph.
These Micromath statements use ordinary undirected edge bits.

| Case | Boolean theorem | Exported instructions |
|---|---|---:|
| four | On four vertices, if every square has a chord then some vertex does not split | 13,121 |
| five | On five vertices, if every square has a chord and all vertices split then vertex zero has at most two neighbours | 82,886 |
| rim | On a cyclic six-link, no separated marked pair iff the marks are empty, a singleton or a consecutive pair | 17,206 |
| tip | On the three legal codes, adding one modulo three stays legal, changes the input and preserves and reflects equality | 6,741 |

Relabelling gives the five-vertex conclusion at each vertex.
[ContactSelection](../../../../lean/fourcolor-classical/MettapediaFourColor/ContactSelection.lean)
proves the missing-neighbour argument directly. Lean also supplies
the square and facial hypotheses from the sphere, counts the outside
neighbours and proves actual colouring reconstruction.

## Counting around a heptagon

Each spoke has three bits. Bit s says its rim vertex is a six. Bit a
says the first exterior position is a five. Bit b makes the same test
at a second exterior position, present only for a six. Count a point
for each true bit in the triple (¬s, a, s ∧ b). For k spokes let N
be the total. The statement proved in each stream is

    N < 2k + 1   and   (every present exterior position is a five ↔ N ≥ 2k).

[The counter](shell.h) computes unary thresholds through 3k. Each new
spoke contributes zero to three points. Two reusable steps prove the
upper bound and characterize equality. They treat the lower thresholds
on preceding spokes as arbitrary propositions. The second exterior
position and the rim test depend on the same s throughout.

| Spokes | Exported instructions | Assignments checked on readback |
|---:|---:|---:|
| 1 | 3,741 | 8 |
| 2 | 14,362 | 64 |
| 7 | 16,206 | 2,097,152 |

Readback compares the exported inputs and outputs with an independent
binary sum across all assignments. This computation checks the translation.
The streams prove the implications by composition. The [Lean shell
proof](../../../../lean/fourcolor-classical/MettapediaFourColor/HeptagonalShell.lean)
also shows why those positions denote distinct vertices under the
all-five exterior assumption. Euler allows only thirteen fives in that
sphere. The Micromath statement assumes no embedding and proves only
the count.

## Reusing a seam law

Let A be the validity of the seam so far, B equality of the phase
words so far, and x,y the next left and right phases. The visible
adjacent bits are x and the complement of y. Prove once that

    (A ↔ B) → ((A ∧ ¬(x ↔ ¬y)) ↔ (B ∧ (x ↔ y))).

This lemma by itself takes 4,331 exported instructions. Instantiate
it with the previous pair of formulas and two new projections.
Both prefixes start with the same arbitrary guard. A true guard
gives the seam test. The derivation of the schema and base case
costs 6,791 prover input steps in each run, regardless of height.

| Rows | Exported instructions |
|---:|---:|
| 1 | 4,390 |
| 2 | 4,444 |
| 8 | 4,768 |
| 32 | 6,064 |

The measured increment is 54 per additional row. One row tests the
Boolean base step. [CylinderCut](../../../../lean/fourcolor-classical/MettapediaFourColor/CylinderCut.lean)
proves the geometric statement for all heights h ≥ 2. The exact test of
two *fixed* fields needs at least 2^h one-way states at this cut, while
the constant phase-zero field always gives a complete colouring.

## Replay and trust boundary

Use [Mirek Olšák's Micromath](https://git.olsak.net/mirek/Micromath.git)
at revision `a0be60c64bb4f63d30dc090b81d2820c3cb2d764` and the stock
build prerequisites in the [parent guide](../README.md). From this
directory set UM to its checkout and choose a fresh output directory.

```sh
python3 check.py "$UM" run
cmp run/receipt.json receipt.json
```

[build.c](build.c) adds projections and definitions to the stock Boolean
foundation. [prove.c](prove.c) constructs a stream for the resulting
challenge. [check.py](check.py) reads the named terms back from Micromath,
checks that there are no new premises, and tests both sides separately.
It recomputes the roles from the Lean rotation and compares them with
the stated roles. For the rotation it checks the ordered lists of
all six inequalities and all 96 dart tests on all 256 name assignments.
It exhausts all shell inputs and all cases through ten bits. At larger
strip heights it tests constant phases and individual flips on each side.
These are translation checks. Both the stock solution checker and the
independent C checker verify the actual proof streams on all inputs.
There is no kernel theorem equating the two proof-system encodings.

The setup, derive and apply counters measure input steps before export.
For regrouping, derive includes the projection and reassembly proof.
For strips, apply includes each use of the shared law and modus ponens.
Exported counts come from decoding the resulting MiPROOF streams up to
END. They exclude the input snapshot, search, geometric recognition,
the Lean induction, and the computation involved in running either checker.
