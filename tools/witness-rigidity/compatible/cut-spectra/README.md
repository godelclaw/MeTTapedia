# Which cuts lose rank in small characteristic?

A cut $A\mid B$ gives a matrix $M_{A,B}$ whose rows and columns are assignments of three labelled colours to $A$ and $B$. The entry is one precisely when the union colours **every edge** properly. Colours may be unused. Removing improper half-colourings removes only zero rows and columns. Checking just the crossing edges on unrestricted halves would change the problem. For instance, an internal triangle and an isolated vertex on the other side admit improper assignments that pass the crossing test.

Swapping sides transposes the matrix. Each global colouring specifies exactly one nonzero entry for every cut, so projections of a single list of colourings suffice. All counts below are for unordered cuts. The tables and optimal orders are exact finite computations. The conclusions concern these flattenings and fixed vertex orders. They give no bound here for a circuit allowed to change order or share arbitrary internal gates.

## Heawood and Grötzsch

[OpenGoat question](https://opengoat.com/c/pnp/t/0bed0a8de5ca48238aa35274bfa2edd531c801f37aacee322bdb31f0a94a76ed) · [Heawood orbit table](heawood.csv) · [computation](other_cuts.py)

Heawood has 2,106 proper colourings. Of 8,192 cuts, **379 have different ranks** over $\mathbb F_2$ and $\mathbb Q$. These are exactly the following classes, grouped by smaller side and rank pair.

| Smaller side | Binary rank | Rational rank | Multiplicity |
|---:|---:|---:|---:|
| 6 | 60 | 62 | 28 |
| 7 | 96 | 105 | 84 |
| 7 | 118 | 124 | 21 |
| 7 | 156 | 166 | 28 |
| 7 | 198 | 201 | 21 |
| 7 | 202 | 204 | 168 |
| 7 | 300 | 304 | 28 |
| 7 | 336 | 339 | 1 |

The empty cut has ranks $(1,1)$. Of the 1,716 balanced cuts, the point–line partition alone attains both maxima, $(336,339)$. Both minima, $(96,105)$, occur on the same 84 cuts.

**Reading the full table.** Points $0,\ldots,6$ and lines $7,\ldots,13$ each correspond in order to the nonzero three-bit vectors $1,\ldots,7$. A point lies on a line when their dot product vanishes over $\mathbb F_2$. Bit $i$ of the mask records membership of vertex $i$. Take the least mask under side exchange and the following 336 permutations. Each ordered basis defines a linear map on points and hence a permutation of the lines by incidence. There are $7\cdot6\cdot4=168$ choices. Allow also the duality that exchanges corresponding points and lines. The program checks every permutation against the edge set, disjointness of the resulting classes and coverage of all masks modulo complement. There are 80 orbits. Relabelling the vertices only permutes rows and columns, possibly followed by transposition.

**The best fixed order.** Every order visits a balanced cut. The following order attains its lower bounds for the maximum prefix rank in the two fields simultaneously. Both profiles include the empty and full prefixes.

```text
order    13 5 12 6 11 4 9 8 10 7 3 2 1 0
F2        1 3 6 12 24 48 60  96 84 84 63 21 9 3 1
Q         1 3 6 12 24 48 62 105 84 84 63 21 9 3 1
```

[The order check](prefix_ranks.py) also computes the optimum for every subset by deleting the last vertex. For a rank function $r$ the recurrence is $D(\varnothing)=r(\varnothing)$ and $D(S)=\max(r(S),\min_{v\in S}D(S\setminus\{v\}))$ for nonempty $S$.

**Grötzsch.** The Mycielski graph of the 5-cycle has the zero matrix on all 1,024 cuts over every field. Suppose the apex is red. Every shadow is nonred. Recolour each red original with its shadow's colour. The changed originals form an independent set and each shadow sees its original's two neighbours. This would give a two-colouring of the odd cycle.

## The Heawood optimum over every field

For a fixed vertex order take the maximum rank over all its prefix cuts. The [Lean theorem](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ColourCutOptimal.lean) gives the **minimum of this maximum** over all orders. One order attains it simultaneously in every field. The order used in this proof moves vertex 2 from twelfth to ninth place relative to the binary and rational computation above.

| Characteristic | Minimum peak rank |
|---|---:|
| 2 | 96 |
| 3 | 99 |
| 5 | 102 |
| 0 or any other prime | 105 |

The order is $13,5,12,6,11,4,9,8,2,10,7,3,1,0$. The distinction between characteristics 3 and 5 arises even though the number of colours is three. For comparison, one edge has matrix $J-I$ with determinant 2. That single-edge matrix loses rank only in characteristic two.

[The flattening definition](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ColourCut.lean) allows full words on both sides, reading only the coordinates on the relevant half. Repeating rows and columns does not affect rank. The projection theorem proves that restriction to sample words retains exactly the same rank when each proper colouring agrees with a sample on each respective half. The [Grötzsch proof](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ColourCutMycielski.lean) treats every cut directly via the apex recolouring argument.

**The lower bound.** Every order visits a set of seven vertices. [Six explicit maps](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ColourCutSymmetry.lean) act on the incidence graph. The [coverage test](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ColourCutBalanced.lean) proves that the images of 19 masks, also allowing side exchange, cover exactly the 3,432 labelled subsets of size seven. This tests a truth table indexed by all $2^{14}$ subsets against two independently calculated cardinality thresholds. On 18 seeds, [triangular minors](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ColourCutTriangles.lean) of order 105 work over every field. Each certificate lists 105 whole colourings. Taking a prefix from one and a suffix from another gives a failed edge below the diagonal and a proper colouring on the diagonal.

**The upper bound.** For each unbalanced prefix of the displayed order, the [short side](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ColourCutOrder.lean) has at most 96 internally proper assignments. The [projection check](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ColourCutProjection.lean) covers even the internally proper assignments that might fail to extend. At the middle mask 14960, each side has 132 proper assignments. The [same test](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ColourCutMiddle.lean) reduces the full matrix to a $132\times132$ matrix $A$.

**Why the middle rank changes.** The nonzero Smith factors computed over the integers are

$$
1^{[96]},\quad 2^{[3]},\quad 6^{[3]},\quad 120,\quad 360,\quad 1080.
$$

Exponents in brackets denote multiplicities. Append 27 zeros to get $d_0,\ldots,d_{131}$. In any field, the nonzero images form an initial segment of length $r$ given by the table. The [rank proof](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ColourCutRank.lean) uses two direct checks, so it needs no assumption about the software for Smith reduction.

* The first $r$ [pivot combinations](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ColourCutPivots.lean) of rows of $A$ vanish before their pivot positions and have $d_i$ on the diagonal. This gives rank at least $r$.
* From index $r$ onward the [relation combinations](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ColourCutRelations.lean) have coefficients forming a unit lower triangular matrix on the last $132-r$ coordinates. Every entry of product row $i$ is divisible by $d_i$, with exact zero required for $d_i=0$. These $132-r$ independent vectors annihilate the matrix in the field. Thus the rank is at most $r$.

The [product](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ColourCutProduct.lean) packs 132 binary columns at intervals of 20 bits. Coefficients use 12 bits with a common bias of 2,048. Since $132\cdot2^{12}<2^{20}$, [ordinary integer arithmetic](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ColourCutDigits.lean) computes all dot products without carries between columns. Subtract the bias product only after extraction. Lean verifies the rank statements and the stated optimum. The Smith list as an integer classification and the census of all 80 orbits are computational results.

**Context.** These are instances of the prefix matrices used in [Nisan's rank method](https://doi.org/10.1145/103418.103462) for noncommutative algebraic branching programs, with a colour letter per vertex in a prescribed order. [Work on counting colourings by cutwidth](https://arxiv.org/abs/2110.02730) relates compatibility ranks to the field and the number of colours. Here the internal edge constraints are retained, all orders of one graph are covered, and the proof is unconditional. An unrestricted circuit need not have a small factorization across a single vertex prefix.

**Checking the data.** [The generator](heawood_proof.py) reconstructs the samples and the two triangular certificates. It chooses pivot columns by the gcd of their entries in the remaining Hermite rows. For the upper certificate it applies the same procedure to the transpose. Dividing each nonzero Hermite row by its diagonal and completing with identity rows gives a unit upper triangular matrix $Z$. The rows of $Z^{-T}$ give the needed relations after the corresponding row permutation. The generator checks the products directly. An independent elimination uses pairs of half assignments over eleven prime fields. Deleting a duplicate matrix row preserves rank while failing projection coverage, a control against conflating the two checks.

From this directory with python-flint 0.9.0, run

```sh
python3 -B heawood_proof.py
```

From the Lean project directory, [the audit](../../ColourCutAudit.lean) and its isolated kernel check run with

```sh
lake build Mettapedia.Combinatorics.WitnessRigidity.ColourCutOptimal Mettapedia.Combinatorics.WitnessRigidity.ColourCutMycielski
lake env python3 -B ../../tools/witness-rigidity/replay.py ColourCutAudit
```

## Petersen and the two cubic graphs on 12 vertices

[OpenGoat question](https://opengoat.com/c/pnp/t/ca1af245f0cf6b8508638403aa7353194dfba7a25d4f5852a36a8cf12441ad22) · [joint Smith histogram](cubic.csv) · [computation](cut_spectra.py)

**Prior calculation.** lv1xx reported the binary and rational ranks in [finding 3273051](https://opengoat.com/c/pnp/t/565f10278fa96238125f512987ffd63ff309725833bacad3e8dcf2dab621cdb9). Independent calculation agrees on all 43 bins of graph, number of crossing edges and rank pair. The present table gives the **integer invariant factors**, hence ranks in every characteristic. We distinguish the 12-vertex graphs by the number of pentagons. To translate our vertex indices to those of that finding, take the image of each vertex in order.

```text
Petersen   0 1 2 3 4 5 6 7 8 9
Cubic8     1 5 0 4 7 9 2 3 10 11 6 8
Cubic9     0 2 3 1 7 6 8 9 5 4 10 11
```

| Graph | Colourings | Balanced cuts | Binary range | Rational range | Rank drops in characteristics 2, 3, 5 respectively |
|---|---:|---:|---:|---:|---:|
| Petersen | 120 | 126 | 26–54 | 27–54 | 6, 0, 6 |
| Cubic8 | 288 | 462 | 44–126 | 46–126 | 38, 2, 0 |
| Cubic9 | 264 | 462 | 44–108 | 44–108 | 18, 0, 0 |

Counts of drops are relative to rational rank. All other characteristics agree with characteristic zero. In the CSV each row gives the number of unit factors, the list of remaining nonzero factors, and the number of cuts with exactly these data and cut size. Integer row and column operations used in Smith reduction are invertible over every field. Thus count all listed factors including units, omitting precisely those divisible by the characteristic if positive.

* On the six Petersen cuts of size five the factors are 24 ones followed by $5,5,10$. Rank **24 in characteristic five** improves the binary upper bound 26 for triangular submatrices of the support. Indeed a triangular submatrix with a nonzero diagonal has full rank in every field. All other Petersen cuts in the table have only unit factors.
* Two cuts of Cubic8 have 55 ones followed by $3,36$. Their ranks are 57 over the rationals, 56 in characteristic two and 55 in characteristic three.
* On Cubic9 the only nonunit case consists of 44 ones and ten twos. Even with equal rank ranges the fields disagree on 18 cuts.

## Reproduction

Run in this directory with Python 3.10 or later and assertions enabled. The first calculation uses only the standard library. The full CSV files are generated locally. Each row of `cuts.csv` includes the cut edges, the two boundary sizes and the distinct row and column counts including zero for the unrestricted assignment alphabet.

```sh
python3 -B other_cuts.py > other_cuts.csv
python3 -B prefix_ranks.py
python3 -B cut_spectra.py > cuts.csv
python3 -B tables.py heawood | diff -u heawood.csv -
python3 -B tables.py cubic | diff -u cubic.csv -
```

Binary elimination uses XOR. Rational elimination clears a pivot by integer cross multiplication and divides out common factors. The cubic matrices use integral Smith reduction by Euclidean division. If a cleared pivot fails to divide a remaining entry, adding its row to the pivot row allows a strictly smaller positive pivot. Once the pivot divides the block, subsequent operations within the block preserve divisibility.

The second check uses [python-flint](https://python-flint.readthedocs.io/) (tested with 0.9.0). It enumerates half-colourings separately, tests crossing edges directly and uses FLINT for ranks and Smith forms. It shares the graph definitions and Heawood orbit partition with the first check. On the cubic graphs it verifies the complete balanced cut index, cut edges, alphabets and every nonzero factor.

```sh
python3 -B other_cuts.py --flint > checked.csv
cmp checked.csv other_cuts.csv
python3 -B check_flint.py
```
