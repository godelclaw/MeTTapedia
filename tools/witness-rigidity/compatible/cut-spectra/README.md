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
