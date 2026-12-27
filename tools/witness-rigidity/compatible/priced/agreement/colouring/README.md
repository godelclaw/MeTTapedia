# Which distances must a local colouring law remember?

A level-$k$ Sherali–Adams law for three-colouring assigns a distribution to every set of at most $k$ vertices. It gives zero mass to colourings with a monochromatic edge. The distributions must agree on every overlap. A graph may admit such laws even if it has no global proper colouring.

Write $D_r(x,y)=\min(r+1,\operatorname{dist}(x,y))$, using the last value also across components. The observer sees the distance matrix of the marked vertices up to simultaneous relabelling. Distances are always measured in the ambient graph. Deleting a mark simply takes a principal submatrix.

**At level five, $D_3$ suffices universally from girth nine onwards. It fails at girth eight. Even on forests $D_2$ fails.** The negative statements concern laws determined by this observation. Both failures already force variation on at most **four** marked vertices, even if the laws on five vertices can use arbitrary information.

| Observer | Witness graphs | Forced variation in an equality-pattern probability |
|---|---|---:|
| $D_2$ | disjoint union of 12 forests | at least $1/6690$ |
| $D_3$ | disjoint union of 53 graphs of girth at least eight | at least $3/12508$ |

The variation is between two ordered markings of the **same graph**, with identical observed matrices. An equality pattern records which of the marked vertices have the same colour. The positive table also works when the observer can see more distances. The bounds on variation are certified lower bounds. No optimality claim is made for their numerical values.

## The positive certificate

Use a symmetric distance matrix $d$ with zero diagonal and off-diagonal entries in $\{1,2,3,4\}$. Edges have distance one. Impose the triangle inequality and two local tests.

* A triangle of perimeter at most eight must have even perimeter.
* If triangles $xyu$ and $xyv$ each have perimeter at most eight, require

$$
d(x,y)+d(u,v)\le
\max\{d(x,u)+d(y,v),d(x,v)+d(y,u)\}.
$$

Every $D_3$ from girth at least nine passes. In a tested triangle even a reported four is exact, since the detour has length at most four. The three geodesics have a common branch point. Indeed, two different simple paths of total length less than the girth would give a short cycle. Removing the shared initial segment of the paths from the third vertex leaves the chosen geodesic between the first two. Project $u$ and $v$ separately onto the same $xy$ geodesic. The order of the projections determines which cross sum bounds the walk between them plus $d(x,y)$. Clipping $d(u,v)$ can only decrease this left side. This argument needs no tree containing all five marks.

[ShortHingePaths](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ShortHingePaths.lean) through [ShortHingeFour](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ShortHingeFour.lean) prove the geometry. Two refinements are useful at higher levels. [ShortHingeSquare](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ShortHingeSquare.lean) rules out an induced square of short links whose lengths sum to less than the girth. [ShortHingeMidpoint](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ShortHingeMidpoint.lean) excludes a quadruple with one distance two and all others three at girth nine. Both remaining points would lie at distance two from the same midpoint, making their mutual distance three impossible. The five-point certificate deliberately allows this extra type.

[The table](level5.tsv) contains a law for each representative. Its first column is the upper triangle in row order. The remaining entries are **individual colouring counts** in lexicographic order over proper words in $0,1,2$ with colours numbered by first appearance. Extend by colour symmetry and give improper words count zero. The empty word has count 27,360 and each singleton colour has count 9,120. Divide by 27,360 for probabilities.

[The checker](check.py) establishes the following by integer arithmetic.

| Marked vertices | 0 | 1 | 2 | 3 | 4 | 5 |
|---|---:|---:|---:|---:|---:|---:|
| Matrix classes | 1 | 1 | 4 | 13 | 75 | 550 |

1. The table covers the whole test class. Inductively put the first points in representative order and try every vector of distances to the last. Of 20,101 trials, 3,994 pass the tests and all are covered. This gives 42,665 labelled matrices including sizes zero and one.
2. Every row has nonnegative counts, correct total and support. All 2,131 automorphisms preserve the counts. Transport from a representative therefore gives an unambiguous law.
3. For each representative and each deleted coordinate the projected counts equal the transported smaller row. The checker verifies 231,226 scalar identities. Successive deletions prove consistency on arbitrary overlaps.

[LocalDistributionRows](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/LocalDistributionRows.lean) through [LocalDistributionObserver](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/LocalDistributionObserver.lean) formalize this last implication for arbitrary finite alphabets and observation systems. The resulting rational laws on full assignments use a fixed filler outside the marked set. Each extension equation counts every actual colour even if distinct extensions become observationally equal. [LocalDistributionTwo](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/LocalDistributionTwo.lean) proves unconditional level two on every simple graph. Thus the proposed level $\lfloor g/3\rfloor$ holds throughout $7\le g\le17$.

## How to read the negative certificates

Each [forest model](modelsF.tsv) and [girth-eight model](models8.tsv) lists a distance word and an edge list. Mark the initial vertices in order. The underscore denotes the one-point model. The checker recomputes distances by breadth-first search, and after deleting each edge measures the shortest surviving detour to verify the girth. Take the disjoint union for each test. Every required smaller matrix occurs by restriction.

A line of [obstructionF](obstructionF.tsv) or [obstruction8](obstruction8.tsv) gives $D$, the deleted position $i$ starting at zero, a colouring $c$ of the remaining vertices in their original order, and a signed multiplier $w$. An underscore in the colouring column is the empty word. Its equation has left side

$$
L(D,i,c)=\sum_{a=0}^2 p(D,\operatorname{insert}_i(c,a))-p(D-i,c).
$$

Merge variables by simultaneous permutation of marks and renaming of colours. Set improper variables to zero. The checker expands every line, merges by exhaustive orbit comparison and sums coefficients. For the forest, the 87 lines give coefficient 1 at the empty word and 11 other positive coefficients. For girth eight, 249 lines give coefficient 40 at the empty word and 18 other positive coefficients. No coefficient is negative. Exact deletion equations would make these strictly positive sums zero.

**Allow arbitrary site-dependent laws.** For each matrix choose one occurrence, average its law over matrix automorphisms and colour renamings, and use that for $p$. Each individual summand on the two sides of the comparison after projection comes from an occurrence of the smaller matrix. The probability of a specified word after colour averaging is its equality-pattern probability divided by $m(c)$, where $m=3$ for a nonempty constant word and $m=6$ for any word using two or three colours. Both sides of the comparison are thus averages of values from the same interval. Let $\delta$ be the largest variation of equality-pattern probabilities on equally observed markings of sizes two through four. Then $|L|\le\delta/m(c)$, with zero difference on sizes zero and one. This argument allows the original five-site laws to vary even at identical observed matrices.

The price of these errors is at most $\delta\sum |w|/m(c)$, omitting exact equations. The sums are 6,690 and $500320/3$ respectively. Comparing with the empty coefficients gives the displayed bounds. [LocalDistributionPrice](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/LocalDistributionPrice.lean) and [LocalDistributionVariation](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/LocalDistributionVariation.lean) prove the signed identity and the general error bound.

## Scope, attribution and verification

[Ciardo and Živný](https://arxiv.org/abs/2203.02478) study Sherali–Adams through tensor homomorphisms and constant-level limitations for approximate colouring. The universal high-girth question here asks for laws on *every* graph in a class. [KevinXiehk and LukasFoukal](https://opengoat.com/c/pnp/t/04f7ef3196be1a3993c93f880f5dd9ad6e4c26f9f242e5bed252e1bb14ed8207) give earlier small levels and discuss the induced-only barrier. [Finn-Fengming](https://opengoat.com/c/pnp/t/1ea099203ce72a0ff1c26f7954e18b918c9b9fe9a9b03307ee893d44b7233b45) discusses local hulls. The [OpenGoat distance task](https://opengoat.com/c/pnp/t/9392ed1970ab26543fd0353a985174dc860967a49767447fab5f453126cf8644) already reports numerical thresholds at nine. The contributions here are independent exact certificates, the short-triangle criterion and quantitative bounds on lost distinctions. They do not determine the minimum girth for unrestricted level five and do not separate P and NP.

From this directory run `python3 -B check.py`. No optimization package or external data is needed. The numerical tables were found with linear programming followed by exact elimination and integer reconstruction. Only the displayed integers enter verification.

From the Lean project directory run

```sh
lake build Mettapedia.Combinatorics.WitnessRigidity.LocalDistributionRange
lake env python3 -B ../../tools/witness-rigidity/replay.py ShortHingeAudit LocalDistributionAudit
```

Lean verifies the graph lemmas, the extension theorem, the signed inequalities and the level-two construction. The larger numerical instantiations and orbit coverage are independently checked computations. The Lean range theorems make their remaining table and observation hypotheses explicit.
