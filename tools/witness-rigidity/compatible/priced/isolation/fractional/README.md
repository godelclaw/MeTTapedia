# An exact gap between fractional covers and filter assignments

[The cyclic example](../choices/README.md#three-sites) has a sharp invariant certificate. Can such certificates always recover the optimum for clipped product loads? Already with three sites, two lists and three labels the answer is no.

| Normalized per-triple units | Maximum served | Minimum missed |
|---|---:|---:|
| Sequential choices | 1,293 | 435 |
| Any valid choice of columns | 1,293 | 435 |
| Fractional relaxation | 1,307 | 421 |

Use 36 rows, each with a single solution. The two lists have label sets $1,2,3$ and $b,c,d$ respectively, with corresponding positions in the two lists. The matrix of intersection sizes is
$$
\begin{pmatrix}1&1&1\\2&3&10\\3&5&10\end{pmatrix}.
$$
Every outcome pair occurs. The two load vectors are three times $(1,5,6)$ and $(2,3,7)$. Divide triple loads and capacity by $3^3$. This gives capacity 84 with total demand 1,728. For the actual $36^3=46{,}656$ inputs at capacity 2,268 per label word, the minimum number unserved is **11,745**. [ServiceMatrix](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ServiceMatrix.lean) constructs the isolation lists for any positive intersection matrix. [ServiceGapRows](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ServiceGapRows.lean) proves the exact physical bound for this one.

## The relaxation

A **pool** gives the outcome of both lists at each site. A **tile** specifies a list and outcome at each site. A tile contains every pool agreeing on those outcomes. Two tiles are disjoint precisely when some site uses the same list with distinct outcomes. A separated rule partitions the pools into tiles, one for each label word.

A fractional cover assigns nonnegative rational coefficients to tiles so that the sum over tiles containing any given pool is one. An actual partition gives coefficients in $\{0,1\}$. Mixing valid rules also gives a fractional cover. The example proves the converse can fail even for optimizing a clipped product score.

The score $S$ of a tile is the smaller of 84 and its product load. A [no-signalling table](../masks/README.md#which-signed-tables-have-invariant-totals) $U$ has the same total on every fractional cover. Check the identity first on deterministic response tables using the pool equations, then extend by additivity. Thus $U\ge S$ certifies an upper bound against the entire relaxation. See [SpliceFraction](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/SpliceFraction.lean) and [SpliceFractionPower](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/SpliceFractionPower.lean). This is the finite incidence viewpoint studied for [classical processes](https://arxiv.org/abs/1507.01714) and [multisystem measurements](https://arxiv.org/abs/2209.04474). Here both optima refer to one explicit load objective.

## Matching fractional certificates

Use $U=S+s$. The following table specifies $s$ up to permutation, with unlisted entries zero.

| Tile | 223 | 233 | 23d | 2cc | 333 | 33d | 3cc | 3dd | bdd | ccc |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Slack | 16 | 49 | 35 | 15 | 43 | 56 | 12 | 49 | 14 | 27 |

The sum over $1,2,3$ in any slot equals the sum over $b,c,d$, with the other entries fixed. Summing over the all-first-list rule gives 1,307. [ServiceGapTable](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ServiceGapTable.lean) and [ServiceGapUpper](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ServiceGapUpper.lean) verify these identities.

Write $a$ for any of the first list's three outcomes, independently at each occurrence. Give each ordered tile the following weight in sixths, again up to permutation.

| Tile | aac | abd | acd | bbb | bbc | bcc | cdd | ddd |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Sixths | 2 | 3 | 1 | 6 | 4 | 2 | 2 | 6 |

Every pool has weight one. No tile receiving positive weight has positive slack. Therefore the fractional optimum and the least invariant upper bound are both **1,307**. For products of $n$ local scores the fractional optimum is exactly $1307^n$. See [ServiceGapSixths](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ServiceGapSixths.lean) and [ServiceGapOptimum](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ServiceGapOptimum.lean).

## Five pools suffice for the integral obstruction

Suppose a partition has total slack below 14. Every selected tile has slack below 14.

1. With $(3,d)$ at all three sites, the only possible tile is $ddd$.
2. With $(2,c)$ everywhere the tile must use exactly one $c$. The tile $222$ would overlap $ddd$, and two or more occurrences of $c$ cost too much slack. Relabel the sites so the tile is $c22$.
3. Now supply outcome $2$ everywhere for the first list. For the second list take $dbd$ and then $ddb$. Each chosen tile needs the $b$ to be disjoint from $ddd$, and a $d$ at the first site to be disjoint from $c22$. Using the remaining $d$ would incur slack 14. This forces $db2$ and $d2b$, which overlap.

The test uses the first two pools and two of the three permutations in step 3. [ServiceGapConflict](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ServiceGapConflict.lean) verifies the finite implications and [ServiceGapIntegral](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ServiceGapIntegral.lean) derives the contradiction. A sequential policy attains 1,293. Start with the second list, continue with it while every previous outcome is $d$, then switch permanently to the first list.

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.ServiceGapRows
lake env python3 -B ../../tools/witness-rigidity/replay.py ServiceGapRowsAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/fractional/covers.py
~~~

The control enumerates all exact covers by branching on the first remaining pool, among 729 pools and 216 candidate tiles. Of 154,952 partitions, 1,056 attain the maximum. It also checks the two certificates and runs the attaining policy on all 46,656 physical inputs.

## The gap survives joint choices

Multiply the locally clipped scores over $n$ triples. Allow the chosen lists at **every** site to depend on the entire label word. If $I_n$ is the largest score of such a valid rule, then
$$
1293^n\le I_n\le (3907/3)^n,\qquad
\frac{I_n}{1307^n}\le(3907/3921)^n.
$$
The lower bound repeats the sequential policy. The upper bound even holds for packings that leave some pools uncovered. It gives a factor greater than four by 388 triples. The exact integral growth rate remains open here. A single capacity pooled across triples would define a different objective.

We use a weighted version of the orthogonal representation argument in [Lovász, *On the Shannon Capacity of a Graph*](https://people.orie.cornell.edu/miketodd/orie6327/lovshannon.pdf#page=1). Choose a handle $h$ and vectors $v_t$ in rational coordinates with nonnegative coordinate weights. Require disjoint tiles to have orthogonal vectors and
$$
0\le S(t)\le\langle h,v_t\rangle,\qquad
\|v_t\|^2\le\langle h,v_t\rangle.
$$
Expand $\|h-\sum v_t\|^2\ge0$ over selected tiles to bound the total by $\|h\|^2$. Products preserve these inequalities. Two disjoint product tiles are disjoint in some factor, so their tensor vectors are orthogonal. See [PackingBound](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PackingBound.lean) and [PackingTensor](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PackingTensor.lean). The next two contributions combine by weighted direct sum in [PackingSum](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PackingSum.lean).

* Give each pool $p$ a coordinate of weight $Q(p)/6$. Use the all-ones handle and the incidence vector of a tile. The nonnegative integers $Q$ sum to 7,506. [The table](vectors.py) uses the digits 0 through 8 in order $1b,1c,1d,2b,2c,2d,3b,3c,3d$, and assigns each weight to every distinct permutation. The cost is 1,251. See [PackingIncidence](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PackingIncidence.lean) and [ServiceGapPool](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ServiceGapPool.lean).
* Use seven orthogonal axes $e_i,f_i$ for $1\le i\le3$ and $g$. They have unit length except $\|g\|^2=3$. Put $E=\sum e_i$, $F=\sum f_i$, and $h=3(E+F)+2g$. Use zero vectors except on twelve tiles as follows.

| Tile up to permutation | Vector | Squared norm and handle product |
|---|---|---:|
| $c22$ with $c$ at $i$ | $E+F-2(e_i+f_i)+2g$ | 18 |
| $b22$ with $b$ at $j$ | $2(E-e_j+2f_j)$ | 24 |
| $db2$ with $d$ at $i$ and $b$ at $j$ | $3(e_i+f_j)$ | 18 |

The second handle has squared norm 66. Scale this inner product by $7/9$, giving cost $154/3$. For all 216 tiles we check
$$
18 S(t)\le 3\sum_{p\in t}Q(p)+14\langle h,v_t\rangle
$$
using the unscaled seven coordinates on the right. The integer checks and their transfer to rational coordinates are in [ServiceGapRays](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ServiceGapRays.lean), [ServiceGapFrame](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ServiceGapFrame.lean) and [ServiceGapResidual](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ServiceGapResidual.lean). The power bound and the comparison with the fractional optimum are in [ServiceGapProduct](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ServiceGapProduct.lean). Linear optimization helped find the weights. The proof uses only the explicit certificate.

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.ServiceGapProduct
lake env python3 -B ../../tools/witness-rigidity/replay.py ServiceGapProductAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/fractional/vectors.py
~~~

The independent control derives disjointness by intersecting sets of pools, checks all 16,416 disjoint pairs, and tests a two-triple policy that mixes sites across triples. Of the 216 score inequalities, 169 hold with equality.
