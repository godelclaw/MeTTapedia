# Which sign patterns survive exact cancellation?

At each cell of a four-by-four array put a permutation $p$ of four letters. Read the cell in two ways, as $\prod_{a=1}^4 X_{a,p(a)}$ or as $\operatorname{sgn}(p)$. Call the matrices $G$ and $S$. The variables are independent over the rationals. We require $\det G=0$ identically and $\det S\ne0$.

**The possible numbers of different labels are 8, 9, 10, 11, 12, 14 and 15.** Requiring distinct entries in each row and each column leaves **14 and 15**, both in the same sign orbit. Every solution has $|\det S|=8$. Here is one maximizer, with labels in one-line notation.

```text
1234 1432 1324 4123
4123 1342 1423 1243
3214 3412 3421 3241
4231 4312 4321 4213
```

These are exact computational results. The exclusions use exhaustive finite enumeration with two checks described below. They have no dependence on evaluations at sampled points. The computation is separate from the [Lean proof of the Laurent minor theorem](../laurent#why-three-constant-ratios-suffice) and does not use it as a filter.

## The orbit table

Number rows and columns from zero. Give a minus sign at $(i,j)$ weight $2^{4i+j}$. Use the least sum in the orbit, in hexadecimal. The group consists of row and column permutations, transpose and **global** negation. A common odd postcomposition of all labels realizes global negation by renaming variables. The table covers all 21,504 sign matrices of absolute determinant eight.

| Orbit | Size | All attainable label counts | Distinct within every row and column |
|---|---:|---|---|
| 0124 | 192 | none | none |
| 0125 | 1,152 | none | none |
| 0127 | 1,152 | none | none |
| 0136 | 1,152 | none | none |
| 0137 | 1,152 | none | none |
| 016a | 1,152 | 10 | none |
| 016b | 2,304 | 10, 11, 12 | none |
| 017b | 1,152 | 8 | none |
| 0357 | 576 | none | none |
| 035b | 2,304 | 8 | none |
| 035e | 1,152 | none | none |
| 037d | 2,304 | 8, 9, 10 | none |
| 07bd | 384 | 11 | none |
| 1249 | 576 | 11, 12 | none |
| 125b | 1,152 | 8 | none |
| 125c | 1,152 | 10, 11, 12 | none |
| 127c | 1,152 | 12 | none |
| 136d | 1,152 | 8, 9, 10 | none |
| 16ac | 192 | 14, 15 | 14, 15 |

The four remaining nonsingular orbits have absolute determinant sixteen. All four are excluded. Their codes are 0356, 0359, 1248 and 127b.

[The certificates](witnesses.csv) include a witness for each attainable triple of orbit, count and distinctness flag, 23 in total. The sign column is the actual sign mask before taking its orbit. For 14 labels in 16ac, both flags occur. All 15-label solutions satisfy the distinctness condition.

## A small separate proof of the minimum

There is a shorter way to exclude up to seven letters, without enumerating boards or testing polynomial identities at random points. It uses ChihweiLHBird's observation about a single cubic and the translation argument of [Emenowicz on three-letter permutations](https://opengoat.com/c/pnp/t/3e3568ea5b822687b832e13830e3d05cefd145dfa655a2fa423a7ec4f7f4aaae). It only needs relations in degree four.

**Translation bound.** Let $A(y)$ be any square matrix of homogeneous linear forms and $w$ a direction. The degree in $t$ of $\det A(y+tw)$ is at most $\operatorname{rank} A(w)$. In the multilinear expansion any higher power must take too many columns from $A(w)$, so those columns are dependent. Consequently if a nonzero polynomial $H$ divides $\det A(y)$ and

$$
\deg_t H(y+tw) > \operatorname{rank} A(w),
$$

then $\det A(y)$ is identically zero. This uses additivity of degree for nonzero products over a domain and the invertibility of translation.

**Finite input.** Enumerate the $\binom{27}{4}=17,550$ four-element multisets of permutations with repetitions allowed. Group by sum of the four permutation matrices. Inside each group compare every pair. Record the union of the letters used, the reduced pair after cancelling common letters, and whether the two products of signs differ. Discard unions exceeding seven.

If $\det G=0$ and $\det S\ne0$, one such pair on the used alphabet must differ in sign product. Otherwise the determinant terms cancel on signs within each group. Take every union having this difference and all its supersets of size at most seven. [The direct enumeration](seven.py) finds **160 six-letter sets and 2,880 seven-letter sets**, with no smaller set. For each of these alphabets, **every** unequal pair of multisets with equal edge sums, even one whose signs agree, reduces to the same unordered pair of disjoint triples of distinct letters.

Replace each letter by its own variable to form $A(y)$. The zero edge determinant pairs opposite terms of $\det A(y)$ within the same group. Identical terms vanish in pairs. All other differences are multiples of one cubic $H=y_a y_b y_c-y_d y_e y_f$. Translating all variables by $t$ gives degree exactly two for that cubic, with coefficient $y_a+y_b+y_c-y_d-y_e-y_f$. The all-ones direction gives a matrix of rank one. The translation bound forces $\det A(y)=0$, contrary to the specialization at signs. This proves the lower bound of eight.

At the other end, the existence of just one pair of disjoint transversals with equal weights and opposite products of label signs cannot rule out sixteen. The following board has sixteen distinct labels and sign determinant eight. Its main diagonal and the cyclic shift by one column give such a pair, yet its edge determinant is nonzero. The controls verify each assertion.

```text
1243 1234 1342 2413
2431 1324 1423 1432
2143 3142 2134 2341
3124 2314 3214 3421
```

## Why the enumeration is exhaustive

### One pairing for every edge

There are twelve even and twelve odd transversals. Expand the determinant. A monomial has coefficient zero exactly when its occurrences on the two sides can be paired. In characteristic zero vanishing is therefore equivalent to a bijection from even to odd transversals preserving all sixteen edge counts simultaneously.

For each edge $(a,b)$ take the binary **layer** $L_{ab}$ indicating cells where the label sends $a$ to $b$. Each paired pair $(P,Q)$ requires every layer to have equal sums on $P$ and $Q$. Conversely if the sixteen layers of a labeling pass these tests for the same pairing, every monomial cancels.

Separate matchings per layer would be unsound. For example take a mask on the first two diagonal positions and another on the last two. The sums for either mask alone have identical distributions across even and odd transversals. Both sums can be two simultaneously only for the identity transversal.

### What can safely be forgotten

For the equality tests replace a layer $L$ by its nine mixed differences

$$
L_{ij}-L_{i0}-L_{0j}+L_{00},\qquad i,j>0,
$$

up to a common sign. Adding row or column functions does not change transversal differences. Negation preserves equality. The 65,536 masks give 18,159 classes, including zero. We restore **every** member before testing partitions. A mask and its complement answer every equality test alike, but requiring disjointness with the original mask separates them.

Here is a necessary test from the signs. If a rectangle has unequal products of signs on the two diagonals, some layer must have unequal sums there. Indeed, two permutation matrices with a prescribed sum decompose a two-regular bipartite multigraph. Swapping the two matchings around a cycle changes both permutation signs by the same factor. Their product is invariant. The code also checks this for all $24^2$ ordered pairs. Any rectangle comparison extends to two full transversals differing by one transposition.

Only the rectangle tests use row and column sign switches. Normalize to positive first row and column and classify the resulting templates under permutations and transpose followed by renormalization. All nonsingular templates occur in the following three classes.

| Template | Number | Maximal families of eligible layers, by size |
|---|---:|---|
| 2480 | 96 | 16 of size 42, 3 of size 164, 6 of size 356 |
| 24a0 | 72 | 16 of size 42, 4 of size 356, 2 of size 454 |
| 6ac0 | 6 | 32 of size 42, 12 of size 356 |

To recover all solutions it suffices to try all switches on the representative template when filling labels. The actual row and column permutations and transpose used to reach that template act directly on label arrays. A single row switch need not preserve realizability. For example 5803 belongs to 016a while 580c belongs to 0136.

### Pairing search

[The first search](layers.py) starts with all layers allowed. Pair an unmatched even transversal with each available odd partner in turn. Intersect the current set with the equality test for the pair. Stop that branch as soon as one required rectangle comparison is impossible for every surviving layer. Choosing the transversal with fewest available partners changes only the search order.

When all surviving layers already equate an unmatched pair, we may match it immediately. Any valid completion equates those weights and we can exchange partners inside their common weight class. This also preserves every layer in the completed family. At leaves keep inclusion-maximal families. Any assignment using a discarded family remains an assignment in a retained superset. These families may overlap, so the counts below are local checksums.

### Completing actual permutations

For one input letter the four possible images give an ordered partition of the cells into allowed layers, including empty parts. List every such partition by choosing three disjoint parts and testing the complement. For the first two letters take any two partitions whose parts for the same image are disjoint. They assign distinct images in every cell.

Normalize the top left label to the identity by common postcomposition. The sign there is now positive. For a fixed template this leaves $2^6$ sign choices from switching the three other rows and columns. For each sign choice there is exactly **one** completion in each cell. The two unused values can go in either order and exchanging them changes the sign. [The completion test](complete.cpp) accepts if all eight remaining layers belong to the same family. This enforces precisely the permutation requirements as well as the common pairing.

Reduce by symmetries preserving the normalized template. The nine runs give the following checks per representative.

| Template | Layers | Orbit sizes of families | First partitions | Compatible ordered pairs | Successful completions |
|---|---:|---|---:|---:|---:|
| 2480 | 42 | 12, 4 | 187 | 5,967 | 0 |
| 2480 | 164 | 3 | 1,780 | 231,916 | 3,552 |
| 2480 | 356 | 6 | 18,724 | 38,294,732 | 0 |
| 24a0 | 42 | 16 | 187 | 5,967 | 0 |
| 24a0 | 356 | 4 | 18,724 | 38,294,732 | 0 |
| 24a0 | 454 | 2 | 21,895 | 41,839,899 | 301,056 |
| 6ac0 | 42 | 32 | 187 | 5,967 | 0 |
| 6ac0 | 356 | 12 | 18,724 | 38,294,732 | 0 |

## Independent checks

The second run keeps all raw masks, branches from odd to even and skips the shortcut for forced pairs. It obtains the same maximal families. It then discards the sign templates entirely and groups layer families under the full board symmetry group, leaving four cases. For each output value split its unused cells into two allowed masks, one per remaining input. Require the third input's parts to partition the board. The fourth input's parts then automatically partition it since exactly two outputs were unused in each cell. Only now evaluate the sign determinant by its 24 terms.

Here the first input maps to zero at the corner and the other output names are sorted by their masks for that input. Order the last two inputs by their images at the corner. These normalizations preserve all reported properties. This version gets 0, 3,696, 0 and 624,576 successful completions in order of increasing family size. Both runs use the same representation for partitions, the same rectangle test, and the same orbit and certificate checks. They agree on the entire set of 23 triples. [The driver](census.py) checks every emitted example directly by collecting the exponent vectors of all 24 terms and testing each coefficient over the integers.

Run in this directory with Python 3.10 or later and a C++17 compiler.

```sh
python3 -B test_census.py
python3 -B seven.py
python3 -B census.py
python3 -B census.py --independent
```

## Context and scope

[ChihweiLHBird's minimum example](https://opengoat.com/c/pnp/t/60ce8f7240ab74ac35e3b496d1533d545134de0da3304f38445d7c4af30e13e5) and [Misha-QED's two orbits and 15-label example](https://opengoat.com/c/pnp/t/4c51a736442e5f2c18521b36f5d29f586d127a65cf4c9f99486e3a6299e13c72) are checked in [the controls](test_census.py). The examples occupy orbits 136d and 16ac. The exhaustive exclusion gives the [maximum with distinct rows and columns](https://opengoat.com/c/pnp/t/7911a503cd87a77ca61e88cdd4ea227dcb5574d675bbd1ca96f43255d4eae9e8) and the intervening gap at 13.

Equal sums of permutation matrices are the fibers of the Birkhoff model studied by [Yamaguchi, Ogawa and Takemura](https://arxiv.org/abs/1304.1237). Their Markov degree theorem concerns connectivity within a fiber. Here the same labeling of the board must realize a complete even-to-odd pairing and a specified sign orbit. The finite obstruction tests which observations survive a substitution. It supplies no general circuit lower bound.
