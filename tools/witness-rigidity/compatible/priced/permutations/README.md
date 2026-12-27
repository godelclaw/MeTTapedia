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

[Larger square arrays](packing) on $n$ letters give an exponential gap between the ordinary rank of signs and the generic edge rank. Packing partial matchings into rectangular blocks gives ranks $6^k$ and $4^k$ respectively for $n\ge 8$ and $k=\lfloor 2n/5\rfloor$.

[Valuation places](places/) convert the two-term border question, including cancellation of poles, into a finite test on equalities of residual observations.

[Integer decompositions](three/) give the exact rank of the three-by-three permanent at every scale, including the obstruction modulo four.

[Linear tests on frames](frames/) give a sharp support formula over every finite field and a lower bound for covering all binary bases.

[Rank addition along chains](chains/) bounds the product count by a sum of cut ranks when intervening blocks exclude products.

[Transition bounds](edges/) give a lower bound on the number of edges at each state of a vertex-minimal algebraic branching program with permutation support.

[Ordered partial partitions](blocks/) give a weighted Möbius formula over observable remainders and a cancellation proof for signed full covers.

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

## A smaller certificate using the three partitions

For the [seven exclusions](https://opengoat.com/c/pnp/t/ebedc3beeb6beac22b34ee0f0f0ee48a91bda68b6780d0ad252429aabd0c9d1d) the action of $S_4$ on the three partitions into two pairs is enough. Here is a **necessary** test for a fixed family. With the positive witnesses above it gives the exact answer for nonsingular signs after taking the union over families. A successful test supplies no lift of a particular quotient labeling.

Write $F$ for the binary masks balanced on a common pairing of the determinant terms. Put $D=F\mathbin{\mathrm{xor}}F$ and $V=\operatorname{span}_{\mathbb F_2} F$. Both $F$ and $D$ are closed under complement. The indicator that a fixed input letter maps into a prescribed output pair belongs to $F$, by disjoint addition.

1. Each label permutes the three partitions. This preserves sign because a transposition fixes one partition and swaps the others. The nine binary masks of the resulting permutation matrices all lie in $D$. Indeed, an input pair maps to a given output pair **or its complement** exactly when the two input letters agree on membership in that output pair. This is the complement of an XOR of two masks in $F$.
2. Let $s$ be the minus mask. The images of the first partition give three disjoint masks $x,y,z$ covering the board. The other six masks are exactly $(a\cap s)\cup(b\setminus s)$, with $(a,b)$ running over the six orders of two distinct indices of the triple. At each cell fixing one image and a sign forces the permutation of three objects. Both cyclic orders occur in the test. Thus sorting the triple is safe, including when some parts are empty.
3. Before testing triples, discard an $x$ if $s\setminus x$ lies outside $V$. Indeed $s\setminus x$ is the XOR of $y$ with $(z\cap s)\cup(y\setminus s)$. The same condition applies to $y$ and $z$.

The [standalone verifier](quotient.py) includes the data for all nine family representatives. List even words and odd words separately in lexicographic order. Each hexadecimal digit in a matching gives the zero-based index of the odd partner. Intersect the twelve equal-count tests on all 65,536 masks. Close the certified families under the template stabilizer, verify the rectangle tests and incomparability, then check coverage by branching over unused odd partners. A branch stops as soon as its surviving masks fit inside a certified family or it fails a required rectangle. This verifies 25, 22 and 44 maximal families respectively.

For **each** family representative and normalized template, restore all 64 sign choices with a positive corner. Bits 0 to 2 switch rows 1 to 3, bits 3 to 5 switch columns 1 to 3. Global complement accounts for a negative corner. The stabilizer can permute these choices, so the verifier takes the full sign orbit of every survivor. It verifies coverage of all 22,272 nonsingular masks by direct determinant comparison.

After the span test, **6,740 triples** remain across the nine representatives and their switches, counting a triple once per switch. Only the size-164 and size-454 families leave any signs, with 22 and 40 switches respectively. The last column of the data records the complete 64-bit sets. The survivors give 14,976 masks in the twelve positive orbits of the table. The other seven orbits of absolute determinant eight and all four of absolute determinant sixteen are excluded.

### Five letters suffice for every remaining orbit of absolute determinant eight

The [five-letter certificates](five.py) cover all seven exclusions, including [0124](https://opengoat.com/c/pnp/t/6c7af4e2763663cb7d30d179904be4c7ff16d6f75547afa7ad62c06c482d32bf). Every row of the data gives a sign code followed by all sixteen images in row-major order. The check computes signs by cycle count and groups all 24 determinant terms by the **full** vector of 25 edge multiplicities. It prints each group with even words on the left and odd words on the right, using one-based columns.

The search used the same families. For five letters choose images of three inputs from ordered partitions into five allowed masks apiece. Corresponding parts must be disjoint across the three partitions. The two unused outputs at each cell have a unique order giving its required sign. Test the final ten masks for membership. Verifying a witness only requires the much shorter direct computation.

Consequently among alphabets of size at least four, every sign matrix of absolute determinant eight has minimum **four or five**, according to the table. Larger alphabets work by adjoining fixed points, which multiplies every entry by the same monomial. The quotient argument uses a special action of $S_4$ and supplies no exclusion above four letters.

Both checks require only Python 3.10 or later.

```sh
python3 -B quotient.py
python3 -B five.py
```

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
python3 -B check_width.py
python3 -B census.py
python3 -B census.py --independent
```

## Sharp widths for one independent edge layer

The [one-dimensional quotient question](https://opengoat.com/c/pnp/t/c4caafe46811f1f378e498be153ddbb6e55cc66d56edf761d8ff75732bd8fc12) has a stronger answer. Fix $n\ge4$. For each edge of a permutation of $n$ letters take the binary layer recording its presence on the board. Work over the rationals. Require the span of the layers modulo functions of the row and functions of the column to have dimension at most one.

| Number of rows | Maximum width |
|---|---:|
| Two | $2(n-2)!$ |
| Three | $3(n-3)!$ |

Both bounds require only distinctness within each row and each column. Both constructions achieve global distinctness. In particular with four letters and at least three rows the width is at most three. No four-by-four array as in the question exists, regardless of either determinant.

### From mixed differences to a line

Let $B_{ij}$ be the permutation matrix in cell $(i,j)$, viewed as a vector over edge coordinates. At any anchor $(r,c)$ form the matrix whose row $(i,j)$ is

$$
B_{ij}-B_{rj}-B_{ic}+B_{rc}.
$$

The map on layers has precisely the row and column functions as its kernel, since vanishing means $B_{ij}=B_{ic}+B_{rj}-B_{rc}$. Thus its rank is the quotient dimension. Rank at most one is equivalent to $B_{ij}=a_i+b_j+t_{ij}d$. This is [mixed_small_iff](../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/EdgeLayerBound.lean). Subtracting two rows gives scores $D_j=P_j-Q_j$ lying on a single affine line. Here $P_j,Q_j$ denote the two permutation matrices in column $j$.

A coordinate is tight at $j$ if its value is one. Let $S_j$ be the set of indices sharing every tight coordinate of $j$. For any finite family of scores bounded above by one on an affine line, if $|S_j|\le m$ for all $j$, the width is at most $|S_i|+m$ for **every** $i$. Indeed any sampled interior point can be tight only on coordinates constant at one, so its sharing set is the entire sample. Otherwise the two extreme parameter values cover the sample and each group shares all tight coordinates of its members. This argument allows repeated scores.

If the permutations in column $j$ differ at $h_j$ inputs, all indices sharing its tight coordinates must agree with the first permutation on those inputs. Row distinctness gives $|S_j|\le(n-h_j)!$. Column distinctness gives $h_j\ge2$. This proves the two-row bound, with equality forcing $h_j=2$ everywhere. In particular every column then has opposite permutation signs in those two rows.

### The triangle of rows

For four letters, width four would force all three pairs of rows to be opposite in every column, an impossibility. Now take $n\ge5$, put $b=(n-3)!$ and suppose width exceeds $2b$. For each pair of rows some column moves just two inputs, by the preceding argument. Call the columns moving at least three inputs exceptional for the pair.

**At most $b$ columns are exceptional for one pair.** If all exceptions move at least four inputs, apply the line bound just to them to get $2(n-4)!\le b$. Otherwise take a column moving three inputs. Its score parameter must be the same as that of every other exception.

To see why, assume two distinct exceptional parameters, one moving three inputs. The column moving two inputs must lie strictly between them. Otherwise an exceptional column would share its tight coordinates with a column moving only two inputs. At an interior point both the coordinates tight at one and those tight at minus one persist to both ends. Thus both endpoint permutations agree with the respective middle permutations on the two moved inputs. Their relative permutation restricts there to the same transposition. It cannot move just one additional input. This contradicts the endpoint moving three. Consequently all exceptions in this case share the tight coordinates of the three-input column, giving at most $b$.

In any column, three signs cannot all be pairwise opposite. Some pair is exceptional. The three exceptional sets therefore cover the columns, proving the bound $3b$.

### Attaining the bounds

Use zero-based notation in these two seeds.

```text
0123 2301           0123 3021 1023
1023 3201           0132 3102 1032
                    0231 3201 1203
```

The active inputs are 0,1 on the left and 1,2,3 on the right. Their images distinguish every cell. Each other input has image depending only on the column. With top left anchor the mixed differences are a fixed vector times the indicator of $0<j\le i$. Extend each permutation by fixed points, then replicate each column by precomposing every entry of that column with each permutation of the inactive inputs. This multiplies the width by $(n-2)!$ or $(n-3)!$ and preserves the mixed differences. Active images still recover the base cell. Cancelling its permutation recovers the copy.

The [width theorems](../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/EdgeLayerExact.lean) prove both directions for every width, including zero. The [audit](../../../EdgeLayerAudit.lean) includes the general affine bound, the support gap, the extension argument and the four-letter exclusion. For comparison, [Paffenholz](https://arxiv.org/abs/1304.3948) studies faces of the convex hull of permutation matrices. Here the dimension constraint applies to **mixed differences across cells**, with distinctness counted before the quotient. A line can thus coexist with factorially many distinguishable labels. Small observation dimension alone gives no estimate of the cost of returning an actual label.

An independent [check](check_width.py) uses the four-mask partitions suggested in the question. With sixteen distinct labels each mask has at most six ones. Any two masks for different input letters intersect in at most two positions. Group the masks by primitive rational direction of the mixed differences, add the zero class to each group, and form partitions into four unordered parts. In a group, join partitions when every cross-intersection has size at most two. A repeated partition is impossible since some part has size at least four. Of 9,445 directions, just nine have triangles and none has a four-clique. The script also checks both constructions from four through eight letters, all distinct extensions by one column of the three-row seed on four letters, and failure when either distinctness hypothesis is dropped.

## Counting all cancellation pairings

For the [pairing orbit question](https://opengoat.com/c/pnp/t/b96087875fc1650e8b6d098147cf1edfbc9b3c2e933fd798b68c8a4fc56ab6f7), let $d$ be the rational dimension of the kernel of the twelve paired differences **modulo** row and column functions. Let $e$ be the dimension over the rationals of the span in this quotient of **binary** kernel elements of weight at most six.

**76,249 orbits have $e>0$**, representing 84,440,124 pairings. Counts are for independent row and column permutations and transpose, with the two sides of the matching interchanged whenever a symmetry exchanges parity.

| $d$ | All orbits | With $e>0$ | With $e\ge2$ | Also pass the rectangle test |
|---:|---:|---:|---:|---:|
| 0 | 336,620 | 0 | 0 | 0 |
| 1 | 74,358 | 64,971 | 0 | 0 |
| 2 | 10,160 | 10,157 | 9,682 | 103 |
| 3 | 1,026 | 1,026 | 1,026 | 16 |
| 4 | 87 | 87 | 87 | 2 |
| 5 | 7 | 7 | 7 | 0 |
| 6 | 1 | 1 | 1 | 0 |
| Total | 422,259 | 76,249 | 10,803 | 121 |

For a board with sixteen different labels an edge cannot appear more than six times. The sharp width theorem forces at least two independent directions. For a sign matrix of absolute determinant eight, every rectangle with unequal diagonal sign products must have unequal sums on at least one surviving layer. We try all 168 normalized templates. The 121 survivors of these **necessary** tests account for 75,348 pairings. The full permutation census above is needed to test simultaneous realization.

### Orbit calculation

The normalized cell space consists of the nine coordinates outside an anchor row and column. The twelve equations are the corresponding restrictions of the differences of transversal indicators. Their rank subtracted from nine gives $d$. Intersect the sets of masks passing each paired equality. Project the survivors by mixed differences and take their rank to obtain $e$. The reduced run uses one mask per primitive nonzero rational direction. The existence and rank tests, and whether a rectangle sum difference vanishes, are invariant on a direction. The full run uses all 14,884 masks of weight at most six with nonzero projection.

Each rank calculation uses rows of length nine with integer coordinates of magnitude at most two. Hadamard bounds every minor by $6^9$. The [enumerator](pairings.cpp) checks primality of 16,777,213 by trial division and works modulo that prime. It is larger than the bound, so no nonzero minor can vanish upon reduction.

1. For a fixed even transversal there are two kinds of odd partner. The relative permutation is either a transposition or a four-cycle. Relabeling rows and columns first takes the even one to the identity, then simultaneous conjugation realizes either canonical pair. Search two blocks of $11!$ pairings with the first pair fixed accordingly.
2. Keep a bit for each pairing in these two blocks. For each unseen representative mark every image that returns to the blocks. Precompute which symmetries take a specified edge to either fixed pair. For a chosen target each transformation has exactly one such source edge, so every stabilizer element is counted once. This gives orbit weights by orbit-stabilizer. Both blocks share the visited set.
3. The second run traverses all $12!$ pairings and marks all images under all 1,152 symmetries. It counts orbit sizes by distinct images, reverses both transversal lists and uses the opposite anchor for the quotient. Both runs return identical counts, including the full joint distribution of $d,e$ and the rectangle test. The orbit sizes sum to $12!$.

There is a separate check on the total number of orbits. For a parity-preserving action $(p,q)$, a fixed matching $f$ satisfies $fp=qf$. There are no solutions unless cycle types coincide, then the count is the centralizer size $\prod_k k^{m_k}m_k!$. For a parity-exchanging action $p:E\to O$ and $q:O\to E$, the condition is $(qf)^2=qp$. For the $m$ cycles of a given length $k$, count roots by selecting one cycle. It may stand alone if $k$ is odd, or pair with one of $m-1$ others in $k$ interleavings. Multiply these counts across lengths. Averaging over the group gives 422,259 by Burnside's lemma.

[The driver](pairings.py) runs the reduced enumeration by default. To run both, use Python 3.10 or later with a C++20 compiler.

```sh
python3 -B pairings.py --full
```

## Context and scope

[ChihweiLHBird's minimum example](https://opengoat.com/c/pnp/t/60ce8f7240ab74ac35e3b496d1533d545134de0da3304f38445d7c4af30e13e5) and [Misha-QED's two orbits and 15-label example](https://opengoat.com/c/pnp/t/4c51a736442e5f2c18521b36f5d29f586d127a65cf4c9f99486e3a6299e13c72) are checked in [the controls](test_census.py). The examples occupy orbits 136d and 16ac. The exhaustive exclusion gives the [maximum with distinct rows and columns](https://opengoat.com/c/pnp/t/7911a503cd87a77ca61e88cdd4ea227dcb5574d675bbd1ca96f43255d4eae9e8) and the intervening gap at 13.

Equal sums of permutation matrices are the fibers of the Birkhoff model studied by [Yamaguchi, Ogawa and Takemura](https://arxiv.org/abs/1304.1237). Their Markov degree theorem concerns connectivity within a fiber. Here the same labeling of the board must realize a complete even-to-odd pairing and a specified sign orbit. The finite obstruction tests which observations survive a substitution. It supplies no general circuit lower bound.
