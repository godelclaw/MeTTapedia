# Are the partition coefficients forced?

Yes, within the [Houston–Goucher–Johnston mask family](../). Even the values on permutations force every coefficient, over every commutative ring. This gives exact optima with two different conventions for the cost of a scalar.

Fix a finite set $I$. Let $P$ run over families of disjoint blocks of size at least two. Write $M_P$ for the zero-one mask, and $\phi_P(\sigma)=\prod_i M_P(i,\sigma(i))$. Suppose
$$
\sum_t c_t\phi_{P_t}(\sigma)=\operatorname{sgn}(\sigma)
$$
for every permutation. Repetitions and arbitrary cancellations are allowed. Then for each $P$,
$$
\sum_{t:P_t=P} c_t=|P|!\prod_{B\in P}(-1)^{|B|+1}.
$$

## The price

For arbitrary scalar weights the minimum number of terms is the number of $P$ with $|P|!$ nonzero in the ring. In characteristic zero all families occur. In prime characteristic $p$, exactly those with fewer than $p$ blocks occur. For composite characteristic $m$ the criterion is $m\nmid |P|!$.

For integer scalar weights the minimum total absolute coefficient mass is $\sum_P |P|!$. This is also the minimum number of signed copies with unit coefficients. It equals the [ordered count](../../) $T_2(|I|)$. The triangle inequality gives the lower bound. Making $|P|!$ copies of the prescribed sign attains it.

| Size | Scalar terms in characteristic zero | Modulo 2 | Modulo 3 | Modulo 4 | Modulo 6 | Signed copies over the integers |
|---|---:|---:|---:|---:|---:|---:|
| 3 | 5 | 5 | 5 | 5 | 5 | 5 |
| 4 | 15 | 12 | 15 | 15 | 15 | 18 |
| 5 | 52 | 27 | 52 | 52 | 52 | 77 |
| 6 | 203 | 58 | 188 | 203 | 188 | 408 |
| 7 | 877 | 121 | 667 | 877 | 667 | 2,473 |

## Why permutation tests suffice

Choose a permutation with one cycle on each block of $P$ and no other moved points. Its own mask passes. A second passing mask $Q$ must cover exactly the same points and each of its blocks must be a union of these cycles. Thus the relation “in the same block” can only grow, and must grow strictly if $Q\ne P$. The number of ordered pairs in the relation is $\sum_{B\in P}|B|^2$.

Ordering by this integer gives a triangular matrix with diagonal one. Equivalently, in any putative nonzero relation take a nonzero coefficient of largest pair count. Its permutation test isolates that coefficient. No division is involved. Subtract the known expansion to get uniqueness and group the repetitions to obtain the stated price.

[Houston, Goucher and Johnston](https://arxiv.org/abs/2301.06586) give the expansion, its cycle grouping and positive-characteristic simplifications. The point here is the converse within their prescribed family. Both the [full row-product identity](../invariants/) and the [masked determinant conversion](../) attain these prices when using just this family.

The restriction matters even at size three. On permutations take a matrix with diagonal $-1$ and off-diagonal entries $1$, and add twice the contribution of the identity matrix. This represents the sign using only two arbitrary masks, against five in the prescribed family. The construction concerns permutation coefficients. It need not agree with the determinant expansion on non-bijective maps. None of the restricted optima is a lower bound for arbitrary masks or general circuits.

## A statement using only Mathlib constants

[`MaskOptimal.signed_copies`](../../../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/MaskOptimalInline.lean) gives a single `IsLeast` statement with the block family, row masks and admissible signed sums defined inline. Its proof identifies these expressions with the masks used in the triangular argument. The finite type indexing copies can be empty, and repeated masks are allowed. The statement includes dimensions zero and one.

## Verification

```sh
python3 -B tools/witness-rigidity/compatible/priced/permutations/blocks/masks/unique/check.py
cd lean/mettapedia
lake build Mettapedia.Combinatorics.WitnessRigidity.MaskOptimalInline
lake env python3 -B ../../tools/witness-rigidity/replay.py MaskUniqueAudit MaskOptimalAudit
```

The script generates the triangular tests from cycles, reconstructs the weights by substitution, compares them with the closed formula through size seven and checks the unrestricted counterexample. In Lean, `MaskUnique.sample` → `greater` → `independent` → `forced` gives uniqueness. The scalar prices use `grouped`, `lower`, `upper`, `characteristic`, `prime` and `characteristic_zero`. The integer prices use `mass`, `copies` and `realize`.
