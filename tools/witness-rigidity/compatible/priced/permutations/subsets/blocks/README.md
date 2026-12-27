# Independent certificates for overlapping blocks

Consider the [weighted test](../) with $2t$ core letters and $d$ private letters. For each $0\le h\le t$, choose $h$ linear forms on the core. Double each row to give $2h$ rows. Form the matrix on $(t-h)$-sets using zero at intersecting pairs and the permanent of the doubled rows on the unused columns at disjoint pairs. Let $r_h$ be any certified lower bound on its rank. The choices for different $h$ can be unrelated.

**Theorem.** A single weighted test on $2t+d$ letters over a rational function field achieves target rank at least

$$
\sum_{h=0}^t \binom dh r_h
$$

with single-mask rank at most $\binom{2t}t$. The resulting border obstruction and its [tensor powers](../tensor/) apply over the original field. There are no assumptions on characteristic or field size. The $h=0$ term can always be taken to be $\binom{2t}t$.

## How the blocks arise

Use the commutative polynomial algebra modulo the squares of all individual letters. Its top monomial is nonzero. Setting a letter to zero is an endomorphism. A product of linear forms of total degree equal to the number of letters is its coefficient times the top monomial. Repeated letters kill all terms except the bijections, giving a permanent. Thus the original matrix pairs degree-$t$ squarefree monomials $u,v$ by the top coefficient of $uv\prod L_i$.

Choose $L_i=x_i+a_i(y)$ with private letters $x_i$ and core letters $y$. Use new test vectors $y_S\prod_{i\in H}(x_i-a_i)$ with $|S|+|H|=t$. These still belong to the same homogeneous component. Their pairing matrix is $CMC^\top$ for a coefficient matrix $C$, so its rank bounds the original rank from below. This avoids any assumption about independence of the new vectors.

A private letter appears in one local factor. Subtract the image of the whole product under erasure of that letter. The erased top monomial is zero, so this replaces just that factor by the difference without changing the product. Repeat for all private letters. The coefficients of $x_i$ in the three possible factors are

| Occurrences of the centered letter | Factor | Coefficient |
|---|---|---|
| 0 | $x_i+a_i$ | $1$ |
| 1 | $(x_i-a_i)(x_i+a_i)$ | $0$ |
| 2 | $(x_i-a_i)^2(x_i+a_i)$ | $-a_i^2$ |

Consequently different private sets pair to zero. A common private set $H$ gives precisely the smaller matrix above times $(-1)^{|H|}$. Block ranks add. For each $H$, its selected rows can be specialized to the desired $h$-row example. A nonzero minor at that specialization is nonzero at the generic point. This works even when two specializations assign conflicting values to a shared variable. It gives no promise about an arbitrary fixed specialization.

## Finite checks

[The check](../blocks.py) reconstructs the pairing, computes the change of vectors independently and compares every entry on five sizes, including singular controls. It also checks the following doubled-row certificates by direct permanent expansion and integer determinants. Each nonempty layer uses a minor of determinant a signed power of two, so the bounds work in every characteristic except two.

| Core size | Layer ranks certified from below | Private letters | Lower bound |
|---|---|---|---|
| 4 | 6, 3, 1 | 6 or 8 | 39 or 58 |
| 6 | 20, 9, 4, 1 | 12 | 612 |
| 8 | 70, 29, 13, 5, 1 | 16 | 6714 |

The first two numbers in the last column meet the [characteristic-three upper bounds](../loss/). [The integer certificates](minors/) prove all these lower bounds in Lean and yield the mixed border bound, including for pointwise limits. The ranks refer to a linear test of sign against products of entries. They do not measure unrestricted circuit size.

The starting point is [ChihweiLHBird's weighted test](https://opengoat.com/c/pnp/t/81e1b7305f6ec22b5cfbf6c7f3288d88ab83108a0c345541e7e827026b8b77e5). The centered variables and separate specializations yield the [24-letter application](https://opengoat.com/c/pnp/t/cf13cc0612b308bf0b2636fb7799febb87f092a7dbfe4578fba5c9942fb6bb3e).

[The matching upper bounds](exact/) determine the geometric maximum in characteristic three for these layers at all sizes. They also determine the optimal rate among their tensor mixtures with the usual central binomial allowances.

## Verification

The [Lean modules](../../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity) use the prefix `SquarePair`.

| Modules | Results |
|---|---|
| Model, Word | Algebra, erasures and the permanent identity |
| Degree, Gram | Homogeneous components and change of test vectors |
| Extract, Doubled, Private | Private coefficients and doubled forms |
| Direct, Blocks | Rank additivity for varying block sizes and the rank lower bound |
| Generic, Test | Simultaneous generic bound and transfer to the permutation test |

Run from the Lean project directory.

```sh
lake build Mettapedia.Combinatorics.WitnessRigidity.SquarePairTest
lake env python3 -B ../../tools/witness-rigidity/replay.py SquarePairAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/permutations/subsets/blocks.py
```
