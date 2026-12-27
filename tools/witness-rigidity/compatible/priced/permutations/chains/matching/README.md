# A matching of exchanges gives an exponential rank bound

Let $F$ be an $n$-tensor over a field with one copy of the $n$ letters at each position, $n\ge1$. Suppose $F$ is nonzero exactly on permutations. Pair positions $0,1$ then $2,3$ and so on, leaving at most one position unmatched. On each matched pair suppose the ratio of a permutation's coefficient to that of its swap depends only on the two letters there. There is no condition on exchanges across pairs.

**Then ordinary tensor rank is at least $2^{n-1}$.** The ratios can vary with both the letters and the pair. An arbitrary matching can be put in this order by renaming positions. The proof also gives a partial bound. With just $m$ such disjoint pairs, use the lower bound
\[
  \sum_{j=0}^{2m}\binom{n-1}{j}.
\]

## Proof

At a cut of size $k$, choose one permutation for each $k$-subset of letters by mapping the cut positions onto that subset. Use each permutation to supply its row and its column. They give a diagonal minor of size $\binom nk$. Splicing positions from different representatives repeats a letter and gives zero. This uses only support.

Each matched pair excludes products by the [hybrid criterion](../). Indeed, swapping the two letters scales each response by a constant across all completions. A hybrid that copies one of those letters twice always vanishes. With identical letters the response was already zero. Thus we can add the ranks of the cuts after $0,1,\ldots,m$ complete pairs. Pascal's rule gives
\[
  R\ \ge\ \sum_{i=0}^m w(2i)\ \ge\ \sum_{i=0}^m\binom n{2i}
  =\sum_{j=0}^{2m}\binom{n-1}j .
\]
When $m=\lfloor n/2\rfloor$ the last sum contains the whole row. The Lean statement for partial matchings takes the more general exclusion hypothesis on successive blocks of the specified sizes.

## A weighted example

On eight positions over $\mathbb F_7$, give permutations coefficient one, plus one if the letters in positions $0,1$ are exactly $\{0,1\}$ and those in positions $4,5$ are exactly $\{4,5\}$. Other inputs have coefficient zero. All four matched exchanges preserve weights. Swapping positions $1,2$ has no fixed ratio even after fixing those two letters.

The even cut ranks are $1,28,76,28,1$, giving **134** in place of the support bound 128. At the middle cut each of the 70 four-letter sets contributes an all-ones block. For the six sets containing $0,1$ and avoiding $4,5$, the extra indicator adds one to that block's rank. The indicator is a proper nonempty rectangle on both sides. At size two and six, permutation of the shorter side changes no coefficient within a block. This example is a direct calculation with an [independent finite check](check.py).

## The permanent and determinant

Both ordinary tensors satisfy the matching condition. The permanent has all ratios one and the determinant has ratios minus one. This recovers the field lower bounds in [Liu's preprint](https://hexagonmath.org/pdf/2611.01113v1) by the same evaluation-space principle. The matching condition, the retention of actual cut ranks, and the proof over the original field apply more generally. We do not claim a sharp determinant rank or formalize Liu's uniqueness statement.

For the permanent [Glynn's formula](https://doi.org/10.1016/j.ejc.2010.01.010) gives an upper bound of $2^{n-1}$ after scaling by $2^{n-1}$. Sum over sign vectors with one fixed coordinate positive, weighting each by the product of its signs. In the full sum a missing column permits sign cancellation, and a permutation contributes one for every sign vector. Opposite sign vectors give the same summand. Lean pairs them over the integers before changing rings.

Combining this with the [binary and integer theorem](../../frames/integer/) gives the following exact counts.

| Coefficients and scale | Ordinary tensor rank |
|---|---:|
| Field of characteristic different from two, nonzero scale | $2^{n-1}$ |
| Integers, nonzero scale divisible by $2^{n-1}$ | $2^{n-1}$ |
| Integers, odd scale | $2^n-n$ |
| Modulo any odd integer $m>1$, scale one | $2^{n-1}$ |
| Modulo any even integer $m>1$, scale one | $2^n-n$ |

For odd modulus, two is a unit and reduction to a prime divisor proves the lower bound. For even modulus use the map to the binary field. For example, size three has ranks five modulo eight and four modulo nine. At size four the ranks are eight over the rationals and twelve over both the binary field and the integers modulo four. These are counts of separate products. Neither sharing in general circuits nor polynomial limits of decompositions are covered.

## Verification

The [Lean modules](../../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity) use prefix `PermutationCuts`.

| Modules | Results |
|---|---|
| Minor, Binomial, Front | Subset minor and partial and full chains |
| Permanent | Matched ratios, permanent over any field |
| Glynn, Half, Exact | Integral formula and field equality |
| Modulus, Alternating | All nontrivial integer moduli, determinant lower bound |

The independent checks include every map through size six, the formula modulo $3,5,9,15$ and the weighted eight-position tensor.

Run from the Lean project directory.

```sh
lake build Mettapedia.Combinatorics.WitnessRigidity.PermutationCutsAlternating
lake env python3 -B ../../tools/witness-rigidity/replay.py PermutationCutsAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/permutations/chains/matching/check.py
```
