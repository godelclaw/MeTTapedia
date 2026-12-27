# A 24-letter certificate valid in all characteristics except two

For $n\ge 5s+24m$, any point in the polynomial closure of sums of $r$ weighted edge products which equals sign satisfies

$$
5^s\,6714^m \le r\,2^s\,70^m.
$$

This proves the [five-letter border bound](https://opengoat.com/c/pnp/t/cf13cc0612b308bf0b2636fb7799febb87f092a7dbfe4578fba5c9942fb6bb3e) and a larger exponential base. At multiples of 24 it gives $r\ge (6714/70)^{n/24}$, with $(6714/70)^{1/24}>1.20942368$. The proof uses the [block theorem](../), [tensor theorem](../../tensor/) and [weighted mask bound](../../). It applies to arbitrary masks, including ones with zeros and entries coupling different blocks. It concerns a specific model for expressing the permanent.

In particular, take a net of sums of masked determinants converging pointwise to the permanent over a Hausdorff topological field, including the reals and complexes. Only convergence of the sums at permutation matrices is needed. Multiply those values by the corresponding signs to get edge-product expansions tending to sign. Continuity of each polynomial puts the limit in the polynomial closure. No termwise convergence is used.

## Reconstructing the certificates

Each core has $2t$ letters. Layer $h$ uses $h$ rows twice each. The submatrix uses two lists of $(t-h)$-sets. The checker verifies each list entry has the prescribed size with no duplicate letter. A repeated letter across the two sets gives zero. Otherwise the checker places the rows one at a time, obtaining the complementary permanent by expansion. The recursion is proved correct using square-zero multiplication.

The table gives the verified minor size $r_h$ and exponent $k$ for an integer identity $CB=2^k I$ on that minor. In characteristic different from two the identity proves full rank. The empty layer is certified separately by complementation.

| Core | Nonempty layer sizes | Exponents | Total letters | Target rank at least | Single-mask budget |
|---|---|---|---|---|---|
| 4 | 3, 1 | 2, 2 | 10 | 39 | 6 |
| 4 | 3, 1 | 2, 2 | 12 | 58 | 6 |
| 6 | 9, 4, 1 | 3, 3, 3 | 18 | 612 | 20 |
| 8 | 29, 13, 5, 1 | 4, 6, 7, 4 | 24 | 6714 | 70 |

[The generator](../../minors.py) takes the rows from [the independent check](../../blocks.py), uses modular pivots to select a minor and computes its scaled inverse over the rationals. A matrix is encoded by its row-major digits in base 512, adding 256 to each entry and putting the first digit in the least significant place. A list of sets uses base $2t$ with no offset. Lean checks the decoded objects directly. It does not depend on the generation algorithm, on the pivot choices being optimal, or on external arithmetic.

## Verification

The [Lean modules](../../../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity) use the prefix `CoreMinor`.

| Modules | Results |
|---|---|
| Expansion, Entry | Evaluation of complementary permanents |
| Inverse, Certificate | Scaled integer inverse and rank certificate |
| Small, Layer41 through Layer44 | Concrete certificates |
| Profiles, Border, Limits | All four rank bounds, mixed repetitions, pointwise limits |

Run from the Lean project directory.

```sh
lake build Mettapedia.Combinatorics.WitnessRigidity.CoreMinorLimits
lake env python3 -B ../../tools/witness-rigidity/replay.py CoreMinorAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/permutations/subsets/minors.py
```
