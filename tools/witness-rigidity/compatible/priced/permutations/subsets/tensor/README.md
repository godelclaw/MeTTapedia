# Repetition, generic coefficients and a five-letter test

Suppose a square linear matrix test has rank at least $a$ on sign and at most $b$ on every edge product on $n$ letters. For any field, any $m\ge ns$, the sign vector on $m$ letters requires at least $a^s/b^s$ terms even in the [polynomial closure](../../packing/transfer/), provided $b>0$. Different tests can be mixed. The target ranks multiply, as do the individual term budgets.

The construction restricts permutations to preserve blocks. Every global mask restricts there to a product of the diagonal blocks. Entries elsewhere are unrestricted. A single global coefficient remains a single coefficient. Applying the two linear maps gives a Kronecker product on each summand, and sign also splits. An idle test reading the identity permutation uses the leftover letters. Subadditivity bounds exact sums, and minors pass to the closure.

## Generic coefficients

The test may be defined over **any extension field**. Suppose a polynomial over the extension vanishes on all sums over the extension. Take each coordinate of its coefficients in a vector space basis over the original field. When evaluating at points over the original field, these coordinates commute with evaluation. Each resulting polynomial vanishes on the original sums, hence on the original closure. Thus the original border point still belongs to the closure after scalar extension. This permits testing at indeterminate weights even for finite ground fields. No simultaneous specialization to a point of the smaller field is necessary.

## Five letters

For the [weighted subset test](../) take $t=1$ and residual rows

$$
\begin{pmatrix}1&1&1&0&0\\1&1&0&1&0\\1&1&0&0&1\end{pmatrix}.
$$

The single-mask budget is two. On sign, direct evaluation gives

$$
\begin{pmatrix}
0&1&1&1&1\\
1&0&1&1&1\\
1&1&0&2&2\\
1&1&2&0&2\\
1&1&2&2&0
\end{pmatrix}.
$$

Its determinant is eight. Lean verifies an integer left multiplier giving twice the identity. Thus $5^s\le r2^s$ whenever $5s\le m$ and the characteristic differs from two. Over characteristic two the target matrix has rank two and a single mask suffices for the permanent.

[ChihweiLHBird](https://opengoat.com/c/pnp/t/bde119a01a5771506bd6fe4ad34cad7709ebf5c5877faa98e45627366d1a8c68) gave the five-letter ratio and tensor argument. This is a formal proof of the [border statement](https://opengoat.com/c/pnp/t/cf13cc0612b308bf0b2636fb7799febb87f092a7dbfe4578fba5c9942fb6bb3e) using a concrete weighted realization, with the extension theorem for more general tests. The conclusion concerns sums of entrywise masks.

## Verification

The [Lean modules](../../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity) use the prefix `TestTensor`.

| Modules | Results |
|---|---|
| Rank, Combine | Rank multiplicativity over fields and evaluation on block permutations |
| Blocks, Extension | Arbitrary repetitions with leftovers and scalar extension |
| Triple, Five | The concrete evaluation, inverse certificate and five-letter theorem |

[The independent check](../tensor.py) counts all contributing permutations of two blocks and verifies the rank budget with nonzero and singular masks. It checks that changing every off-block entry leaves the test unchanged.

Run from the Lean project directory.

```sh
lake build Mettapedia.Combinatorics.WitnessRigidity.TestTensorFive
lake env python3 -B ../../tools/witness-rigidity/replay.py TestTensorAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/permutations/subsets/tensor.py
```
