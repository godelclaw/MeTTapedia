# Which permutation tests survive taking limits?

Fix a finite set $V$ and field $K$. Write $m_u(p)=\prod_i u_{i,p(i)}$ for an arbitrary table $u$ on $V\times V$, zeros allowed. A sum of $r$ such vectors with scalar coefficients is an expansion. A border point is a common zero of all polynomials vanishing on those expansions. This last definition uses $K$-valued points. Over $\mathbb C$ it gives the affine cone of the corresponding secant closure.

## A general test

Take **any** linear map $L$ from permutation vectors to rectangular matrices. Suppose $\mathrm{rank}\,L(m_u)\le b$ for all $u$. Then

$$
\mathrm{rank}\, L(y)\ \le\ rb
$$

for every border point $y$. Each minor of order $rb+1$ after applying $L$ gives a polynomial equation. The proof selects a nonvanishing minor at a putative counterexample, so there is no assumption of a uniform basis as $u$ varies. The zero-set argument works for polynomial maps whenever the bound on the entire sum is available. The subadditive argument for producing that bound uses linearity.

For a table reading one permutation in each cell, $b$ can be taken to be the single rank computed with independent edge variables over $K(X)$. Even at singular values of $u$ no larger minor can become nonzero. A second theorem allows a change of fields. Take a ring embedded into a field $F$, and a homomorphism from that ring to $K$. Only the combined values of the expansion over $F$ must come from the ring. Individual summands may have poles. Specializing the combined values still gives the bound with $b$ computed over $F(X)$.

## A lower bound in every characteristic except two

If $2\ne 0$ in the target field, the [packed table](../) on $n\ge\max(2k+2,\lceil 5k/2\rceil)$ letters has rank $6^k$ on the sign vector and rank $4^k$ over the field of rational functions. An integer matrix times the signed seed gives twice the identity. Consequently the sign vector, even on the border or under specialization after cancellation, requires

$$
3^k \le r\,2^k.
$$

For exact sums, evaluating on permutation matrices proves that
$\mathrm{per}(M)=\sum_j c_j\det(A_j\odot M)$ for every matrix $M$ is equivalent to an expansion of sign by the transposed masks. The converse follows by expanding the determinants. This works over finite fields as well, without inferring polynomial identity from pointwise equality. In characteristic two one all-ones mask suffices.

[ChihweiLHBird's subset tests](https://opengoat.com/c/pnp/t/81e1b7305f6ec22b5cfbf6c7f3288d88ab83108a0c345541e7e827026b8b77e5) illustrate the additional power of arbitrary linear combinations within cells. [Joglekar, Theorem 1](https://arxiv.org/abs/2612.09083) proves exponential growth for read-once determinants with variable positions and arbitrary matrix sizes. A scalar multiple of a variable can be encoded by a constant-size Schur complement using an extra unit pivot. The contribution here is a direct finite inequality from a permutation array, together with the formal specialization and closure arguments. It says nothing about a circuit with arbitrary shared intermediate polynomials.

[The subset test](../../subsets/) applies the linear transfer theorem to every uniform layer and gives exponential base $5/4$ in characteristic zero.

## Verification

The [Lean modules](../../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity) use the prefix `EdgeRank`.

| Modules | Result |
|---|---|
| Specialize, Sum, Products | Rank under base change, subadditivity, one generic test for all masks |
| Odd, Sign | Integer certificate and sign rank in every allowed field |
| Limit, Border | Specialization of a sum, polynomial closure and both lower bounds |
| Permanent, Linear | Pointwise formula equivalence and arbitrary linear matrix tests |

[fields.py](fields.py) computes actual ranks in characteristics 2, 3, 5, 7 and 101 at one and two slots. It includes zero rows, random entries, and a difference of two products divided by a parameter before setting that parameter to zero. This last example has rank 17 at two slots modulo 101, above the single-product bound of 16. The sum bound of 32 still applies.

Run from the Lean project directory.

```sh
lake build Mettapedia.Combinatorics.WitnessRigidity.EdgeRankLinear
lake env python3 -B ../../tools/witness-rigidity/replay.py EdgeRankAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/permutations/packing/transfer/fields.py
```
