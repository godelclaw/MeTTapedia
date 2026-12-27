# Lost rank in small characteristic

The weighted [subset test](../) fixes a $d\times n$ array $B$, where $n=2t+d$. Its target matrix $M$ is indexed by $t$-sets. The entry at $I,J$ is zero for overlapping sets and otherwise the permanent of the $d$ columns outside their union. An equivalent definition sums the products of weights over injections of the residual rows into these columns. The rank on a single mask is at most $\binom{2t}t$.

**Cover theorem.** Over a field of characteristic $p$, attach any $(p-1)$-set $H_i$ to each residual row. For every $B$ the rank of $M$ is bounded above by the number of $t$-sets containing none of the $H_i$. The weights of $B$ need have no relation to the sets. The argument works whenever the integer $p$ vanishes in the field.

For $t=2$ in characteristic three, take $d$ distinct pairs. This costs $d$ dimensions. In particular the maxima are at most 39 on ten letters and 58 on twelve. These are precisely the ranks attained by [ChihweiLHBird's four arrays in 754590baa72c](https://opengoat.com/c/pnp/t/81e1b7305f6ec22b5cfbf6c7f3288d88ab83108a0c345541e7e827026b8b77e5). [E3492725](https://opengoat.com/c/pnp/t/81e1b7305f6ec22b5cfbf6c7f3288d88ab83108a0c345541e7e827026b8b77e5) explains the loss. It concerns this test's rank at the target. A different test may give a stronger lower bound on the number of masks.

## Proof by counting completions

For every covered $t$-set $S$ choose one row $i$ with $H_i\subseteq S$. Write $U=S\setminus H_i$ and put

$$
v_S(J)=[U\subseteq J]\prod_{x\in J\setminus U} B_{ix}.
$$

In $(Mv_S)(I)$ fix the outputs of the rows other than $i$. There are $t+1$ unused letters outside $I$, forming $L$. If $U\not\subseteq L$, the contribution is zero. Otherwise the choices are indexed by $x\in L\setminus U$. Send row $i$ to $x$ and take $J=L\setminus\{x\}$. Every choice gives the same product, with varying part $\prod_{y\in L\setminus U}B_{iy}$. There are $p$ choices. This proves cancellation for arbitrary coefficients.

At the particular specialization $B_{ix}=[x\in H_i]$ these vectors become distinct coordinate vectors. They may become dependent at the weights of interest. To see why the bound survives, form the two polynomial matrices $M$ and $P$ with columns $v_S$. Their product vanishes. Over the field of rational functions their ranks sum to at most $\binom nt$. The rank of each matrix can only decrease at any specialization, by the minor criterion. Use the specified weights for $M$ and the coordinate specialization for $P$. This argument includes finite fields.

In the algebra with commuting variables and $x_j^2=0$, the same vectors arise from multiplying $x_U$ by the $(p-1)$st power of the corresponding row form and dividing by $(p-1)!$ for prime $p$. One further copy of that form kills the product. For background on multiplication maps in monomial complete intersections see [the Lefschetz property in positive characteristic](https://www.sciencedirect.com/science/article/pii/S0021869318306811). Here the multiplier can be a product of distinct row forms, and the bound is indexed by a freely chosen cover.

## Verification

The [Lean modules](../../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity) use the prefix `ResidualKernel`.

| Modules | Results |
|---|---|
| Star, Matching, Decompose | The local count, splitting a row and global cancellation |
| Specialize, Coordinates, Cover | Two specializations, coordinate vectors and the cover theorem |
| Test, Pairs | Identification with the permutation test, the bounds 39 and 58, and the single-mask budget on the border |

The formal proofs give the upper bounds. The attaining matrices are checked separately by [integer and finite-field arithmetic](../subsets.py). [Additional controls](../cover.py) verify the vector identities and rank drops at singular specializations, including characteristic two and five. At $n=5,t=2$ a single all-ones residual row gives rank 9 modulo three and 10 modulo five.

Run from the Lean project directory.

```sh
lake build Mettapedia.Combinatorics.WitnessRigidity.ResidualKernelPairs
lake env python3 -B ../../tools/witness-rigidity/replay.py ResidualKernelAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/permutations/subsets/subsets.py
python3 -B ../../tools/witness-rigidity/compatible/priced/permutations/subsets/cover.py
```
