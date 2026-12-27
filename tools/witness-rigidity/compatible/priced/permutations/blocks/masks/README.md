# The integer permanent as a sum of masked determinants

Let $P$ run over unordered families of disjoint blocks of size at least two in a finite set $I$. Write $D=\bigcup P$. The zero-one mask $M_P$ keeps exactly the following entries.

- For $i\in D$, keep $j\ne i$ in the same block.
- For $i\notin D$, keep $j=i$ and every $j\in D$.

With $w(P)=|P|!\prod_{B\in P}(-1)^{|B|+1}$, the signed conversion holds for every square matrix over **any commutative ring**.

$$
\operatorname{per}(X)=\sum_P w(P)\det(M_P\circ X).
$$

Here $\circ$ is entrywise multiplication. This is the permanent conversion from the permutation coefficients of [Houston, Goucher and Johnston, Eq. 11](https://arxiv.org/pdf/2301.06586#page=5). Their equation itself expands the determinant into products of row forms.

## What gets cancelled

On the graph of a permutation $\sigma$, a mask passes exactly when $D$ is the support of $\sigma$ and each block is invariant under $\sigma$. Indeed a covered row must move inside its block. Injectivity uses up all the columns in each block. Every other row must therefore be fixed. This argument also applies with the mask indices transposed, by using $\sigma^{-1}$.

Inside the support, the nonempty invariant sets are precisely the nonempty unions of nontrivial cycles. The [weighted inversion theorem](../) with observer $i\mapsto\text{cycle containing }i$ evaluates the signed sum of passing masks as $(-1)^{|D|+c}$, where $c$ counts nontrivial cycles. This is the permutation sign. The other sign comes from the determinant, so each product in the permanent has coefficient one. This proof works in the empty dimension.

Alternatively the scalar cancellation used in the paper is $\sum_j(-1)^{k+j}j!\,{k\brace j}=1$. We also verify it directly. Write the summand as $a(k,j)$. The Stirling recurrence gives
$$
a(k+1,j+1)=a(k,j)+j a(k,j)-(j+1)a(k,j+1).
$$
The last two terms telescope. The proof of the mask identity runs independently through observable subsets.

[Marked rows](invariants/) give a closed formula for every map, with arbitrary observations of the covered rows. The specialization at one yields the full determinant identity.

[Uniqueness and cost](unique/) show that the coefficients are forced within this family, even if the expansion only has to agree on permutations.

## Counting conventions

The number of integer summands after expanding the absolute weights into copies is $T_2(n)$ from the [first-block formula](../). Its first values are $1,1,2,5,18,77,408$. The number of distinct partial partitions is $1,1,2,5,15,52,203$. The two counts already differ at four. On a permutation with two transpositions, omitting the factorial gives zero in place of the required sign $+1$. The restriction to this family matters. Arbitrary masks can be cheaper.

## Formal and finite verification

```sh
python3 -B tools/witness-rigidity/compatible/priced/permutations/blocks/masks/check.py
cd lean/mettapedia
lake build Mettapedia.Combinatorics.WitnessRigidity.CycleMaskSmall
lake env python3 -B ../../tools/witness-rigidity/replay.py CycleMaskAudit
```

- `CycleMask.atoms` → `full` evaluates the signed cover.
- `cycles` and `cycle_test` verify both orientations. `join_filter` and `aggregate` connect the passing masks to the cover.
- `coefficient` and `transpose` prove the permutation coefficient identity. `conversion` uses `Matrix.permanent` and `Matrix.det_apply'` with entries `X (σ i) i`. `integer` specializes the ring.
- `cancellation` is the Stirling sum. `count_step` is the recurrence. `counts`, `zero` and `one` check the two boundary cases.

The independent script enumerates every map through $n=6$ and checks every coefficient of the row-product expansion. It also checks both mask orientations on every permutation and both matrix identities by direct Laplace expansions. The problem and earlier contributions by miniwife, ChihweiLHBird and lv1xx are on [OpenGoat](https://opengoat.com/c/pnp/t/00ab97e0ca3c801946b3bafb25eee5b1967876205d1adbabe001b8ce9a58fcc0). The orientation in the Lean proof follows the coefficient question there.
