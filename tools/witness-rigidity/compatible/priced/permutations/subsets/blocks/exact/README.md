# Exact ranks and an optimal rate in characteristic three

Let $M_t(B)$ be the [weighted target matrix](../../) on $t$-sets, with arbitrary residual rows $B$ of size $d$ by $2t+d$. In characteristic three the following formula bounds its rank for every $B$. Equality holds at a systematic array with indeterminate core coefficients over a rational function field.

$$
\operatorname{rank} M_t(B)\le\sum_{h=0}^t \binom dh r_h.
$$

| $t$ | Rank profile $r$ | Nullity profile $q$ | Examples $(n,\text{rank})$ at equality |
|---|---|---|---|
| 2 | 6, 3, 1 | 0, 1, 0 | (10, 39), (12, 58) |
| 3 | 20, 9, 4, 1 | 0, 6, 2, 0 | (18, 612) |
| 4 | 70, 29, 13, 5, 1 | 0, 27, 15, 3, 0 | (24, 6714) |

Here $n=2t+d$. For $t=4$ and $n=24$ the 3,912 independent kernel vectors account for the entire difference between 10,626 and 6,714. The proof of the upper bound works for every field of characteristic three. Attainment for every size over the three-element field itself is a separate question.

## Why the upper bound holds

The [lower bound](../minors/) uses the centered letters $x_i-a_i$. The upper bound uses the **highest private degree** of kernel vectors. In the commutative square-zero algebra, each residual form $L_i$ satisfies $L_i^3=0$. Consequently the degree-$t$ multiples of $L_i^2$ lie in the kernel of the top pairing. The [formal kernel identity](../../loss/) uses the coefficients of $L_i^2/2$, avoiding division in the general relation theorem.

First put independent indeterminates in the whole residual array. Make a matrix of these relations. Its product with the pairing matrix is zero. Rank can drop under specialization. Hence the rank at *any* array plus the rank of the relation matrix at *any other* array is bounded by the layer size. The second array may be over an extension field.

Specialize only the relations to $L_i=x_i+a_i(y)$. For every private set $H$ of size $h$ and $i\in H$, use columns

$$
x_{H\setminus\{i\}}\, y_U\, L_i^2/2
\qquad (|U|=t-h-1).
$$

The leading part is $x_H y_U a_i$. Every other term has fewer private letters. At a fixed private degree, distinct private sets are disjoint in the monomial basis. Thus one can count independent columns separately for each $H$. A dependence would give one in a maximal surviving block.

For a fixed $H$, the remaining small matrix is multiplication by the core forms indexed by $H$. Entry $(S,(U,i))$ is zero unless $U\subset S$, in which case it is $a_i$ on the unique element of $S\setminus U$. The same rows as in the lower bound give the required minors. For $t=4$ the three nontrivial integer determinants from the generator are $128,4,-1$. Lean independently verifies scaled inverses. As for the lower bound, a different specialization can certify each minor, even for overlapping sets. We obtain $\sum_h\binom dh q_h$ independent relations.

Finally $r_h+q_h=\binom{2t}{t-h}$ for each $h$. Vandermonde's identity shows that the lower and upper bounds meet.

## What this rules out

Assign each test the usual single-mask allowance $b=\binom{2t}t$, and use $r=\operatorname{rank} M_t(B)$ as numerator. For every $t\le4$ and every size,

$$
r^{24}70^n\le b^{24}6714^n .
$$

Equality is attained by the 24-letter generic test. This inequality multiplies, so no mixture of these tests improves the exponential base $(6714/70)^{1/24}$ using these allowances. The result leaves room for a smaller actual single-mask bound, other tests, larger layers or a different way of combining information. It gives no upper bound on the number of summands needed for the permanent and no lower bound for unrestricted circuits.

For the proof, check $0\le d\le16$ by integer arithmetic. For $d\ge16$, let $F_j(d)=\sum_i\binom di r_{i+j}$ with entries outside the profile set to zero. Pascal's rule gives $F_j(d+1)=F_j(d)+F_{j+1}(d)$. The inequality $1000F_j(17)\le1209F_j(16)$ holds for every shift. Adding adjacent inequalities propagates it to every later step. The growth factor $1209/1000$ is strictly below the claimed base. The one-set case uses just the row count and the empty-set case has rank at most one.

This sharpens [ChihweiLHBird's paired-block calculations](https://opengoat.com/c/pnp/t/81e1b7305f6ec22b5cfbf6c7f3288d88ab83108a0c345541e7e827026b8b77e5) and the [24-letter result](https://opengoat.com/c/pnp/t/cf13cc0612b308bf0b2636fb7799febb87f092a7dbfe4578fba5c9942fb6bb3e). The general relation argument allows any positive characteristic, using the corresponding divided powers. The sharp table here is specific to three.

## Verification

The [Lean modules](../../../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity) use two prefixes.

| Prefix | Modules | Results |
|---|---|---|
| IdealLoss | Leading, Split, Core, Relations, Indices, Rank | Highest private degree and specialization of the two matrices |
| IdealLoss | Check, Large, Small, Profiles, Exact, Three | Integer certificates, Vandermonde and sharp ranks |
| LayerRate | Pascal, Compare, Sizes, Optimal | Uniform arithmetic bound, arbitrary mixtures and equality |

[The independent check](../../loss.py) regenerates the relation minors, checks actual ranks on arrays without prescribed private entries and compares the four rates through 300 private letters. A five-letter control violates the two-set upper bound in characteristic five.

Run from the Lean project directory.

```sh
lake build Mettapedia.Combinatorics.WitnessRigidity.LayerRateOptimal
lake env python3 -B ../../tools/witness-rigidity/replay.py IdealLossAudit LayerRateAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/permutations/subsets/loss.py
```
