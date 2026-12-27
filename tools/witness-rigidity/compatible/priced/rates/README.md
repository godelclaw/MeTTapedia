# How much does a change of order cost?

Take a finite witness alphabet $W$ and any continuation set $X$. In $n$ copies, all word pairs in $W^n\times X^n$ are available and acceptance means acceptance in each coordinate. Given an offer of rows, retain a subfamily preserving the answer to every continuation and budget test. Take the smallest possible size and then the maximum over offers.

* $U_n$ is this number with all prices equal.
* $P_n$ is the maximum over a single linear ordering of the rows with ties allowed, fixed before seeing the continuation.
* $C_n$ is the same quantity with any specified witness price. For the common rate theorem the price is totally ordered and independent of the continuation. It may depend on the entire word and vary arbitrarily with $n$.

There is a real number $b\ge 0$ such that at **every** $n>0$

$$
U_n\le C_n\le P_n\le b^n,
\qquad \lim_n U_n^{1/n}=\lim_n C_n^{1/n}=\lim_n P_n^{1/n}=b.
$$

This includes the empty support, with $b=0$. On the [Petersen spoke cut](..#the-sharp-support-rank-and-the-rate-of-independent-repetition) the answer is $b=21$. One copy has $U_1=12$ and $P_1=21$.

## How to get a uniform bound from one finite pattern

The [representative theorem](..) identifies $U$ with induced matching size and $P$ with triangular size. Suppose two patterns use $k+1$ and $\ell+1$ ordered levels. Pair the rows and columns. Adding the level numbers gives a pattern of product size on at most $k+\ell+1$ levels. Acceptance by another diagonal column requires a strict increase in each changed coordinate. It suffices to realize the product tests on the selected rectangle. No global condition on how the implementation encodes the pairs is required.

Consequently $U_{m+n}\ge U_m U_n$, and likewise for $P$. Fekete's lemma applied to $-\log U_n$ gives $b$ with $U_n\le b^n$ when some entry is present. If an $n$-coordinate pattern has size $r$ on $k+1$ levels, repeat it $d$ times and take a largest class of equal sums. Flattening the words gives

$$
r^d \le (dk+1)U_{dn}\le (dk+1)(b^n)^d.
$$

Thus $r\le b^n$. In particular use the largest triangular pattern, with one level per row. The sandwich now gives all the asserted limits.

[Groenland et al., Lemma 7.1](https://arxiv.org/abs/2312.03859) give the induced matching capacity bound for one triangular pattern by balanced types. Applying their lemma to powers also gives the basic rate equality. The argument here records the level count at every length, proves the limits in Lean and allows arbitrary price schedules between the endpoints. The [Helly capacity manuscript](https://hexagonmath.org/pdf/2612.04737v1) also uses induced matchings. A largest inclusion-minimal cover with all columns prescribed can differ from the worst minimum over offers.

## When the continuation selects the order

Let $p(w,x)$ have values in any preorder. A candidate ranking $q$ respects one accepted pair $(w,x)$ if every row $v$ also accepted by $x$ with $q(v)\le q(w)$ has $p(v,x)\le p(w,x)$. Suppose every accepted pair is respected by at least $d>0$ rankings out of a list of $m$. Then

$$
d\,\mathrm{width}(R,p) \le m\,P.
$$

Choose a maximum private family with one distinguishing continuation per row. For each ranking, keep the rows where it respects the selected pair. Those rows remain private at the fixed ranking and there are at most $P$ of them. Sum the incidences in both orders. At a sequence of lengths a fractional loss $m_n/d_n$ with $n$th root tending to one therefore preserves the rate. A growing number of continuations by itself gives no lower bound.

For equality, use pairs $(a,i)$ as both rows and columns. Compatibility reads only $a$. A static price forces at most one row per $a$. The column with second label $i$ charges zero for that label and one otherwise. Every row becomes indispensable, an exact factor of the number of labels. On universal support for length $n$ words, the same binary price forces $|W|^n$ rows while even the best static order forces only one.

## Costs that depend on the continuation

Consider prices on the accepted entries of this complete table.

| Witness | Continuation A | Continuation B |
|---|---:|---:|
| First | 0 | 0 |
| Second | 2 | 1 |

The first row is always cheaper. Every offer has a representative of size at most one. Yet the unique cheapest assignment of the two columns to distinct witnesses has cost one and uses both rows. Charging the first row an additional $3/2$ makes both choices strictly necessary on the two-row offer. Even with **no** additional charge the two independent words First–Second and Second–First now win at A–B and B–A respectively. In the limit this table has representative growth rate two.

### A finite identity

Let $A(w,x)$ be a real charge for an accepted pair and $+\infty$ otherwise. Write $D(A)$ for the maximum, over finite offers from a fixed finite row set, of the minimum representative count preserving all budgets. The column set may be infinite. Write $t(A)$ for tropical rank in the min convention. This is the size of the largest square submatrix having a unique minimum-cost bijection of finite cost, with value zero if no entry is available. For a row charge $u$ write $(A+u)(w,x)=A(w,x)+u(w)$. Then

$$
D(A) \le t(A) = \max_u D(A+u).
$$

To see the equality, number the rows and columns of a minor so its winning assignment is diagonal. Form the differences $d(i,j)=A(j,i)-A(i,i)$ where available. Uniform advantage $\epsilon$ after adding row charges means

$$
\epsilon + u(i)\le d(i,j)+u(j)
\quad\text{for every allowed }j\ne i.
$$

This holds for some $u$ exactly when every feasible reassignment $\sigma$ has excess cost at least $\epsilon$ times its number of moved positions. Necessity follows by summing. For sufficiency, subtract $\epsilon$ from the off-diagonal differences. Every simple cycle has nonnegative cost, since rotating its vertices gives a reassignment. At each vertex take the least cost of a simple path starting there, allowing a path of length zero. Prepending one edge and excising a cycle if necessary gives the inequalities. In particular a unique optimum permits some $\epsilon>0$. With no alternative feasible assignment, every finite margin is possible.

The adjusted rows form a private family. Conversely, choose one private column per row of such a family. Strict inequalities imply distinct rows and columns and make the diagonal the unique cheapest assignment after summing and cancelling the row charges. This also proves invariance of $t$ under arbitrary row and column offsets. For zero accepted costs the tropical rank is exactly the triangular size.

### An asymptotic identity

Let $A^{\otimes n}$ use independent words, summed charges and coordinatewise feasibility. Put $D_n=D(A^{\otimes n})$ and $t_n=t(A^{\otimes n})$. There is $b\ge 0$ such that

$$
 D_n\le t_n\le b^n\quad(n>0),
 \qquad \lim_n D_n^{1/n}=\lim_n t_n^{1/n}=b.
$$

For a fixed $n$, take an optimal minor. Subtract the smallest row adjustment from all adjustments and round down to the grid of step $\epsilon$. Every rounding error is strictly smaller than the certified margin, so strict preference remains. Let $k$ bound the largest resulting integer label. In $m$ independent copies, restrict the rows to a largest class of equal total label. The adjustments cancel for comparisons inside this class. Flattening the words gives

$$
t_n^m\le(mk+1)D_{mn}.
$$

Here $k$ depends on the chosen minor and $n$, and may be large. The proof fixes $n$ before sending $m$ to infinity. The product of two private families is private for summed charges, so Fekete's lemma and the same linear-loss argument apply. In particular adding **fixed** row and column offsets to the one-copy table leaves the rate unchanged. Absolute threshold answers need not stay equal.

### How shared history changes the answer

Use all words of length $m+n$ with Hamming distance as price. The unadjusted representative count and tropical rank both equal $|W|^{m+n}$. Assign distinct nonnegative integer labels to the prefixes of length $m$. Add the row charge $(m+n+1)$ times the prefix label. The count becomes **exactly** $|W|^n$ for a nonempty alphabet, while the tropical rank stays $|W|^{m+n}$.

Indeed, a cheaper label beats a more expensive one at every continuation. Within a label each word wins at itself. Thus the largest private family is exactly a largest label class. These charges can depend on the whole prefix and have exponentially many levels. The effect survives in the limit when the prefix occupies a fixed positive fraction of the word. The example concerns the size of an explicit menu. A device seeing the whole input can use another representation.

### Prior work and checks

The tropical rank definition is from [Develin, Santos and Sturmfels](https://arxiv.org/abs/math/0312114). Related unique assignment and scaling arguments appear in [Akian, Gaubert and Guterman, §4.3](https://www.cmap.polytechnique.fr/~gaubert/COURSM2/SCHEDULINGGAMES/FURTHERREADING/AkianGaubertGutermanIJACfinal.pdf). The dual inequality is the classical potential characterization of the minimum cycle mean, as in [Végh's notes, Chapter 1](https://www.laszlovegh.eu/bonn/Bonn-stronglypoly.pdf). The mathematical connection developed here is the interpretation by priced representatives and the finite loss estimate relating that interpretation to independent tropical tensor powers. The powers used here have exponentially many rows. Ordinary iterated matrix composition has different dimensions.

| Lean source | Results |
|---|---|
| [Paths](../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/CostDualPaths.lean), [minima](../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/CostDualMinimum.lean), [margin](../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/CostDualMargin.lean) | Cycles as permutations, simple path minima, exact margin criterion |
| [Model](../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TropicalMenuModel.lean), [rank](../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TropicalMenuRank.lean) | Local inequalities, unique assignment, sharp maximum over row charges |
| [Grid](../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TropicalMenuDiscrete.lean), [offsets](../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TropicalMenuOffsets.lean) | Quantization, invariance, zero-cost identification |
| [Tensor](../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TropicalMenuTensor.lean), [repetition](../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TropicalMenuRepeat.lean), [capacity](../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TropicalMenuCapacity.lean) | Finite and asymptotic identities including empty support |
| [Hamming distance](../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PriceRegisterHamming.lean), [prefix](../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PriceRegisterPrefix.lean) | Exact loss from a prefix charge |

The [dual](../../../CostDualAudit.lean), [tropical](../../../TropicalMenuAudit.lean) and [register](../../../PriceRegisterAudit.lean) audits cover 11, 35 and 10 results. A separate [finite test](tropical.py) enumerates all 19,683 three-by-three tables with entries absent, zero or one. Of these, 11,082 have tropical rank three. Their unadjusted counts are one in 1,692 cases, two in 8,640 and three in 750. The test enumerates assignments and directly searches for adjustments attaining the best finite margin or a positive margin when it is unbounded. It also checks 256 two-by-two tables and their squares, and all four prefix lengths on three binary letters.

```sh
lake build Mettapedia.Combinatorics.WitnessRigidity.PriceRegisterPrefix
lake env python3 -B ../../tools/witness-rigidity/replay.py CostDualAudit TropicalMenuAudit PriceRegisterAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/rates/tropical.py
```

## Verification of the order bounds

| Lean source | Results |
|---|---|
| [Counts](../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PatternRateCounts.lean) | Extremal counts, empty relation and one-sided price bounds |
| [Product](../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PatternRateProduct.lean) | Independent product tests and addition of level ranges |
| [Repetition](../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PatternRateRepeat.lean) | Concatenation, flattening and amplification |
| [Growth](../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PatternRateGrowth.lean) | Fekete bound and removal of linear loss |
| [Limit](../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PatternRateLimit.lean) | Common rate and finite bound |
| [Orders](../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PatternRateOrders.lean) | Fractional bound for changes of order |
| [Sharpness](../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PatternRateSharp.lean) | Arbitrary amplification by varying the continuation |

The [audit](../../../PatternRateAudit.lean) names 31 results. An [independent enumeration](repeat.py) minimizes directly over submenus. Of the 19,683 three-by-three tables with entries absent, zero or one, 708 exceed the static maximum. Of these, 156 attain the fractional bound with the six permutations and 90 give strict increases at both comparisons. Of 256 products of two binary two-by-two supports, 16 give a strict supermultiplicative gain for $U$ and none for $P$. The enumeration also checks the two separation examples. These counts are computational checks. The general theorems use no enumeration.

Run from the Lean project directory.

```sh
lake build Mettapedia.Combinatorics.WitnessRigidity.PatternRateSharp
lake env python3 -B ../../tools/witness-rigidity/replay.py PatternRateAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/rates/repeat.py
```
