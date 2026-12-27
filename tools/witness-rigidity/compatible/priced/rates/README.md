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

## Verification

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
