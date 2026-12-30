# How many observations survive a coalition?

There are $D$ observations. Each label masks a specified subset. Write $L(t)$ for the fewest observations left visible after choosing at most $t$ labels and $\tau$ for the least number that mask everything. Assume a finite cover exists. Labels can overlap arbitrarily, and different observations may carry the same labels.

Equivalently, $D-L(t)$ is the [maximum coverage objective](https://thibaut.horel.org/submodularity/papers/feige1998.pdf#page=1) for a fixed label budget. The question here is extremal. What does knowing the full cover number force at **every** smaller budget?

## A sharp bound and two tests for equality

Write $D=q\tau+r$ with $0\le r<\tau$ and $D>0$. Put $x_+=\max(x,0)$. Then

$$
(\tau-t)_+\ \le\ L(t)\ \le\ q(\tau-t)_++(r-t)_+.
$$

One family attains the upper bound simultaneously for all $t$. Partition the observations among $\tau$ labels, with $r$ blocks of size $q+1$ and the others of size $q$. More generally, the following are equivalent.

* Equality in the upper bound holds at every budget.
* Equality holds at $1$ and $r+1$.
* Every label masks at most $q+1$ observations, and no $r+1$ labels have pairwise disjoint supports all of size $q+1$.

For example, block sizes $(3,3,1)$ pass the first test alone. Block sizes $(4,2,2,2)$ pass the second alone. The tests can coincide or become redundant for particular parameters. They concern exact values of the coverage objective. Computing these values may be costly.

### Proof

The lower bound follows by supplementing any choice with one label per exposed observation. For the upper bound, assign each observation to a label in a minimum cover and order the labels by decreasing assigned count. For $1\le t\le\tau$, either the first $t$ labels each have at least $q+1$ assignments or the remaining $\tau-t$ labels each have at most $q$. This gives the two pieces. The Lean proof uses successive deletions and proves the more general bound

$$
L(t)\le\max\big(q(|T|-t)_+,\ (D-(q+1)t)_+\big)
$$

for every cover $T$ and every nonnegative integer $q$. In particular, taking $q=1$ gives $L(t)=(\tau-t)_+$ as soon as $t\ge D-\tau$.

For equality, budget one limits every support. Budget $r+1$ excludes a packing of $r+1$ disjoint full supports because it would mask one more observation than allowed. Conversely, enumerate any $t$ labels. Those adding $q+1$ previously unseen observations have disjoint full supports. There can be at most $r$ such increments. This bounds the union by $qt+\min(t,r)$, proving equality up to $\tau$. The remaining budgets leave zero.

### Verification

* [ArrayCoalitionCover](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayCoalitionCover.lean) proves the supplementation bound and existence of minimizers.
* [ArrayCoalitionGain](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayCoalitionGain.lean) and [ArrayCoalitionTradeoff](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayCoalitionTradeoff.lean) prove the integral upper bound and the final linear segment.
* [ArrayCoalitionBalanced](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayCoalitionBalanced.lean) proves sharpness. [ArrayCoalitionPacking](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayCoalitionPacking.lean) bounds unions via disjoint supports. [ArrayCoalitionEquality](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayCoalitionEquality.lean) gives `two_tests` and `sparse_of_two`.
* [Independent enumeration](envelope.py) computes actual unions on all covering families of distinct nonempty supports on up to four observations and those with at most five labels on five observations. Of 215,189 covering families, 86,534 attain the upper bound at every budget.

From `lean/mettapedia` run

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.ArrayCoalitionEquality
lake env python3 -B ../../tools/witness-rigidity/replay.py ArrayCoalitionEqualityAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/coalitions/envelope.py
~~~

## When a pair cover already gives every observation

Let $m$ distinct tests of size at most $k\ge2$ cover every pair among $n\ge2$ objects. Each test is one binary row. Columns need not start distinct. Write

$$
d=\left\lceil\frac{n-1}{k-1}\right\rceil,\qquad
B=\left\lceil\frac{nd}{k}\right\rceil,\qquad
s=km-nd .
$$

Column $i$ has weight $w_i\ge d$, so $m\ge B$ and $\sum_i(w_i-d)\le s$. Underfilled tests are allowed. Against any set $F$ of $t$ other columns, let $l_i(F)$ count the rows containing $i$ and avoiding $F$. This is the private row count used in [disjunct matrices](https://webdocs.cs.ualberta.ca/~ghlin/src/Paper/CDL09.pdf#page=2).

$$
l_i(F)\ \ge\ n-1-t-(k-2)w_i\ \ge\ n-1-t-(k-2)(d+s).
$$

Indeed the $n-1-t$ outsiders must all meet $i$. Each row containing $i$ reaches at most $k-2$ outsiders plus one if it avoids $F$. For one competitor $j$, let $l=l_i(\{j\})$. Both endpoints consume the same total slack, so $2w_i-l\le w_i+w_j\le2d+s$. Consequently,

$$
kl\ge 2n-4-(k-2)(2d+s),\qquad
\#00(i,j)\ge m-2d-s .
$$

Strict positivity of both right sides forces all four patterns on every ordered pair. There is also a simple sufficient condition in terms of the number of tests. For any integer $a\ge0$,

$$
m\le B+a,\qquad n>k^2\big(k(a+1)+2\big)
\quad\Longrightarrow\quad\text{the given tests already form a strength-two covering array.}
$$

The conclusion applies to **every** cover satisfying the hypotheses. No change of rows is required.

### Consequence for the three minima

Let $C(n,k,2)$ denote the ordinary pair-cover minimum. For $n\ge k$, allowing blocks of size at most $k$ gives the same minimum as requiring size exactly $k$. Enlarge smaller blocks and remove duplicates. Chee, Colbourn, Ling and Wilson prove a bounded additive estimate over the pair-cover lower bound for each fixed $k$ in [Covering and packing for pairs, Theorem 3.2](https://www1.spms.ntu.edu.sg/~ccrg/documents/covpack.pdf#page=5).

It follows that for each fixed $k\ge2$ and all sufficiently large $n$, the following minima are **equal**.

1. Cover every pair.
2. Cover every pair and distinguish the columns.
3. Realize all four binary patterns on every pair.

There is an exact consequence for [extension at cap $k+1$](../cap/README.md#an-inverse-problem-with-one-less-unit-of-capacity). For all sufficiently large $m$, simultaneously for every $r\ge1$,

$$
\text{every eligible family of }m\text{ tests fits within }r\text{ additions}
\quad\Longleftrightarrow\quad
m<C\big(r(k+1)+1,k,2\big).
$$

The two eventual statements use the published estimate. Lean proves the implications with the estimate as an explicit hypothesis. The finite inequalities here and the earlier inverse in terms of distinct pair covers are self-contained.

### Verification

* [ArrayCoalitionRows](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayCoalitionRows.lean) and [ArrayCoalitionDegree](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayCoalitionDegree.lean) give the outsider count and total slack.
* [ArrayCoalitionMargins](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayCoalitionMargins.lean) bounds coalitions, directed differences and common zeros. [ArrayCoalitionAutomatic](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayCoalitionAutomatic.lean) and [ArrayCoalitionLarge](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayCoalitionLarge.lean) give the finite criteria.
* [ArrayCoalitionMinimum](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayCoalitionMinimum.lean) proves `complete`, `equal_minima` and `eventual_minima`. [ArrayCoalitionInverse](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayCoalitionInverse.lean) proves `ordinary_inverse`.
* [Independent checks](automatic.py) examine 50,360 pair covers through four objects, including 22,789 missing a pattern. A 127-column example with two underfilled rows meets the sufficient conditions and realizes all patterns.

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.ArrayCoalitionInverse
lake env python3 -B ../../tools/witness-rigidity/replay.py ArrayCoalitionInverseAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/coalitions/automatic.py
~~~
