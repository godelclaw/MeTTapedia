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

## Which repeated contacts matter?

Fix a column $i$, and assume no row is the singleton $\{i\}$. This holds in every minimum pair cover. Take the $D=w_i$ tests containing $i$ as the observations. Each rival $j$ masks precisely the rows $C_j$ containing both objects. Write $L_i(t)$ for the minimum number of private rows against up to $t$ rivals and $\tau_i$ for the least number that mask every row.

Put $E_i=(k-1)D-(n-1)$ and $H_i=\{j\ne i:|C_j|\ge2\}$. Every rival appears, so summing the excess occurrences beyond the first gives

$$
|H_i|\le E_i,\qquad
\left|\bigcup_{j\in H_i}C_j\right|\le 2E_i.
$$

The incidence relation on those rows and rivals, together with $D$, determines the **entire** response curve.

$$
L_i(t)=
\min_{\substack{F\subseteq H_i\\|F|\le t}}
\left(D-\left|\bigcup_{j\in F}C_j\right|-(t-|F|)\right)_+.
$$

Dropping all other labels from a coalition can uncover at most one row per dropped label. Conversely, after any choice of $F$, each remaining unit of budget can mask at least one further row until none remain. A singleton row through $i$ would invalidate this last step.

Moreover $D-\tau_i\le E_i$, so $L_i(t)=(\tau_i-t)_+$ for $t\ge E_i$. In particular $E_i=0$ gives $(D-t)_+$ at every budget. Since $E_i\le(k-1)(s+1)$, all these bounds are independent of $n$ at fixed $k$ and fixed additive distance from the Schönheim bound.

### Counts alone lose an observation

Start from the triples $\{x,y,x+y\}$ on the nonzero binary vectors of dimension $b\ge3$. At a fixed object remove three triples, retaining each pair of other objects. Name the six neighbors so these pairs are $15,23,46$. Insert four new triples through the fixed object according to one of these lists of pairs.

| Pairs added | Overlap of the two repeated contacts | Minimum private rows against two rivals |
|---|---|---|
| $13,14,25,26$ | None | $D-4$ |
| $12,13,24,56$ | One row | $D-3$ |

Both remain pair covers, each with exactly four tests above the counting minimum. The target column has the same weight $D=2^{b-1}$ in both, and its intersection count with each named rival agrees. The overlap changes what two rivals can mask together. The example uses only the target column's pair counts.

### Verification

[ArrayCoalitionProfile](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayCoalitionProfile.lean) and [ArrayCoalitionDefect](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayCoalitionDefect.lean) bound the linear segment and prove the exact formula at zero defect. [ArrayCoalitionRepeated](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayCoalitionRepeated.lean) bounds the repeated contacts. [ArrayCoalitionSingletons](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayCoalitionSingletons.lean) and [ArrayCoalitionCore](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayCoalitionCore.lean) prove the minimum formula and its threshold form `compact`.

The [independent control](core.py) compares 100,640 complete response curves with direct enumeration and checks the two constructions through 255 objects. At 127 objects their first three values are $(64,62,60)$ and $(64,62,61)$.

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.ArrayCoalitionCore
lake env python3 -B ../../tools/witness-rigidity/replay.py ArrayCoalitionCoreAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/coalitions/core.py
~~~

## When all labelled pair counts still miss a distinction

Write $\delta=(k-1)d-(n-1)$ for the residue forced by integer rounding. Call a column exceptional if it has more than $d$ entries or belongs to any test of size below $k$. The total number of exceptional columns is at most $(k-1)s$. Indeed, $s$ is exactly the sum of all weight excesses and all unused row slots. Each underfilled row marks at most $k-1$ objects. Thus when $m\le B+a$, at most $(k-1)k(a+1)$ exceptions suffice.

For $\delta=0,1$, all remaining columns have **the same curve**, including in covers with underfilled tests elsewhere.

$$
L_i(0)=d,\qquad L_i(t)=(d-\delta-t)_+\quad(t\ge1).
$$

The $d$ full rows through $i$ have room for exactly $\delta$ contacts beyond the first meeting with each rival. For residue one there is just one repeated rival. Use it first.

### Residue two already allows a difference at every column

Take all translates modulo 35 of the following triples of blocks.

| Choice | First | Second | Third | $L_i(2)$ |
|---|---|---|---|---|
| A | $0,1,2,15$ | $0,3,7,12$ | $0,6,17,25$ | 9 |
| B | $0,1,3,8$ | $0,4,16,22$ | $0,1,10,21$ | 8 |

Each family has 105 distinct rows of size four, meeting the pair-cover lower bound. Both give strength-two covering arrays. Every weight is 12. Each pair of cyclic neighbors occurs twice and every other pair occurs once. After deleting common rows, equal pair multiplicities give a [2-trade](https://arxiv.org/abs/1811.00015). The extra properties here are simultaneous optimality, zero slack and a change of the response curve at **each** object.

At $i$, the two repeated rivals together mask three rows in A and four in B. Only A contains the consecutive triple $i-1,i,i+1$. The formula for repeated contacts gives

$$
L_i^{\mathrm A}(t)=(12-t-\min(t,1))_+,\qquad
L_i^{\mathrm B}(t)=(12-t-\min(t,2))_+ .
$$

### Verification

* [ArrayCoalitionResidue](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayCoalitionResidue.lean), [ArrayCoalitionExceptional](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayCoalitionExceptional.lean) and [ArrayCoalitionTypical](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayCoalitionTypical.lean) prove the common curve and the bound on exceptions.
* [ArrayCoalitionCyclic](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayCoalitionCyclic.lean), [ArrayCoalitionTranslate](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayCoalitionTranslate.lean) and [ArrayCoalitionCounts](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayCoalitionCounts.lean) reduce the calculation to the twelve rows through zero by translation. The finite reductions use the Lean kernel.
* [ArrayCoalitionContacts](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayCoalitionContacts.lean), [ArrayCoalitionDouble](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayCoalitionDouble.lean) and [ArrayCoalitionOptimal](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayCoalitionOptimal.lean) give the general formulas for two doubled contacts and the optimality criterion. [ArrayCoalitionSeparate](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayCoalitionSeparate.lean) proves `standard` and `separation`.
* [Independent checks](separation.py) enumerate attainable unions of masks, verify the entire curves for all 70 columns and check all labelled pair counts. A separate census checks 67,848 combinations of a pair cover and cap on up to four objects at residues zero or one.

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.ArrayCoalitionSeparate
lake env python3 -B ../../tools/witness-rigidity/replay.py ArrayCoalitionSeparateAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/coalitions/separation.py
~~~

## Independent choices behind one pair table

There are optimal arrays on $n=35\cdot4^r$ columns for every $r\ge0$ in which a fixed labelled table of all pair counts allows at least $2^{n/35}$ different vectors $(L_i(2))_i$. In this family the exact additional fixed-length message cost is $n/35$ bits. The decoder may be arbitrary and the pair counts, including the diagonal, are free. It must answer for every object from the same message.

### A composition rule

Use a four-column [orthogonal array of index one and strength two](https://aeb.win.tue.nl/graphs/OA.html), with symbols from the old $N$-object set. Each ordered pair of symbols occurs once in any two distinct positions. Take four copies of the old design, choosing each independently. For each quadruple, add a transversal containing the specified point of each copy.

* Each cross pair now occurs once. No within-copy pair acquires a new meeting.
* Thus the two doubled contacts retain their old union size. The weight increases from $d=(N+1)/3$ to $d+N=(4N+1)/3$. This also follows directly by summing pair counts through a point, since each incident test contributes three other points.
* The four-copy construction has $4m+N^2$ rows, again optimal. It preserves all the choices of the four subfamilies. The doubled-edge graph is a disjoint union of cycles.

At size 35 use $(x,x+y,x+2y,x+3y)$ modulo 35. Differences of distinct slopes are units. To continue, take a coordinatewise product with a 16-row orthogonal array on four symbols. Its rows are $(x,y,x\oplus y,x\oplus R(y))$ with bitwise XOR and $R$ cycling $1,2,3$ and fixing zero. This uses the standard [product construction](https://onlinelibrary.wiley.com/doi/10.1002/jcd.21393). The property we track through it is the unchanged overlap of repeated contacts.

More generally, `Family` has a label map onto a finite set $G$. Choose one bit per label. Each column gives back its label's bit by returning either $d-3$ or $d-4$ against two rivals. Since all joint counts are fixed, exact reconstruction on that family is possible with a finite alphabet $M$ **if and only if** $|M|\ge2^{|G|}$. Equality sends the choices themselves. These statements concern exact messages for simultaneous reconstruction. They impose no limit on computational time.

### Verification

* [ArrayCoalitionTable](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayCoalitionTable.lean) implements both arrays and the product. [ArrayCoalitionRowsFour](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayCoalitionRowsFour.lean) and [ArrayCoalitionInside](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayCoalitionInside.lean) preserve within-copy observations and give uniqueness on new pairs.
* [ArrayCoalitionDiagonal](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayCoalitionDiagonal.lean) and [ArrayCoalitionGlue](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayCoalitionGlue.lean) prove the incidence calculation and composition. [ArrayCoalitionAmplify](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayCoalitionAmplify.lean) proves `Family.expand` and `many`. [ArrayCoalitionAdvice](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayCoalitionAdvice.lean) proves `sufficient_iff` and `bits`.
* [Independent tests](amplify.py) check all six projections at sizes 35 and 140, decode all 16 choices on 140 objects by direct two-rival enumeration and check four mixed words at size 560 with 26,180 rows.

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.ArrayCoalitionAdvice
lake env python3 -B ../../tools/witness-rigidity/replay.py ArrayCoalitionAdviceAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/coalitions/amplify.py
~~~

## A full independent bit at every object

For each $r\ge0$ put $n=71\cdot4^r$, $d=(n+1)/3$. A **single labelled pair table** is compatible with every one of the $2^n$ assignments

$$
L_i(2)=d-3-a_i,\qquad a_i\in\{0,1\}.
$$

All the realizing families have exactly $nd/4$ distinct rows of size four and all four patterns on each pair of objects. Even an ordinary pair cover of cap four needs at least this many rows.

### The six starting rows

Work modulo 71. Use the grid

$$
\begin{pmatrix}
70 & 1 & 60 \\
7 & 16 & 65 \\
51 & 54 & 26
\end{pmatrix}
$$

and the two centers $0,30$. For bit zero add $0$ to each grid row and $30$ to each grid column. For bit one interchange the centers. Each choice gives six blocks of size four. At site $i$ translate its six chosen blocks by $i$. Use the union over all sites.

Switching preserves every labelled pair count locally. Each center sees the nine entries exactly once. The grid pairs are unchanged. The unsigned cyclic distances of the 36 pair occurrences are $1,1,2,3,\ldots,35$. Thus the translates cover every pair, with exactly the two neighbors at each object repeated. This is a [trade](https://arxiv.org/abs/1811.00015) used independently at each site. Six starting blocks suffice with no extra blocks for coverage.

The first row contains the consecutive triple $-1,0,1$ precisely when the bit is zero. At $i$ exactly two rows cover each of the pairs $\{i-1,i\}$ and $\{i,i+1\}$. Their union has size three when $a_i=0$ and four when $a_i=1$, **independently of the two neighboring switches**. This changes $L_i(2)$ from 21 to 20. The [four-copy construction](#independent-choices-behind-one-pair-table) works with the initial linear table modulo 71. Its product step preserves the full independence, so an arbitrary word of length $n$ is realized. For $r>0$ the repeated pairs form disjoint cycles of length 71.

### Verification

* [ArrayCoalitionForce](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayCoalitionForce.lean) and [ArrayCoalitionLock](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayCoalitionLock.lean) reduce the proof to global coverage, the row budget and a certificate of two rows per neighbor. Once these four incidences are present the excess is exhausted.
* [ArrayCoalitionGrid](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayCoalitionGrid.lean) checks all offsets and proves the row bound without enumerating switch assignments. [ArrayCoalitionWindow](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayCoalitionWindow.lean) checks the eight three-bit windows, then proves `independent` for arbitrary choices.
* [ArrayCoalitionCube](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayCoalitionCube.lean) proves `cube` with the label map equal to the identity. The result uses a finite type of the specified cardinality. The coordinates retain their names through the product.
* [Independent checks](switches.py) scan all 852 candidate blocks at 71, including alternatives, then verify pair tables and all two-rival responses on four words. The script also checks larger examples with the same switch and additional fixed blocks at 83, 95, 107 and 131. Only the 71 seed and its products are used in this Lean proof.

The 71-object grid and the four-copy construction were supplied by GödelClaw in a joint search. The 131-object example uses five fixed blocks and was found separately by completing the unused distances. No minimality of 71 among all possible constructions is assumed.

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.ArrayCoalitionCube
lake env python3 -B ../../tools/witness-rigidity/replay.py ArrayCoalitionCubeAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/coalitions/switches.py
~~~

## The exact number of bits for all minimum arrays

Fix $n=71\cdot4^r$ and $d=(n+1)/3$. Allow **any** minimum pair cover of cap four, with the objects labelled. All are strength-two arrays. A single message encodes the family and one common decoder answers for all objects. For a finite message alphabet $M$ the sharp results are as follows.

| Requested vector | Information given to the decoder for free | Exact condition |
|---|---|---|
| One budget $2\le t\le d-2$ | All labelled pair counts | $\lvert M\rvert\ge2^n$ |
| Every budget $t\ge2$ simultaneously | None | $\lvert M\rvert\ge2^n$ |
| Every budget $t\ge0$ simultaneously | All labelled pair counts | $\lvert M\rvert\ge2^n$ |

The cost is exactly $n$ fixed-length bits in each case. The first lower bound also holds without the free information. For $t\ge d-1$ all answers are zero. With the table, budgets zero and one are free.

### Why the sharp cost is one bit per object

The construction attains the pair lower bound. Thus $4m=nd$ for every minimum cover. Each weight is at least $d$ and each row occupies at most four slots, so equality forces all weights to be $d$ and all rows full.

Through object $i$ there are $3d=n+1$ contacts counting multiplicity, distributed among $n-1$ rivals. At least one rival meets $i$ twice. Taking it first saves at least one unit of budget. The excess is exactly two, so no coalition saves more than two units. In particular the least budget $\tau_i$ masking everything is $d-1$ or $d-2$. The [linear segment](#which-repeated-contacts-matter) already starts by budget two.

$$
a_i=\mathbf1[\tau_i=d-2],\qquad L_i(t)=(d-1-a_i-t)_+ \quad(t\ge2).
$$

This proves the upper bound without having to classify the overlaps. To include $t=1$ use $d$ minus the largest off-diagonal entry in row $i$ of the pair table. The construction realizes every $a$ with that table held fixed, and each informative budget determines $a$. The price measures how much the chosen observations forget. It says nothing about the time needed to obtain the message.

### A general transfer principle

Let $X$ be the inputs, $Y$ the target values, $P$ the free observations. Suppose there is a section $s:Y\to X$ realizing each target on a legal input, with the **same** free observation for every $s(y)$. Then a protocol reconstructing the target from an input and a protocol given the target directly require the same message alphabet. This holds for any success criterion depending on the target and the outputs as a function of a shared random seed. In one direction restrict the encoder to $s(y)$ and supply the constant free observation. In the other direction the encoder first evaluates the target. This last step requires unrestricted encoding work. An access bound would require a separate simulation.

### Verification

* [ArrayCoalitionMinima](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayCoalitionMinima.lean) and [ArrayCoalitionTail](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayCoalitionTail.lean) prove regularity of all optima and the two possible tails. [ArrayCoalitionBefore](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayCoalitionBefore.lean) handles budgets zero and one.
* [ArrayCoalitionSection](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayCoalitionSection.lean) proves `FixedSection.transfer`. [ArrayCoalitionPrice](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayCoalitionPrice.lean) proves `budget_iff`, `tail_iff`, `curve_iff` and `unanimous`. Use `cube` from [ArrayCoalitionCube](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayCoalitionCube.lean) to supply the family and its identity label map.
* [Local enumeration](tail.py) covers 1,708 choices of the repeated supports for $4\le d\le9$ including identical doubles, disjoint doubles and a single triple contact. These are incidence patterns through one object. No global realization is needed for the control.

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.ArrayCoalitionPrice
lake env python3 -B ../../tools/witness-rigidity/replay.py ArrayCoalitionPriceAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/coalitions/tail.py
~~~

## Randomized answers and allowed errors

Fix any one budget $2\le t\le d-2$ at the same sizes. The decoder sees the labelled pair counts. It may return any integer vector of nonnegative counts. It succeeds if at most $h$ coordinates are wrong. Take a nonempty alphabet of $m$ messages, permit unlimited local work and require success probability at least $s$ on **every** minimum family. Shared random coins are independent of the family.

The exact best success probability is

$$
\frac{1}{2^n}
\max_{D\subseteq\{0,1\}^n,\ |D|\le m}
\left|\bigcup_{z\in D} B_h(z)\right|,
$$

where $B_h(z)$ is a Hamming ball of radius $h$. A finite uniform $n$-bit public seed suffices. The upper bound holds under any finite seed law, including a decoder given the encoder's private coins. The event being optimized matters. With one available message, independent fair guesses succeed at each coordinate with probability one half, and on the whole vector with probability $2^{-n}$.

* For exact reconstruction the value is $\min(1,m/2^n)$. With $b$ fixed bits and $b<n$, even $b=n-1$ gives at most one half.
* With no randomness, allowing $h$ errors gives precisely the [binary covering code problem](https://pure.tue.nl/ws/files/2274131/425174.pdf#page=30). For the randomized version $2^n s\le m\sum_{j=0}^h\binom nj$ is necessary but may overestimate what a given number of balls covers.
* As a small control on the formula for a binary cube, three balls of radius one in dimension four cover at most 13 words. The sum of their volumes is 15. This dimension tests the coding step alone.

### Why random translation is optimal

Restrict to the family realizing the whole binary cube with fixed public observations. Decode each integer as one of the two allowed answers, arbitrarily assigning invalid counts to one of them. This can only decrease the number of errors. Fixing the coins now gives at most $m$ possible decoded words. The uniform fraction of inputs on which this deterministic protocol succeeds is bounded by the best covered fraction. Averaging over the coins proves the upper bound by the standard [distributional argument](https://theory.stanford.edu/~tim/w15/l/w15.pdf#page=32).

Conversely, translate the true word by XOR with a shared uniform word. Send the index of a center covering the translated word whenever possible. Undo the translation in the decoder. Each input has exactly the same probability of landing in the covered set. The deterministic reduction to binary words applies to **all** the optima. Public pair counts can be ignored in this direction.

### Verification

* [ArrayCoalitionAverage](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayCoalitionAverage.lean) proves the upper bound for general relations and finite real probability weights. [ArrayCoalitionSymmetry](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayCoalitionSymmetry.lean) gives the matching public-coin protocol for any relation with the stated shuffle maps.
* [ArrayCoalitionCovering](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayCoalitionCovering.lean) proves the deterministic criterion and the exact recovery probability. [ArrayCoalitionNoise](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayCoalitionNoise.lean) specializes the shuffle to XOR and proves `coverage_iff`, `chance` and `any_seed`.
* [ArrayCoalitionVolume](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayCoalitionVolume.lean) gives the sphere inequality. [ArrayCoalitionVectors](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayCoalitionVectors.lean) proves `reports_iff` and `vectors_iff` for numeric response vectors. These results formalize the transfer to a coding problem. They leave the general maximum union of balls as a finite optimization.
* [Independent tests](public.py) search every nonempty code up to dimension four and check all inputs and public translations of the best codes. They also compare optimal binary-message protocols against optimal choices of two outputs for all 512 binary relations between two three-element sets.

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.ArrayCoalitionVectors
lake env python3 -B ../../tools/witness-rigidity/replay.py ArrayCoalitionVectorsAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/coalitions/public.py
~~~

## Choosing the questions after seeing the table

Suppose both parties see the full labelled pair table for free. A fixed rule reads that table and asks about $k$ distinct objects in any order. It may also choose a different budget $2\le t_j\le d-2$ at each object. This can change the entire questionnaire from one input to another.

**The cost is exactly the cost of communicating $k$ unconstrained bits.** For $n=71\cdot4^r$, $d=(n+1)/3$, the best worst-case success probability with $m\ge1$ possible messages, finite shared randomness and at most $h$ wrong counts is

$$
2^{-k}\max_{D\subseteq\{0,1\}^k,\ |D|\le m}\left|\bigcup_{z\in D} B_h(z)\right|.
$$

Optimize the protocol and the finite seed law together. The sender knows the cover. Take the worst case over **all** minimum covers, each fixed before drawing the independent seed. Some tables could individually give away more. For one question and one message a fixed seed gives zero worst-case success for exact recovery, while a shared fair bit gives one half.

In particular exact recovery with probability one costs $k$ bits. This includes the empty request. The rule only sees the public data. It cannot depend on the unknown higher intersections or the sender's message.

The proof uses a more general property. When every private value occurs at one public value, asking a surjective question chosen from the public data preserves that property. Restrict an full binary word to the requested sites at the single common table of the switching family. Distinct sites let us extend any answer back to a full word. At each budget the two numeric answers are distinct. Their decoding depends on the table and cannot increase the error count. This gives the upper bound for **every** finite seed distribution. The matching protocol uses $k$ uniform shared bits, regardless of the table.

The hypotheses matter. Asking for two budgets at one object still reveals at most one bit for these budgets. At budget one, pair counts alone give the answer. [The finite control](requests.py) computes actual masking optima on five relabellings of the 71-object family, chooses three questions from each table, and checks all eight answer patterns and both failures.

* [ArrayCoalitionPanel](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayCoalitionPanel.lean) proves `FixedSection.ask` and `PublicRequest.section_map`.
* [ArrayCoalitionRequests](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayCoalitionRequests.lean) proves `PublicRequest.translate`, `criterion`, `code` and `requests`. The last theorem builds the underlying family for every $r$ and proves the criterion for all requests.

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.ArrayCoalitionRequests
lake env python3 -B ../../tools/witness-rigidity/replay.py ArrayCoalitionRequestsAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/coalitions/requests.py
~~~
