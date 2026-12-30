# Exact extension costs with a fixed cap

Start with $m$ distinct binary tests on at least two objects. Columns are distinct, and every two columns have a common positive test. Each test is positive on at most $u=k+1$ objects, $k\ge2$. Keep all old tests. How many more tests with the same cap suffice to realize $00,01,10,11$ on every pair?

## When counting positive incidences is exact

Call an object a **tail** if its column is properly contained in another. Let $T$ count the tails. Every tail needs a new positive test to separate it from at least one larger column. Thus $r$ new tests require $T\le ru$.

[ArrayCapTight](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayCapTight.lean) proves the converse for $r\ge3$ whenever, writing $\ell=k(k+1)$,

$$
T\ge4k\ell,\qquad 2k\ell\,m k(k-1)\le (2k\ell+1)T^2 .
$$

This is a finite sufficient condition. The first inequality alone forces $\lceil T/u\rceil\ge3$, so the optimum in this regime is exactly $\lceil T/u\rceil$.

1. Restrict every old test to the tails. Each nonempty test contained a column maximal under inclusion, so the new cap is at most $k$. Removing duplicate rows preserves every inclusion and every distinction between retained columns. Thus $T(T-1)\le mk(k-1)$. See [ArrayCapProject](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayCapProject.lean).
2. Let $B$ count the tails still lying strictly below another retained column. A column with $w$ positive tests sees at most $1+(k-1)w$ objects there. For each of these $B$ columns, a second object must occur every time, improving the bound to $2+(k-2)w$. Summing gives
   $$kT^2+BT\le mk^2(k-1)+2kT.$$
   The displayed hypotheses now give $\ell B\le T$. See [ArrayCapNeighbors](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayCapNeighbors.lean) and [ArrayCapSurplus](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayCapSurplus.lean).
3. For each such column, mark it and all its supersets. These fit in any one of its positive tests, so at most $kB\le r$ objects are marked. Place the marked objects in different blocks and fill the remaining slots arbitrarily. See [ArrayCapSpread](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayCapSpread.lean) and [ArrayCapBlocks](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayCapBlocks.lean).
4. Use these blocks as the only added tests. Every missing direction gets a witness because larger columns outside the tails receive no new positives and comparable tails go in different blocks. At least one of the $r$ blocks misses both members of any pair. This supplies $00$ at no additional cost. See [ArrayCapSparse](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayCapSparse.lean).

For smaller $T$, `coarse` suffices as soon as $T+(u+2)u\le ru$. Group tails by the number of columns above them, including themselves, and split each group into tests of size at most $u$. This separates comparable columns. A blank test supplies $00$.

Run `python3 tight.py` from this directory. The [control](tight.py) checks all 49,550 eligible families on two through four objects. It also modifies a binary triple system to force a single internal inclusion. There are 175,272 old tests, 1,023 tails and cap four. Consecutive groups fail on the forced pair. The separated partition succeeds with exactly 256 new tests.

## An inverse problem with one less unit of capacity

Let $W=W(m,k)$ be the largest number of distinct, nonempty, pairwise intersecting columns on **at most** $m$ tests of cap $k$. The maximum exists by incidence counting. Put $u=k+1$. Suppose the two inequalities above hold with $T$ replaced by $W-u(u+2)$.

Then the worst minimum number of additional tests at cap $u$, over families with **exactly** $m$ tests, is

$$\left\lceil\frac{W(m,k)}{k+1}\right\rceil.$$

The upper bound holds for every family with at most $m$ tests. There is a single extremal family with exactly $m$ distinct tests and $W+1$ columns attaining this bound. The two budget conventions therefore agree under the stated hypotheses.

* **Upper bound.** Projection gives $T\le W$. If $T\le W-u(u+2)$, use `coarse`. Otherwise the finite incidence theorem applies. See [ArrayCapLargest](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayCapLargest.lean) and [ArrayCapInverse](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayCapInverse.lean).
* **Exact padding.** Start with a maximizing family at cap $k$. There are at least $\binom{W+1}{2}$ available rows of sizes one and two combined. If even that many rows were affordable, all pairs on $W+1$ points would give a larger feasible family. Thus there are enough distinct rows to pad to exactly $m$ while preserving the original columns' distinctions. See [ArrayCapPairs](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayCapPairs.lean) and [ArrayCapPadding](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayCapPadding.lean).
* **Lower bound.** The padded family has no universal column. Such a column would put the other $W-1$ columns strictly below it, violating the bound on nonmaximal columns from `Dense.few`. Place a new object in every test. Its column is distinct, and the capacity rises by exactly one unit in each row. Each original object now needs a positive test missing the new object. See [ArrayCapUniversal](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayCapUniversal.lean) and the theorem `worst` in [ArrayCapInverse](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayCapInverse.lean).

Distinctness matters at small sizes. On five points with cap four, an ordinary pair cover needs three rows while a cover distinguishing all points needs four. The [independent control](inverse.py) checks this exhaustively. At cap three it constructs the extremal families at $m=303810,304589,304590$ and checks every pair before accepting the respective costs $260,260,261$.

From `lean/mettapedia` run

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.ArrayCapInverse
lake env python3 -B ../../tools/witness-rigidity/replay.py ArrayCapTightAudit ArrayCapInverseAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/cap/inverse.py
~~~

## Capacity three at every budget

[ArrayCapThreshold](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayCapThreshold.lean) proves `all_three`. When $m\ge2$,

$$
\text{every eligible family of }m\text{ rows can be completed in at most }r\text{ more}
\quad\Longleftrightarrow\quad
r\ge2\quad\text{and}\quad m<\binom{3r+1}{2}.
$$

There are no eligible families with fewer than two rows. The worst cost is two through $m=20$, three for $21\le m\le44$, four for $45\le m\le77$, and continues to jump at triangular numbers.

There is also a test for a **particular** family and any $r\ge2$. The exact criterion is just $T\le3r$, with no density hypothesis. The key is finding $00$ when the partition has only two blocks.

* If a tail is below another tail, every positive test of the lower one already contains both, leaving no room in the projection for a third tail. The larger tail misses some old test, which therefore misses both.
* With four or more tails, any two have a common zero. Use the old test hitting two other tails. At most two tails fit in that test.
* With at most three incomparable tails, put them in one block and use a blank test. In the previous two cases distribute the tails, separating a nested pair if present. A pair with at most one tail misses one of the new blocks.

See [ArrayCapZero](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayCapZero.lean), [ArrayCapTwo](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayCapTwo.lean) and [ArrayCapThree](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayCapThree.lean). Every two tails occur together so $\binom{T}{2}\le m$. Conversely for $m\ge3$, take as many points as possible subject to $\binom{T}{2}\le m$, use all pairs, pad with distinct singletons and adjoin a universal column. This forces the incidence bound. A universal column also forces at least two additions, since $00$ and the missing directed pattern both require it to be absent. At $m=2$, use rows $\{a,b\},\{b\}$. See [ArrayCapMissing](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayCapMissing.lean).

The [independent search](threshold.py) computes actual extension costs by combining row masks. It covers every eligible family on up to four columns and all eligible families on five columns through six rows, then verifies 297 padded extremal families.

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.ArrayCapThreshold
lake env python3 -B ../../tools/witness-rigidity/replay.py ArrayCapThresholdAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/cap/threshold.py
~~~

## Fixed and uniform limits over all row counts

Let $P(m,u)$ be the worst minimum number of new rows for a family with exactly $m$ old rows at cap $u$. Put $P(m)=\sup_{u\ge1}P(m,u)$. A budget with no eligible family has cost zero.

For every fixed integer $k\ge2$,

$$
\frac{W(m,k)}{\sqrt m}\longrightarrow\sqrt{k(k-1)},\qquad
P(m,k+1)=\left\lceil\frac{W(m,k)}{k+1}\right\rceil
\quad\text{for all sufficiently large }m.
$$

Consequently,

$$
\lim_{m\to\infty}\frac{P(m,k+1)}{\sqrt m}=\frac{\sqrt{k(k-1)}}{k+1},
\qquad
\lim_{m\to\infty}\frac{P(m)}{\sqrt m}=1 .
$$

The second limit has a useful quantifier order. For any $c<1$, one can choose **one cap** such that for every sufficiently large integer $m$ there is an eligible family of exactly $m$ distinct tests at that cap forcing more than $c\sqrt m$ new tests. The [uniform upper bound](../anchor/README.md#the-sharp-uniform-extension-coefficient) allows the cap to vary arbitrarily with $m$.

1. For trial width $n=\lfloor c\sqrt m\rfloor$, pay for a minimum pair cover and for all $n$ singleton tests. By the [pair covering limit](../scale/README.md) the cost divided by $m$ tends to $c^2/(k(k-1))$. This gives the lower bound on $W$ for every positive $c<\sqrt{k(k-1)}$. The other direction uses only pair counting. See [ArrayCapCost](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayCapCost.lean), [ArrayCapTrial](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayCapTrial.lean) and [ArrayCapRate](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayCapRate.lean).
2. Subtracting $u(u+2)$ leaves the same leading coefficient, so both finite hypotheses hold eventually. See `eventual_inverse` in [ArrayCapEventual](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayCapEventual.lean).
3. [ArrayCapPrice](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayCapPrice.lean) defines the least budgets and bounds the rounding error. [ArrayCapFixed](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayCapFixed.lean) gives `price_rate` and the choice of a cap. [ArrayCapSharp](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayCapSharp.lean) combines them with [ArrayAnchorUpper](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayAnchorUpper.lean) in `sharp` and exhibits the uniform lower quantifiers in `witnesses`.

The [independent control](rates.py) generates 6,978 lines in small affine spaces and checks that every pair lies on exactly one line. It then tests the finite threshold and exact rational scaling errors at 561 higher dimensions and checks 498 choices of a fixed cap.

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.ArrayCapSharp
lake env python3 -B ../../tools/witness-rigidity/replay.py ArrayCapSharpAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/cap/rates.py
~~~
