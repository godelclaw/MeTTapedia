# From distinct columns to all four pair patterns

Consider $m$ tests on $n\ge2$ objects. Each test can answer yes on at most $u$ objects. Assume $u\ge2$, distinct columns, and for every pair at least one test answering yes on both. Can we recover both directions of separation and the joint negative answer, keeping all the original tests?

**Yes.** If $m\le t^2$, at most $4t$ more tests suffice, under the same cap. In particular take $t=\lceil\sqrt m\rceil$. Counting a test once even if it is repeated can only help.

## The exact obstruction

Let $C_i$ be the set of tests answering yes on $i$. We already have $11$. A blank test supplies $00$. The only missing ordered observations $10$ are the pairs $i\ne j$ with $C_i\subseteq C_j$. New tests must hit each of those directed pairs by containing $i$ and omitting $j$. This criterion is necessary and sufficient for all directed separations. In particular each distinct tail of such a pair must occur in a new test.

If the tails lie in $S$, assign labels to $S$ that differ across every missing pair internal to $S$. With at most $t^d$ labels and $d\ge1$, write the labels in $d$ digits from an alphabet of size $t$. For each digit position and value partition the objects in the corresponding bucket into tests of size at most $u$. This also handles targets outside $S$. The number $r$ of new tests satisfies
$$
ru\le d\bigl(|S|+t(u-1)\bigr).
$$
The argument only uses a proper coloring of the conflicts. A code identifying every object may be more expensive.

Use all objects for $S$. Every column is nonempty, and strict inclusion increases its size. So $|C_i|-1$ takes only $m$ values and two digits suffice. Counting ordered pairs including the diagonal gives $n^2\le m u^2$. Therefore $n\le tu$ and $r<4t$, leaving room for the blank. The blank matters even at large $n/u$. All triples containing one fixed object give distinct intersecting columns when $n\ge4$, yet no test omits that object.

## Comparing the optima

Write $W$ for the least size with distinct intersecting columns and $M$ for the least size with all four patterns. The extension gives
$$
W\le M\le W+4\lceil\sqrt W\rceil .
$$
For $q=n/u\ge1$, $W\ge q^2$. Taking $t=\lceil W/q\rceil$ gives $M\le(1+8/q)W$. Consequently the [uniform law](../scale/README.md#a-single-law-over-the-entire-range) applies verbatim to $W$. Write $z=u/(u-1)$ and $a=\log n/(q\log q)$. As $q\to\infty$,
$$
W\sim M\sim q^2\frac{z+\sqrt{z^2+4a^2}}2 .
$$
The extension bound applies to each input family. An obstruction to extending a particular family need not force a gap between the optima.

## Verification

* [ArrayUpgradePieces](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayUpgradePieces.lean), [ArrayUpgradeLabels](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayUpgradeLabels.lean) and [ArrayUpgradeDigits](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayUpgradeDigits.lean) prove the general price of a digit code.
* [ArrayUpgradeDeficit](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayUpgradeDeficit.lean) proves `repairs_iff`, `repairs_of_code` and `Repairs.obligatory`.
* [ArrayUpgradeRecognition](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayUpgradeRecognition.lean) and [ArrayUpgradeExtension](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayUpgradeExtension.lean) prove `Recognizes.extend`.
* [ArrayUpgradeMinimum](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayUpgradeMinimum.lean), [ArrayUpgradeRelative](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayUpgradeRelative.lean) and [ArrayUpgradeUniform](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayUpgradeUniform.lean) prove `finite_gap`, `relative` and `weak_uniform`.

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.ArrayUpgradeUniform
lake env python3 -B ../../tools/witness-rigidity/replay.py ArrayUpgradeUniformAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/upgrade/recover.py
~~~

[Declaration audit](../../../../ArrayUpgradeUniformAudit.lean) · [Exhaustive control](recover.py)

The control tests every row family on two through four objects at each cap from two to the number of objects. For $n=4,u=3$ there are 17,344 distinct intersecting families, 3,776 of which miss at least one directed separation. The optima are $W=3$ and $M=5$.

## A family with exact square-root extension cost

Let $p\ge3$ be the size of a finite field and $1\le h<p$. Use $p^2$ groups, one per affine point $(x,y)$, each with $h+1$ objects numbered from $0$ to $h$. Set $u=p(h+1)$.

* Every nonvertical line gives a test containing all objects in all its groups.
* For every vertical line and every threshold $0\le j\le h$, take all objects numbered at least $j$ in its groups.

The number $m$ of tests lies between $p^2$ and $p^2+p(h+1)$. Two points lie on a common line, and the horizontal and vertical lines through a point identify it. Hence two columns satisfy $C_i\subseteq C_j$ exactly when they have the same point and the first number is at most the second. Every pair misses a common vertical line.

**Exact threshold.** An extension by at most $r$ rows exists if and only if $r(h+1)\ge ph$. Every object except the last in each group requires a new positive incidence. This costs $p^2h$ incidences. In the other direction enumerate exactly those objects consecutively group by group, assigning them to rows cyclically modulo $r$. Since $r\ge h$, each group uses distinct rows. The capacity inequality ensures every row fits, including the last partial round.

For every $0\le c<1$ there are arbitrarily large examples needing more than $c\sqrt m$ new tests. Choose $h$ with $c(h+2)<h$ and then arbitrarily large primes $p\ge(h+1)^2$. Now $\sqrt m\le p+h+1$, so $c\sqrt m<ph/(h+1)$. This proves the square-root order for worst-case extensions. The coefficient one here is a lower bound on any universal coefficient.

### Verification of the obstruction

* [ArrayUpgradeChains](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayUpgradeChains.lean), [ArrayUpgradeContainment](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayUpgradeContainment.lean) and [ArrayUpgradeNecessary](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayUpgradeNecessary.lean) prove the incidence bound, the exact conflict relation and the mandatory cost.
* [ArrayUpgradeRotation](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayUpgradeRotation.lean) and [ArrayUpgradeSufficient](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayUpgradeSufficient.lean) prove the matching schedule and its coverage.
* [ArrayUpgradeExact](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayUpgradeExact.lean) and [ArrayUpgradeObstruction](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayUpgradeObstruction.lean) prove `chain_iff` and `obstruction`.

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.ArrayUpgradeObstruction
lake env python3 -B ../../tools/witness-rigidity/replay.py ArrayUpgradeObstructionAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/upgrade/rotate.py
~~~

[Declaration audit](../../../../ArrayUpgradeObstructionAudit.lean) · [Rotation control](rotate.py)

The control checks 3,876,332 pairs before and after extending the systems of orders 3, 5, 7 and 11 for every eligible chain length. It finds 29,900 directed conflicts and uses 144 extra tests in total.

## A smaller coefficient by pooling remainders

The following finite bound improves the two-digit extension for large $m$. Whenever $2m\le b^2$ and $m\le t^3$ with $t>0$, one can extend by at most
$$
b+1+6t
$$
rows. In particular every $\varepsilon>0$ permits the upper bound $(\sqrt2+\varepsilon)\sqrt m$ for all sufficiently large $m$, uniformly over the cap and the number of columns.

**Where the saving comes from.** Let $d=\lceil n/u\rceil$. For each column the union of the tests containing it covers every object, so $|C_i|\ge d$. Write $j_i=|C_i|-d$ and let $a_j$ count columns with $j_i=j$. A single test containing only columns of equal weight repairs all their outgoing conflicts. Form full rows of size $u$ from each level. If a remainder exceeds half the cap give it its own test. Pool the other remainders in $S$.

With $D$ dedicated tests, $e_j=\min(\lfloor u/2\rfloor,a_j)$ and $E=\sum_j e_j$, this gives $Du+2|S|\le n+E$. The rounding cost is controlled by how many original incidences were available above the minimum. In fact
$$
2E^2 \le u\sum_j(2j+1)e_j
\le u\sum_i(2j_i+1)\le 2mu^2-2n^2+nu.
$$
For the first inequality expand the square by largest index and use $2e_i\le u$ on the earlier entries and the diagonal. The last inequality uses $\sum_i|C_i|\le mu$ and $du\ge n$. Thus $(n+E)^2\le2mu^2+nu$, giving $n+E\le(b+1)u$.

**Paying for the pool.** Use two base-$t$ digits on the columns of weight at most $t^2$ and three on heavier ones. Each class gets separate rows. At most $tu$ columns are heavy, since the total weight is at most $t^3u$. With the earlier rounding estimate, $r$ rows for the pool cost $ru\le2|S|+tu+5t(u-1)<2|S|+6tu$. Each dedicated row omits every higher-weight target, and each set of digit tests omits all targets outside its own group. We may therefore combine the three families and add one blank.

### Verification of the improved coefficient

* [ArrayUpgradeRemainder](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayUpgradeRemainder.lean), [ArrayUpgradeMoment](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayUpgradeMoment.lean) and [ArrayUpgradePooling](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayUpgradePooling.lean) give the choice at each level, `capped_moment` and `pool`.
* [ArrayUpgradeCombine](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayUpgradeCombine.lean) and [ArrayUpgradeTwoDigits](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayUpgradeTwoDigits.lean) give the cost of combining partial repairs.
* [ArrayUpgradeExcess](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayUpgradeExcess.lean) and [ArrayUpgradeAllowance](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayUpgradeAllowance.lean) prove the incidence budget.
* [ArrayUpgradeRounding](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayUpgradeRounding.lean) and [ArrayUpgradeCoefficient](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayUpgradeCoefficient.lean) give `finite_extension` and `coefficient`.

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.ArrayUpgradeCoefficient
lake env python3 -B ../../tools/witness-rigidity/replay.py ArrayUpgradeCoefficientAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/upgrade/histogram.py
~~~

[Declaration audit](../../../../ArrayUpgradeCoefficientAudit.lean) · [Histogram control](histogram.py)

The control exhausts 511,737 four-level histograms and tests the actual construction on systems up to 31 columns. The examples include 4,425 missing directions and put 540 heavy columns through the three-digit case.
