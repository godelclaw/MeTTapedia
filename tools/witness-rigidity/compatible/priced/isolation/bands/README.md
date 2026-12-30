# Separating comparable columns in a narrow weight range

The [extension problem](../upgrade/README.md) asks how many capped binary tests are needed to supply all missing observations. Among distinct intersecting columns the difficult pairs are proper inclusions. In a narrow range of weights those inclusions can be localized, with explicit control of the exceptions.

## The partition theorem

Let $G$ index a finite family $Z_i$ of subsets of a finite set of tests. Suppose each test lies in at most $u$ sets, $|G|\le bu$, and every set has size at least $4(gb)^4$. The integers $b,g,u$ are positive. One can discard at most $2|G|/g$ indices and partition the rest into groups of size at most $4u$ such that
$$
Z_i\subseteq Z_j,\quad |Z_j|-|Z_i|\le b
\quad\Longrightarrow\quad i,j\text{ belong to the same group}.
$$
Only retained indices are compared. Pairwise intersection and distinctness are unnecessary. If the sizes lie in a band of width $b$, every retained inclusion lies within one group. In particular one may reuse the same names for new tests in different groups, subject to a separate check on the total load of each test.

### Proof

Put $w=gb$ and $\ell=w^2$. Score a column by $s_i=|X\cap Z_i|$ for a uniformly chosen subset $X$ of tests. For fixed $i$ there are at most $2u$ indices $j$ with $|Z_i\setminus Z_j|<2\ell^2$. Each shares at least half the tests in $Z_i$, and the sum of intersection sizes is at most $u|Z_i|$.

For any other $j$, condition on all decisions outside $2\ell^2$ tests in $Z_i\setminus Z_j$. The remaining part of $s_i-s_j$ has binomial law. Its largest atom is at most $1/\ell$, by the elementary bound $(a+1)\binom{2a}a^2\le16^a$. Hence the chance of $|s_i-s_j|<w$ is at most $2w/\ell$. For fixed $i$ the expected number of these other indices close in score is at most $2wbu/\ell=2u/g$. Some $X$ therefore has at most $|G|/g$ indices for which this count exceeds $2u$. Discard them.

Divide the scores into consecutive blocks of width $w$. Choose the integer offset $a$ so that at most $|G|/g$ original scores have $(s_i+a)\bmod w<b$, by averaging over the $w$ offsets. Discard these boundary cases too. The group number is $\lfloor(s_i+a)/w\rfloor$. Containment with weight difference at most $b$ increases the score by at most $b$, and crossing a boundary would have put the higher score in the discarded strip. Finally any two scores in one block are less than $w$ apart, giving the group bound $2u+2u$.

### Verification

* [ArrayBandAtom](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayBandAtom.lean), [ArrayBandFiber](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayBandFiber.lean) and [ArrayBandInterval](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayBandInterval.lean) give exact counting bounds by fixing the part outside a difference of two sets.
* [ArrayBandAverage](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayBandAverage.lean), [ArrayBandNeighbors](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayBandNeighbors.lean) and [ArrayBandCollisions](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayBandCollisions.lean) control both exceptional sets.
* [ArrayBandBlocks](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayBandBlocks.lean), [ArrayBandSize](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayBandSize.lean) and [ArrayBandPartition](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayBandPartition.lean) give the deterministic conclusion `partition`.

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.ArrayBandPartition
lake env python3 -B ../../tools/witness-rigidity/replay.py ArrayBandPartitionAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/bands/clusters.py
~~~

[Declaration audit](../../../../ArrayBandPartitionAudit.lean) · [Counting control](clusters.py)

The control exhausts subsets on ten sites for 875 interval bounds. A second example with 108 nested columns in nine groups checks all 72 offsets and exhibits a comparable pair split by an unguarded boundary. Between 9 and 18 columns fall in the boundary strips.

## Balancing loads across groups

Suppose each group supplies a vector of $r$ test loads. Each entry is at most $k$. We can permute the tests separately in each group so that the range of their combined loads is at most $k$.

**Rule.** Pair the next vector in increasing order with the current totals in decreasing order. For any two positions, the difference between their new totals is the sum of two differences of opposite signs. Its absolute value is at most the larger of the two previous ranges. Thus the rule works inductively. In particular a total load plus $rk$ of at most $ru$ suffices for cap $u$ on every combined test.

This conclusion applies to repairs when every directed conflict between retained columns lies inside one group. Within the group a missing direction has a local witness. Reordering the tests preserves it, and all other groups omit both endpoints. A target outside the retained set is omitted by every combined test.

## One or two positive incidences

Take integers $2\le b\le u$, with $N\le b^2u$ objects in a band of $b^2$ consecutive column sizes. More precisely, let $N$ be the population before deleting exceptions. Require distinct intersecting columns, test loads at most $u$, and sizes at least $4(b\cdot b^2)^4$ throughout the band. With at most $2N/b$ exceptions, all missing directions with a retained tail can be repaired in at most
$$
\left\lceil\frac{2Nb^2}{b^2u+N}\right\rceil +20b
$$
tests of size at most $u$. This gives the leading cost $b^2\cdot 2f/(1+f)$ at filling fraction $f=N/(b^2u)$.

Apply the partition theorem with width $b^2$ and $g=b$. Let $n$ objects remain and put $s=\lceil 2nb^2/(b^2u+n)\rceil$. Pick the $s$ most frequent sizes. Their combined population $a$ satisfies $b^2a\ge sn$, so $2n-a\le su$.

Each group of at most $4u$ objects uses its own tests as follows.

1. For the selected sizes use a separate label per size, one incidence per object.
2. For the rest encode the size by two digits in base $b$, one incidence per digit from separate sets of tests.
3. Subdivide each label into tests with at most $k=\lfloor u/b\rfloor$ objects. Empty tests can be added to make the number of tests exactly $r=s+20b$.

The total row count in a group, multiplied by $k$, is at most $8u+(s+1+2b)k\le rk$. The extra label allows an empty class. The total load over all groups is at most $2n-a\le su$, and $rk\le20bu$. Thus the balancing rule applies. A column in an unselected class is separated by a digit test from every different size, including every selected size. Each selected size has dedicated tests.

### Verification of the load bound

* [ArrayBandOpposite](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayBandOpposite.lean), [ArrayBandBalance](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayBandBalance.lean) and [ArrayBandLocal](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayBandLocal.lean) prove `opposite`, `balance` and `glue`.
* [ArrayBandPure](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayBandPure.lean), [ArrayBandPad](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayBandPad.lean) and [ArrayBandDigits](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayBandDigits.lean) track both total incidences and worst test size.
* [ArrayBandMixed](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayBandMixed.lean) and [ArrayBandCapacity](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayBandCapacity.lean) give criteria for a prescribed set of selected labels.
* [ArrayBandFrequent](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayBandFrequent.lean), [ArrayBandPrice](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayBandPrice.lean), [ArrayBandPacked](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayBandPacked.lean) and [ArrayBandWindow](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayBandWindow.lean) prove the threshold and the finite theorem `band`.

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.ArrayBandWindow
lake env python3 -B ../../tools/witness-rigidity/replay.py ArrayBandWindowAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/bands/balance.py
~~~

[Declaration audit](../../../../ArrayBandWindowAudit.lean) · [Independent test](balance.py)

The test checks 5,160 numerical budgets and constructs four local allocation examples. With 30,000 objects, $b=30$ and cap 60, aligning the largest loads gives a peak of 250. Reverse sorting gives a peak of 31. In that case the test checks 7,162,110 directed pairs of differently labeled objects within groups.

## A uniform coefficient below 1.1

Let $m$ be the number of original tests, each positive on at most $u>0$ of $n\ge2$ objects. Suppose the columns are distinct, nonempty and pairwise intersecting. For each $\varepsilon>0$, all sufficiently large $m$ admit an extension to all four binary patterns on each pair by adding at most
$$
(C+\varepsilon)\sqrt m,\qquad
C=2\sqrt{1/4+A}=1.0996085664\ldots,\qquad A=(8\sqrt2-11)/6
$$
tests of size at most $u$. The threshold depends only on $\varepsilon$. The [chain examples](../upgrade/README.md) require a coefficient of at least 1.

**Finite form.** For integers $b\ge21$, $t>0$, $m\le t^3$, the number of extra tests is at most
$$
(C+46/b)\sqrt m+8b^{12}+2b^2+b+2+6t.
$$
For $u\ge b$ and $q=n/u\ge4b^{12}$ the additive part reduces to $2b^2+1+6t$. These bounds have large thresholds. They give the uniform asymptotic statement by fixing a sufficiently large $b$ and then taking $t=\lceil m^{1/3}\rceil$.

### How the weights pay for the repairs

Write $d$ for the least column weight. Its tests see all $n$ objects, so $q\le d$. Write $w_i$ for each weight. Then $\sum_i(w_i-d)\le mu-nd$ and $q^2\le m$.

Assume $u\ge b$ and $q\ge4b^{12}$. Choose $\rho>0$. Divide the weights into bands of $b^2$ consecutive integers starting at $d+j b^2$, $j\ge0$. Use a budget of $1+4/b+\rho(w_i-d)$ per object, measured in units of $1/u$ tests. For $\rho j b^2>1$ this pays two units outright. In each remaining band first take as many full tests as possible at each weight. Equal weights have no missing direction between them. The residual population $N$ is at most $b^2u$.

Set $x=\rho j b^2$, $z=b^2u$ and $F(x)=(\sqrt2-\sqrt{1+x})^2$. The unrounded price above, in the same units, obeys
$$
\frac{2Nz}{N+z}\le(1+x)N+F(x)z.
$$
Multiplying the gap by $N+z$ gives the square $(\sqrt{1+x}(N+z)-\sqrt2 z)^2$. The $4/b$ per object pays two units for each exception. Thus the remaining cost per band is at most $F(x)b^2+20b+1$ tests. Pool all deferred objects and apply the [two-digit construction](../upgrade/README.md) once, paying at most $6t$ additional tests. One empty test suffices to supply every missing zero pair.

To sum these bounds put $\Delta=\rho b^2$ and $\ell=\lfloor1/\Delta\rfloor$. With $z=\sqrt{1+x}$ define $P(x)=2z^2+z^4/2-4\sqrt2 z^3/3$. A polynomial factorization gives $(y-x)F(y)\le P(y)-P(x)$ for $0\le x\le y\le1$. Consequently
$$
\Delta\sum_{j=0}^{\ell} F(j\Delta)\le P(1)-P(0)+\Delta=A+\Delta.
$$
The total test count above the original $m$ is bounded by
$$
(1+4/b)q+\rho(m-q^2)+(A+21/b)/\rho+2b^2+6t+1.
$$
Take $\rho=\sqrt{1/4+A}/\sqrt m$ and apply $\rho q-(\rho q)^2\le1/4$. For small $u$ use the bound $q+u+2$ from grouping by the number of supersets. For small $q$ apply the two-digit construction directly.

### Checking the coefficient

* [ArrayBandFull](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayBandFull.lean), [ArrayBandResidue](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayBandResidue.lean), [ArrayBandPenalty](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayBandPenalty.lean) and [ArrayBandDeferred](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayBandDeferred.lean) handle full tests, rounding and the common pool.
* [ArrayBandCharge](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayBandCharge.lean) and [ArrayBandAggregate](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayBandAggregate.lean) add the costs on disjoint bands. [ArrayBandPrimitive](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayBandPrimitive.lean), [ArrayBandSum](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayBandSum.lean) and [ArrayBandTotal](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayBandTotal.lean) bound the sum by telescoping.
* [ArrayBandColumn](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayBandColumn.lean), [ArrayBandEstimate](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayBandEstimate.lean), [ArrayBandOptimize](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayBandOptimize.lean) and [ArrayBandRoot](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayBandRoot.lean) give `scale_estimate`. [ArrayBandEdges](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayBandEdges.lean), [ArrayBandFinite](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayBandFinite.lean) and [ArrayBandUniform](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayBandUniform.lean) give `finite` and `uniform` for all caps.

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.ArrayBandUniform
lake env python3 -B ../../tools/witness-rigidity/replay.py ArrayBandUniformAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/bands/envelope.py
~~~

[Declaration audit](../../../../ArrayBandUniformAudit.lean) · [Numerical control](envelope.py)

The control tests 12,844 rounded prices, 1,200 integration grids and a grid of 10,001 possible values of $q/\sqrt m$. The maximum of the unrounded estimate at the chosen scale occurs near $0.9094$. This checks the optimization of the estimate. Whether any instance attains that cost is a separate question.
