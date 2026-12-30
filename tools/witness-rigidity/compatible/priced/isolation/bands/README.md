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
