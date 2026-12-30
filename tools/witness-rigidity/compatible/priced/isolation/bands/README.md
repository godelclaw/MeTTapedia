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
