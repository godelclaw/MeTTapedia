# Exact loss for simultaneous coverage after deleting one point

Let $g$ be a uniformly sampled member of a finite nonempty family of maps from $Y$ to $q\ge3$ labels. Assume only
$$
\Pr[g(x)=g(y)]\le 1/q \qquad (x\ne y).
$$
A list of $K$ subsets $S_j$ is fixed independently of the map. A point $d$ is bad if some $S_j$ containing $d$ fails to display **all** labels after $d$ is removed.

For any finite $U\subseteq Y$ the expected number of bad points in $U$ is at most
$$
K(q-1)^2.
$$
Thus $|U|>K(q-1)^2$ guarantees a map and a good deletion in $U$. At equality there are examples for every $K$ and $q\ge3$ where **every map fails at every point**, even though each pair of labels on distinct points is jointly uniform. For $q=2$ the [earlier bound](../README.md#simultaneous-affine-coverage-after-a-deletion) is $2K$, attained by $K$ disjoint pairs.

This improves the sufficient condition for the [affine formula templates](../README.md) to $K(q-1)^2<2^N$ for $q\ge3$. The equality example concerns the class of all families satisfying the collision assumption. Whether the affine family itself attains that threshold is a different question.

## Counting deletions

Write $t=q-1$ and consider one column with $s$ points. Let $c_a$ be the counts of each label, $V=\sum_a c_a^2$ and $B$ the number of bad deletions in the column. Counting ordered pairs gives
$$
q\,\mathbb E V \le s(s+t).
$$
If $s\le t^2$, just use $B\le s$. For $s\ge2q$ we claim
$$
sB+ts^2\le tqV.
$$

* If a label is absent, Cauchy–Schwarz gives $s^2\le tV$ and $B=s$.
* Otherwise, only the singleton labels can disappear. For each nonnegative integer $c$ we have $qs\,\mathbf 1_{c=1}\le t(qc-s)^2$. At $c=1$ this follows from $s-q\ge s/2$, $s\ge 2q$ and $t\ge2$. Summing gives the claim.

Taking expectations yields $\mathbb E B\le t^2$. The only remaining size is $q=3,s=5$. Here $B+8\le V$. An absent label forces $V\ge13$ by integrality. With all labels present use $\mathbf 1_{c=1}+4c\le c^2+4$ and sum. In fact $\mathbb E B\le11/3$ in this case. A union bound over columns finishes the proof. Counting all labels in a column together avoids charging one deletion multiple times.

## Equality

Partition $K t^2$ points into $K$ columns of size $t^2$. Independently within each column, randomly permute its points into a $t\times t$ array, then assign $t$ distinct random label names to the rows using a uniform permutation of all $q$ names. One label is always missing in each column. Two distinct positions in the same column have the same row with probability
$$
\frac{t-1}{t^2-1}=\frac1q .
$$
Symmetry under renaming makes each particular ordered label pair have probability $1/q^2$. Across columns the permutations are independent.

### Relation to prior results

[Alon, Dietzfelbinger, Miltersen, Petrank and Tardos, *Linear Hash Functions*](https://theory.stanford.edu/~trevisan/cs174/linearhash.pdf) discuss the quadratic obstruction to coverage for general universal families and prove a stronger $O_\epsilon(q\log q)$ coverage threshold for random linear maps over the binary field in Theorem 2. Here the exact constant concerns simultaneous deletion choices under a pair-collision hypothesis. The elementary quadratic argument does not exploit the additional structure of linear maps.

## Formal verification and controls

[LabelCollision](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/LabelCollision.lean) uses just the collision hypothesis. [LabelSingletons](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/LabelSingletons.lean), [LabelVariance](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/LabelVariance.lean) and [LabelAverage](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/LabelAverage.lean) prove the single-column bound. [LabelSavings](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/LabelSavings.lean) gives the count, the reserve and the affine corollary. [LabelShuffle](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/LabelShuffle.lean), [LabelSymmetry](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/LabelSymmetry.lean) and [LabelOptimal](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/LabelOptimal.lean) establish the exact pair law. [LabelResample](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/LabelResample.lean) and [LabelThreshold](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/LabelThreshold.lean) prove the product construction, the equality count and the strict threshold.

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.LabelThreshold
lake env python3 -B ../../tools/witness-rigidity/replay.py LabelThresholdAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/coverage/sharp.py
~~~

The independent control optimizes over mixtures of occupancy profiles with one mean collision constraint. After symmetrizing the points and label names, every profile is attainable and an optimum uses at most two profiles. The control checks 146,770 profiles for two through seven labels and sizes through eleven beyond the bound. It also checks 70 full pair histograms and 63,144 deletions in the equality examples.
