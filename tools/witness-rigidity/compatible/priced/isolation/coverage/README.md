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

## A two-stage distribution with logarithmic overhead

The quadratic threshold above is a worst case over the choice of family. A small description of a **specific** family can do much better. Let $q=2^t$, $t\ge1$ and let $h$ be the least power of two at least $2t$. Take an affine partition $P$ of the Boolean cube into $h$ named cells, allowing empty cells. Independently sample an affine $q$-label map $g_i$ for each cell. Use
$$
g(y)=g_{P(y)}(y).
$$

For any single fixed column of any size, the expected number of bad deletions is at most
$$
8h+4h(q-1)+1 \le 24tq .
$$
For $K$ columns, $2^N>24Ktq$ suffices for one table and one good deletion in the $N$-cube. One can also sum the minimum of each column's size and the per-column cost. The affine coefficients of the complete table on $N$ bits take $(N+1)(\log_2 h+ht)$ bits. The probability bound is over the initial sampling of that table.

The proof also works with any partition family satisfying the collision bound with $h$ labels. The secondary maps need only the single-label first moment and the same-label pair bound of [LabelMoments](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/LabelMoments.lean), with independent choices across the cells.

### Proof

First fix a set of $s$ points, before addressing deletions. A cell is heavy if it contains at least $s/(2h)$ points. Let $N_i$ be the cell counts. The pair collision bound implies
$$
\mathbb E\sum_i(N_i-s/h)^2\le s .
$$
For $s>0$ the chance that fewer than $t$ cells are heavy is at most $8h/s$, since then at least $h/2$ cells have squared deviation at least $(s/(2h))^2$.

Assume $s\ge4h(q-1)$. Given a partition with at least $t$ heavy cells, each heavy cell misses a prescribed label with probability at most $2h(q-1)/s\le1/2$ by the single-label moment bound. Since the choices are independent, the probability of missing some label is at most
$$
q\left(\frac{2h(q-1)}s\right)^t\le\frac{4h(q-1)}s .
$$
Add the exceptional partition probability. At smaller sizes the trivial probability bound one suffices. Thus $s$ times the probability of missing a label is bounded by $8h+4h(q-1)$ for every size.

For a column of size $s+1$, apply this estimate separately to every remainder of size $s$. The extra factor from $s+1$ costs at most one by the trivial probability bound. This step requires no independence between deletions.

Sharing the same secondary map in all cells would erase the improvement under these hypotheses. Use the uniformly shuffled square array above for the secondary family. Regardless of the partition, the shared map misses a name on every input. For $q=4096$, the independent bound is 524,417 and the shared example loses all 16,769,025 points. These are mathematical bounds for the stated families. No speedup or optimal constant for affine maps is implied.

### Replay

[LabelPartition](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/LabelPartition.lean) and [LabelHeavy](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/LabelHeavy.lean) bound the number of small cells. [LabelAmplify](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/LabelAmplify.lean) proves the independent product estimate, [LabelSpread](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/LabelSpread.lean) and [LabelSplit](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/LabelSplit.lean) combine the estimates and handle the extra deletion factor, [LabelBudget](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/LabelBudget.lean) aggregates the loss over columns and [LabelLookup](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/LabelLookup.lean) instantiates the construction with two affine stages.

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.LabelLookup
lake env python3 -B ../../tools/witness-rigidity/replay.py LabelLookupAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/coverage/lookup.py
~~~

The control evaluates all 4,096 two-stage binary tables on three bits, obtaining 128 distinct functions. It compares 8,192 direct and factored absence counts, and recovers 1,111,168 bad deletions by two independent enumerations over all subsets and all tables.

## Leading coefficient for decoding incidence tables

The [shorter dimension result](../advice/README.md#a-shorter-witness-dimension) has a complementary limit. Fix an integer $d\ge2$ and let $B$ be the description length in bits, $N$ the witness arity and $v$ a lower bound for the vertex count. Assume
$$
B\ge v,\qquad B\ge32(N+2),\qquad 2^N\le v^{d+1}.
$$
For **any** satisfiability relation with at most $2^B$ possible input words, there is a valid list of at most $B^d$ filters with the following property.

No exact decoder of every successful index exists for any common-witness incidence template on a rich bipartite graph with at least $v$ vertices. The same list defeats all the choices of graph, common witness, labeling function and representing table. Here rich means $10^9 n\le10^7 M+n$ for $n$ vertices and $M$ directed arcs, as in the [graph construction](../percent/README.md). In particular $M\ge98n$.

This pins down the leading coefficient $d+1$ of $\log_2 v$ for the universal exact-decoding argument in this model, with the upper construction paying an additional $O_d(\log\log v)$ witness bits. The conclusion concerns decoding. A successful answer shared across two opposite inputs precludes decoding from that index, but gives no general fast selector.

### Proof

A representation uses a common witness $u$ and a labeling $g$. Every label names a nonempty conjunction of vertex bits, or is unused. Some conjunction holds exactly when the selected vertices contain an edge. On independent inputs only $u$ satisfies. Otherwise $u$ and every witness carrying a true label satisfy.

Every enabled label must require both endpoints of some edge. To see this, turn on exactly the bits required by its conjunction. Thus a label enabled by the word selecting just two adjacent vertices can only be shared by the same unordered edge. On a column containing $u$, a second witness is necessary for every such edge word, since otherwise the column succeeds both there and on the empty independent set. Each of these extra witnesses can account for at most two directed arcs. Therefore each column containing $u$ must have size at least $1+M/2$.

Now cover the witness space by $\lfloor B^d/2\rfloor$ columns of size at most $49v$. A partition into blocks of that size suffices, allowing empty columns. Every choice of $u$ lies in a column too small for decoding. Append the [universal isolation list](../README.md) of $(N+2)8(B+1)$ columns to ensure validity. The inequalities above ensure both the space for the partition and the list budget. When $N=a+b$, one may instead use all $2^a$ restrictions fixing the same $a$ coordinates if $2^{b+1}\le M$. The resulting list, including its validity extension, is affine.

### Replay

[IsolationEdges](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/IsolationEdges.lean) and [IsolationBlocks](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/IsolationBlocks.lean) prove the necessary size and the graph specialization. [IsolationPartition](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/IsolationPartition.lean) supplies the arbitrary and affine partitions. [IsolationBarrier](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/IsolationBarrier.lean) proves that appending a valid list preserves the obstruction. [IsolationSlope](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/IsolationSlope.lean) accounts for all columns.

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.IsolationSlope
lake env python3 -B ../../tools/witness-rigidity/replay.py IsolationSlopeAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/coverage/edges.py
~~~

The control checks 3,888 templates for a two-edge path with three potentially redundant terms. The two-point partition forces a collision for every template. Among all three-point columns, 3,888 template and column pairs attain the required size and separate the two decisions. The arithmetic control checks 2,560 budget choices.
