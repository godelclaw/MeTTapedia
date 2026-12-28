# Priced representatives and memory for coordinate observations

Take all words of length $a$ over a finite alphabet of size $q\ge1$. A continuation chooses a set $S$ from a prescribed family $H$ and fixes the coordinates outside $S$. The words it accepts form a face. Different continuations may leave very different subsets free. Fix a reference word $b$. Write

$$
B_b=\{y:\exists S\in H,\ y|_S=b|_S\},\qquad B=|B_b|.
$$

The same number answers two questions. It is the largest representative width attained by a fixed linearly ordered price per word. It is also the number of group elements needed for lossless information about all observable marginal sums, for any nontrivial finite abelian group. The memory assertion counts attainable states. There is no assumption of linear storage.

### A square

Take the four binary pairs. A continuation can inspect either bit. The reference word $00$ gives $B_b=\{00,01,10\}$. With a constant price, at most two words in any submenu are needed to preserve all answers. Any three corners contain an opposite pair, which already covers both values on both coordinates. Two opposite corners themselves require two representatives.

Now price each word by its distance from $00$. The full menu needs $00$ for a zero bit at budget zero. It needs $01$ and $10$ for the two possible one bits at budget one. Thus three representatives are necessary. For group-valued weights on the square, the total and the two sums on a one bit determine all one-coordinate sums. Every triple of values occurs. In particular, storing the observable parity data needs exactly three bits.

## Why these counts agree

Call a set of fixed coordinates observable if it is disjoint from some $S\in H$. For each $y\in B_b$ store the sum of weights on words agreeing with $y$ at every position where $y$ differs from $b$. This is an observable marginal. Conversely, every observable marginal specifying only nonreference symbols is already one of these entries. To recover a marginal specifying a reference symbol, erase that coordinate and subtract the sum for its other values. Induction on the number of specified reference symbols recovers the full family.

Suppose a set of words is [private at the given prices](../../README.md). Each word has a continuation accepting it but no other word of that set at a weakly lower price. Then its weights can be recovered uniquely. For two distinct tables choose a highest priced word where they differ. Every other accepted word in that continuation has strictly higher price, so the two marginal sums differ. Using weights modulo two shows that a private set has at most $B$ members. This works over any finite alphabet and every linearly ordered price assignment independent of the continuation.

The Hamming distance from $b$ attains the bound. On every face, setting all free positions to their reference symbols gives the unique cheapest word. These cheapest words are precisely $B_b$. Every representative family for the full menu must contain them and they suffice. This proves the stronger inclusion statement and shows that $B$ is independent of the reference word. Grouping by distance also gives

$$
W\le B\le(a+1)W
$$

for the unpriced width $W$. Every distance layer of $B_b$ is private even at constant price.

For weights in a finite abelian group $R$, the summary on tables supported on $B_b$ is an injection from $R^{B_b}$ to itself. It is therefore onto. Arbitrary full tables need exactly $|R|^B$ states to preserve all observable marginal sums. Two tables have the same summary precisely when all their observable marginals agree after **every common additive update**. Zero is an allowed update. The result uses cancellation and allows every group-valued table. Restrictions such as nonnegative counts with a fixed total or histories that change the family of allowed observations require separate arguments.

### Relation to earlier work

The coordinate description is the baseline parametrization familiar from hierarchical contingency tables. See [Massam, Liu and Dobra](https://arxiv.org/abs/0711.1609). In ordinary real vector spaces the count including the total is the dimension of the marginal row space. For binary words and all free sets of a fixed size, the private families at constant price are exactly private vertices of irredundant subcubes. [Ellis](https://arxiv.org/abs/1003.2960) treats sharper bounds for that extremal question. The statements here relate the ordered-price optimum for arbitrary allowed directions to the full-menu cover and to exact finite-group memory. The factor $a+1$ does not determine the exact unpriced extremum.

### Proof map and verification

[PrivateMarginal](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PrivateMarginal.lean) and [PrivateBasis](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PrivateBasis.lean) prove recovery for weights in an additive commutative group.
[PrivateWidth](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PrivateWidth.lean) proves the ordered upper bound and equality.
[PrivateCover](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PrivateCover.lean) proves the inclusion characterization, the minimum for a single full menu and the comparison with constant prices.
[PrivateMemory](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PrivateMemory.lean) proves the exact storage result and the additive update law.

Run from the Lean project.

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.PrivateMemory
lake env python3 -B ../../tools/witness-rigidity/replay.py PrivateMemoryAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/faces/memory.py
~~~

The control checks 294 choices of directions and 77,844 weight tables. It computes the largest triangular pattern by adding a word whenever it has a continuation missing all earlier words. It separately checks unpriced privacy, unique cheapest points and complete marginal signatures over cyclic groups of order two and four.

## How many filters can obstruct decoding?

Let $N=q^a$. A column **exposes** a word on a face when the word is its only member on that face. Call a list exhaustive when every word is exposed on some allowed face by some column. Assume $H$ is nonempty and let $T$ be the fewest columns in an exhaustive list. Write $l=\lceil\log_2 N\rceil$.

$$
\frac{N}{B}\le\frac{N}{W}\le T
\le (l+1)\left\lceil\frac{N}{W}\right\rceil
\le (a+1)(l+1)\left\lceil\frac{N}{B}\right\rceil .
$$

Indeed $T$ is the minimum number of unpriced private families needed to cover the cube. The exposed words of any column form such a family. Conversely every such family works as a column, including after any fixed injective recoding. If the columns overlap, assigning each point to just one of them preserves privacy.

For the upper bound translate a largest private family by coordinate permutations. Number the symbols cyclically and use $z\mapsto -c-z$ in each position. Every word belongs to exactly $W$ translates counting shifts with multiplicity. For $mW\ge N$ a block of $m$ independent uniform shifts misses a specified word with probability at most one half, since $2(N-W)^m\le N^m$. There are at most $2^l$ words, so some $l+1$ blocks suffice. This is the usual probabilistic covering argument. [PrivateChoice](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PrivateChoice.lean) gives an integer proof.
[PrivateColor](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PrivateColor.lean) and [PrivateTranslate](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PrivateTranslate.lean) prove the equivalence and inequalities.

An alternative upper bound uses a collection of centers $b$ with the sets $B_b$ covering the cube. Use one column for each exact distance from each center. A word agreeing with the center on all free positions is the unique nearest point of that face. In particular, if all $t$-element free sets are available, $t\ge1$ and $(t-1)q<a$, constant centers suffice by pigeonhole. This gives $q(a+1)$ columns in [PrivateLayer](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PrivateLayer.lean).

### Applying the criterion to graph inputs

For the [graph construction](../gap/README.md), take $H$ to consist of the directed conflict sets of all vertex selections with more than $g$ conflicts. The ratio $B/N$ has a direct probability interpretation. Mark each arc independently with probability $1/q$. What is the chance that the marked arcs contain **all** arcs of some vertex-induced subgraph with more than $g$ arcs? That probability is exactly $B/N$, since a uniform word matches the reference independently on the marked positions.

Exhaustion is equivalent to failure of the graph decoder for every possible designated labeling. In particular $KB<N$ guarantees a suitable labeling against any given $K$ columns. A polynomial reciprocal probability gives a polynomial obstruction list when $a$ and $l$ are polynomial. One can append any valid list to the obstruction list to ensure coverage on all satisfiable inputs without restoring the decoder. This distinguishes failure of this particular transfer from the complexity of finding a successful index.

[PrivateDirections](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PrivateDirections.lean) gives the finite bounds. [PrivateGraph](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PrivateGraph.lean) transfers the positive criterion to the state lower bound and proves the append law for negative instances.

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.PrivateGraph
lake env python3 -B ../../tools/witness-rigidity/replay.py PrivateGraphAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/faces/cover.py
~~~

The control checks 294 families of directions by enumerating every filter and comparing the resulting minimum cover with a direct partition computation. It also checks 9,671 word and threshold combinations for layers. All finite cover numbers in this small sample equal the rounded lower bound. This observation alone does not establish a general equality.

## A strict gap on six bits

Allow a continuation to specify a single bit of a six-bit word. How many columns are necessary to expose all 64 words? Here $W=6$ and $B=7$. The rounded width lower bound is $\lceil64/6\rceil=11$. The exact answer is **12**.

In a private class, every word has a coordinate on which it is the only member with its value. When there are at least three words, no two of them can use the same coordinate, since a third word would share one of those two values. So a class contains at most six words. A full class must be exactly the six one-bit changes of a common center. Take the majority symbol at each coordinate for the center. Conversely every such star is private.

A cover can be trimmed to a partition. Two disjoint stars of centers with equal parity have center distance at least four. Indeed the distance is even, and centers at distance two have a common neighbor. For $s$ centers of one parity, summing distances over ordered pairs gives at least $4s(s-1)$. Each coordinate contributes at most $s^2/2$, so $4s(s-1)\le3s^2$. This is the [Plotkin bound](https://math.ntnu.edu.tw/~li/note/Code.pdf#page=24) in length six. There can be at most four full classes of each parity. Eleven classes therefore cover at most $8\cdot6+3\cdot5=63$ words after trimming.

For equality, identify words with integers from 0 to 63 using the least significant bit as coordinate zero. Take the stars at $0,1,60,61,51,50,15,14$ and the four classes

$$
\{20,23,25,37\},\quad \{21,22,24,36\},\quad
\{26,38,40,43\},\quad \{27,39,41,42\}.
$$

[PrivateStar](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PrivateStar.lean) proves the shape theorem.
[PrivateDistance](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PrivateDistance.lean) and [PrivatePacking](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PrivatePacking.lean) prove the packing bound.
[PrivateTwelve](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PrivateTwelve.lean) applies it to arbitrary overlapping columns.
[PrivateSquare](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PrivateSquare.lean) checks the partition and proves the exact answer for every injective recoding.

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.PrivateSquare
lake env python3 -B ../../tools/witness-rigidity/replay.py PrivateSquareAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/faces/six.py
~~~

The control independently searches for a largest family of disjoint stars in each parity and completes a partition by searching for four-element private classes.

## The alphabet size on a bipartite graph

There is a useful scale for this particular graph decoder. Put $g=\lfloor n/E\rfloor$ with $E=8D^2+10000$ from the [gap theorem](../gap/README.md). Let $M$ count directed arcs, so there are $M/2$ edges. Each direction carries one symbol from an alphabet of size $q$. The following two statements hold on the **same graphs**.

* If $q^2\ge800E$, every list of at most $2^{\lfloor g/2\rfloor}$ filters admits a designated labeling for which all successful indices decode the promise. In particular the [3-CNF lower bound](../cnf/README.md) holds with $r=\lceil\lceil\log_2(800E)\rceil/2\rceil$ bits per arc and at most $(3200E)^{100}$ local patterns. It applies to polynomial list sizes, full or projected observations and the vertex-based reread budget.
* If $40401q^2\le99E$, a single list of $q^2(M+1)$ columns defeats this decoding for every designated labeling, under any fixed injective code. Append valid columns as needed. This is a restriction on the proof by decoding an arbitrary successful index. It supplies no selector algorithm.

The constants on the two sides differ. The dependence on $q$ is quadratic because a conflict always releases both directions together.

### Upper bound on the number of exposed points

Set $t=\lfloor g/2\rfloor+1$. Every set of more than $g$ released arcs contains both orientations of some $t$ edges. For any one such choice the reference event requires $2t$ independent matches. Its size divided by the cube size is $q^{-2t}$. A union bound gives

$$
\frac{B}{N}\le \binom{M/2}{t} q^{-2t}
\le (400E/q^2)^t .
$$

Indeed $M/2\le50n<100Et$. The same subset weighting as in the directed argument applies. The face criterion now gives $KB<N$.

### Obstruction in the other direction

The host comes with a partition of the directed arcs into 40,401 induced matching classes and has $M\ge99.98n$. Label each directed arc by its class and the **pair** of symbols on its edge, ordered by side. There are at most $40401q^2$ such labels. Under the small-alphabet hypothesis, more than $g$ arcs have a common label. Activate exactly their endpoints. Inducedness guarantees there are no other released edges. The designated word on these free coordinates agrees with the reference that assigns that pair to every edge in side order. The exact distance layer at this reference isolates the word. Preselect all $q^2$ such references and all $M+1$ distances to get the claimed simultaneous obstruction.

[PrivateEvent](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PrivateEvent.lean), [PrivatePairs](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PrivatePairs.lean) and [PrivateDouble](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PrivateDouble.lean) give the event bound for involutions with opposite sides. [PrivateBipartite](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PrivateBipartite.lean) specializes it to arc reversal. [PrivateEnds](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PrivateEnds.lean) and [PrivateSharp](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PrivateSharp.lean) construct the obstruction. [TriplePairs](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TriplePairs.lean) and [TripleDichotomy.paired_large](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TripleDichotomy.lean) combine these results with the encoding.

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.TripleDichotomy
lake env python3 -B ../../tools/witness-rigidity/replay.py TripleDichotomyAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/faces/arcs.py
~~~

The independent check enumerates 240 event sizes on subgraphs of the complete bipartite graph with two vertices on each side. The union bound is strict in 102 cases. It checks all 1,024 binary labelings of a matching of five edges against distance layers and verifies 408 parameter choices for the paired count.
