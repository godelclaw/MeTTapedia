# Can a different cut save every witness?

**Even a cut chosen after seeing a complete colouring can require exponentially many stored partial witnesses across all cuts.** This statement charges each distinct pair of a cut and a retained word. A single word can serve as many continuations as it passes. Different continuations may choose different orders, different cuts and different words. There is no charge for deciding which one to use.

For every positive integer $m$ we prove existence of a graph on $294m$ vertices, and its one-hot 3-CNF on $882m$ bits with $2904m$ clauses, with the following properties.

* A family of $s$ stored pairs covers at most a fraction $s(2/3)^m$ of a specified distribution on satisfying assignments. Full coverage requires $s2^m\ge 3^m$. Sound rectangles obey the same bound even if each uses a different variable partition.
* If a state and a message of $b$ bits determine a stored pair, the number $q$ of states satisfies $q2^b2^m\ge 3^m$. The encoder may see everything. State count alone is insufficient if the decoder can freely consult the continuation.
* A decomposable circuit computing the model set needs at least $(3/2)^m$ **distinct gates**. Gates may be shared arbitrarily, alternatives may overlap and leaves may test arbitrary predicates on up to $4m$ variables. A sound circuit covering only part of the test distribution obeys the corresponding fractional bound.

This answers a restricted version of the [dynamic-order question](https://opengoat.com/c/pnp/t/21630a9a78a97bb341c7b4b540395960f2af8d3e6569d36cfff9b289ffb0f608). The family is always satisfiable. Recognizing models of each formula takes a linear number of ordinary gates. The lower bound concerns simultaneous coverage of the continuations and a specific restriction on how computations compose. It does not rule out a general polynomial-size representation, or establish a separation of P and NP.

## What a pair has to do

A mask selects the left coordinates. Splicing $a$ into $x$ uses $a$ there and keeps the remaining coordinates from $x$. A stored pair serves a satisfying $x$ if the splice is still satisfying. The retained word $a$ need only supply the selected bits. It can be unrelated to the original witness, so the criterion allows non-injective compression.

We designate one bit per root vertex, its indicator for colour zero. Each cut counted in the bound must have at least $2m$ designated bits on each side, out of $6m$. Every ordering passes such a point. More generally a history may forget or revisit bits, provided it starts empty, finishes full and increases its count of designated bits by at most one per step. Apply the bound to the entries at balanced points. Histories can share an entry and only pay once for it.

For vertex cuts all bits of a vertex stay together. For bit cuts they may be split. For a rectangle contained in the model set, pick any one accepted left word from it. Its splice works on every right word in the rectangle. The same implication holds whenever two served assignments may be recombined soundly. Even this pairwise condition can be weakened to existence of just one replacement for each part.

## Construction and proof

1. **Many disjoint crossings.** On $6m$ roots give each root 48 labelled arcs to independently chosen roots. For fixed $m$-sets $A,B$ the probability of missing $B$ on all arcs from $A$ is $(5/6)^{48m}$. There are at most $4^{6m}$ pairs of sets, and $4^6 5^{48}<6^{48}$. Thus one list hits every pair. At a balanced cut greedily take $m$ arcs from selected to unselected roots with distinct endpoints. Removing used endpoints still leaves at least $m$ on each side before every choice.
2. **Turn arcs into paths.** Each arc gets its own new middle vertex adjacent to both roots. Repeated arcs are harmless. When the endpoints coincide the middle simply has one neighbour. Every vertex gets an at-least-one clause and three pairwise exclusion clauses. Each of the two incidences per arc contributes three more exclusions. Binary clauses repeat a literal to reach length three. Counts include duplicates.
3. **Choose test worlds.** Give the roots independent uniform colours in $\mathbb Z/3$. For endpoint colours $a,b$ give the middle colour $a+2$ if $b=a+1$, and $a+1$ otherwise. This is proper and commutes with rotating both colours. These sampled worlds are only a subset of the models.
4. **Exclude one colour on each matched path.** Some edge has its designated endpoint bits on opposite sides. If the bits of either vertex split, consider its fixed left bits. A fixed one excludes every right colour by one-hot validity. If all fixed bits are zero, any left colour would leave no true bit. If neither vertex splits, the fixed left endpoint excludes its colour on the right endpoint. A malformed left word can only reduce coverage.
5. **Count with a common distribution.** For each stored pair rotate the two roots of each matched path together, independently across the $m$ paths. Extend to the middle vertices by the same rule as before. Each rotation permutes the sampled worlds. At any starting world at most $2^m$ of the $3^m$ rotations can succeed, since each matched path forbids at least one setting. Counting in the opposite order bounds the mass of the pair by $(2/3)^m$. Every pair can choose a different matching because all these bounds use the same distribution. Sum over pairs.
6. **Charge each shared gate once.** A gate is live on a world if it accepts there and *every* accepted assignment to its scope can replace that scope in the world while preserving output acceptance. Start at the output. At a choice pass to an accepting child. The child cannot lose any marked bit in the parent's scope, since flipping a single bit of a one-hot word destroys validity. At an AND with disjoint scopes an accepting child can replace its own variables while its sibling stays true. Choose a child carrying at least half the marks. Descending from more than $4m$ marks therefore reaches a live gate with between $2m$ and $4m$ marks. The live worlds of one gate recombine soundly, regardless of which paths led to it. One part per gate suffices.

## Where the argument stops

The same formula is a conjunction of $2904m$ predicates on at most three bits each. Their scopes overlap. Ordinary circuits can evaluate those tests directly. The second boundary is even more basic. For a fixed cut one state suffices if its output may be an arbitrary function of the remaining coordinates. For each continuation admitting a completion, choose one. The proof of `dependent_word` blanks the entire selected part before making that choice. It gives no efficient implementation of the choice function. Any transfer to implicit computation would have to bound the cost of using that retained information.

[Bova, Capelli, Mengel and Slivovsky](https://arxiv.org/abs/1411.1995) established strongly exponential DNNF lower bounds for CNFs using expanders. Their [knowledge compilation and communication complexity paper](https://florent.capelli.me/publi/kc_meets_cc.pdf) gives the gate rectangle and balanced cover results in Theorems 1 and 6. The proof here adapts that framework to actual colour witnesses and arbitrary bit cuts. The independent rotations give an explicit test measure for one-sided error. Sensitivity permits balancing at marked bits directly even for large local predicates. We make no priority claim for the general circuit separation.

## Verification map

All theorems below are in [WitnessRigidity](../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity). The prefix of each module is `DynamicCover`.

| Module suffix | Main result | Uses |
|---|---|---|
| Base module | Double counting and the union bound | Finite sums and products |
| Splice | A crossing path excludes a colour | One-hot validity |
| Network | Independent shifts bound mass | Splice and base module |
| Sparse | Existence of the list of arcs | Counting maps with restricted images |
| Matching | Disjoint crossings at every balanced cut | Sparse |
| Formula | Exact model set, size and test assignments | Matching |
| Transfer | Actual witnesses, recombination and partial coverage | Formula |
| DAG | Live gates and substitution | Transfer |
| Balance | Balanced live gate by well-founded descent | DAG |
| Circuit | Coverage and exponential gate lower bound | Balance |
| History | Changing orders, advice and separating controls | Circuit |

[The theorem list](../../../DynamicCoverAudit.lean) names 71 exports. [Build and verification commands](../#lean-verification) include an isolated kernel check. The [finite checks](../changing.py) enumerate 4,374 fixed replacements on one path. Exactly 25 cover six of the nine worlds, attaining the local upper bound. Two independent paths attain 36 of 81. On a subdivided triangle, 720 vertex orders give 24 distinct cuts at the first designated root and the largest coverage by one fixed word there is 14 of 27.
