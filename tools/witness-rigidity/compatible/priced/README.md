# Which witnesses must survive a budget test?

On the Petersen graph, consider the cut separating the outer cycle from the inner star. Someone offers a subset of proper outer colourings. Later we learn the inner colouring and the budget. A retained subset must still supply an affordable compatible colouring whenever the original offer could.

| Number of distinct ordered prices allowed | Maximum number of indispensable rows | Number of row sets attaining it |
|---:|---:|---:|
| 1 | 12 | 29,130 |
| 2 | 18 | 120 |
| 3 | 20 | 210 |
| 4 | 20 | 181,305 |
| 5 | 21 | 19,740 |
| Unrestricted | 21 | 3,477,660 |

The fourth level changes which offers can force 20 rows. The fifth raises the maximum. The price assignment can depend on the offer and stays fixed when the continuation arrives. The count in the last column counts sets once regardless of how many assignments work. These are exhaustive computational results. The equivalence between the price question and the computation is proved in Lean for arbitrary relations.

## Representatives and private continuations

Write $R(w,x)$ for acceptance of witness $w$ by continuation $x$ and $p(w,x)$ for a price in a preorder. There is no finiteness assumption on continuations, witnesses or prices. Each offered menu $S$ is finite. A subfamily $D$ represents $S$ when the answer to

$$
\exists w\in S,\quad R(w,x)\ \land\ p(w,x)\le b
$$

is unchanged for every $x,b$. Equivalently, each accepted $w$ has an accepted replacement $v\in D$ with $p(v,x)\le p(w,x)$. To see necessity take $b=p(w,x)$. Sufficiency uses transitivity. The replacement can depend on $x$.

A continuation is **private for** $w$ **in** $D$ if it accepts $w$ and no other member of $D$ at equal or lower price. Call a family private when each of its members has such a continuation.

* For **one menu** the optimum is the smallest size of a private representing subfamily. Indeed a representative is inclusion-minimal exactly when it is private. Removing a member that has no private continuation preserves every test. A private continuation at the member's own price rules out removing it.
* For **all submenus** of a finite universe $T$, the worst optimum is the largest size of a private subset of $T$. Every menu has an inclusion-minimal representative. Conversely a private set can itself be offered and forces every member to remain. The same bound criterion holds for every downward closed collection of offers.
* The distinction matters. Give each of $n$ rows just its own continuation and add a single universal row, with all prices tied. The full offer needs one representative. The offer omitting the universal row needs $n$.

[Priced.lean](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/Priced.lean) proves these statements by lifting the [disclosure relation](../disclosure) to pairs of continuations and thresholds. Only prices attained by accepted rows are needed for testing. Omitting such a threshold can change the answer.

## Ordered prices, parallel peeling and stopping sets

Fix prices on witnesses independently of the continuation. Put witnesses on rows and continuations on columns.

| Available prices | Pattern witnessing a lower bound of $n$ |
|---|---|
| Constant | $n$-by-$n$ identity after selecting and ordering rows and columns |
| At most $k$ ordered levels | Lower block triangular with at most $k$ diagonal identity blocks |
| Any finite number of ordered levels | Lower triangular with diagonal ones |
| Fixed preorder | Each row has a column excluding every competing row at equal or lower price |

For the first three lines we maximize over price assignments. Sort a private family by increasing price and carry each chosen column along. Every earlier or equally priced competing row must have zero in that column. Conversely assign the block indices as prices and use the diagonal entries. The maximum grows by at most the number of levels relative to constant prices, since each equal-price block is an induced matching. Nested supports $R(w,x)\iff x\le w$ attain this factor with $p(w)=w$.

There is a direct test of the **minimum number of levels for a specified family**. At each round, simultaneously remove all rows having a column with a single one among the remaining rows.

1. Every row at the largest price has to be removed in the first round, since every competitor is at most that expensive. Restrict prices to the remaining rows and repeat.
2. Conversely assign the largest price to rows removed first, then successively smaller prices. Each departure column excludes the entire remainder and all other rows departing simultaneously.

Thus the family is private for some choice of at most $k$ ordered prices exactly when it disappears within $k$ rounds. The final remainder is the greatest **stopping set** in the offer, a family in which every column has either zero or at least two ones. A nonempty stopping set rules out every ordered assignment.

Even a matrix of ones shows the limits. Static ordered prices force at most one row. Distinct singleton sets ordered by inclusion can force every row with one column. Two context-dependent prices on a square matrix can do the same, by charging zero on the diagonal and one elsewhere.

## Proof map and prior work

| Lean module | Main dependency and results |
|---|---|
| [Priced](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/Priced.lean) | Disclosure → `represents_iff`, `private_cover_iff`, `small_iff`, `bound_iff`, `width_spec`, `width_attained` |
| [PricedPatterns](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PricedPatterns.lean) | Priced → `constant_iff`, `blocks_iff`, `triangular_iff`, `width_le_levels` |
| [PricedPeeling](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PricedPeeling.lean) | Patterns → `price_spec`, `blocks_peel_iff`, `core_empty_iff_price`, `triangular_core_iff` |
| [PricedControls](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PricedControls.lean) | Peeling → sharp staircase, partial and context-dependent prices, restricted menus and missing thresholds |

[Groenland, Mannens, Nederlof, Piecyk and Rzążewski](https://arxiv.org/abs/2312.03859) study unweighted matrix representatives, induced matchings and half-induced matchings. Their triangular submatrices are the unrestricted ordered endpoint above. Weighted replacements have a precedent in [representative families for matroids](https://sites.cs.ucsb.edu/~daniello/papers/efficientRepSetJ.pdf). Viewing a row as a hyperedge on its accepted columns identifies the deletion process with degree-one [parallel peeling](https://arxiv.org/abs/1302.7014) for the 2-core. Here the number of rounds measures the price levels needed to force all chosen witnesses. We make no priority claim for the component constructions.

These results concern retention of **actual witnesses** under specified observations. They impose no charge for local computation. Encoding an implicit procedure that constructs a witness after seeing the continuation is a different resource. Thus even a large bound here would need a further argument to apply to unrestricted computation or to settle P versus NP.

## Which changes preserve a compression?

Fix a finite universe $T$ of possible witnesses. A **test** is the subset of $T$ accepted at a given continuation and budget. A new observation system is safe if every old compression of any offer inside $T$ still works.

**Exact criterion.** Each new test must be a union of old tests. Equivalently, for each member $w$ of the new test there must be an old test containing $w$ and contained in the new test. For a test with threshold $b$ one can first lower the threshold to the price of $w$.

Sufficiency follows by taking unions. For necessity, suppose no such old test exists for $w$ in a new test $B$. Offer $(T\setminus B)\cup\{w\}$. Discarding $w$ preserves every old test, since every old test meeting $w$ also meets the complement of $B$. The new test loses its only answer. Thus **one deletion** witnesses any failure, possibly on a carefully chosen submenu. On an infinite universe a different cutoff can work for every finite offer without a single uniform decomposition. See `local_tail` and `no_uniform_tail`.

For a finite branching transition $F$ from one witness type to another, pull back a new test $B$ to the predecessors having some successor in $B$. Apply the criterion to these preimages. The rule composes because branching twice amounts to taking the union of the second-stage choices. A monotone cost transform common to all accepted witnesses of a continuation suffices. A nonnegative surcharge depending on the particular history can reverse the ordering and invalidate a replacement. Restricting the reachable menus to those with at most one history removes that conflict.

## What does it cost to use the information?

Suppose an unknown input $S$ can be any subset of $T$. A query chooses an old test $A_i$ and receives one bit saying whether it meets $S$. Local computation is unrestricted. A target $B\subseteq T$ is given. The following three tasks have different answers.

**Decide whether $S$ meets $B$.** The minimum number of reads is the smallest number of old tests contained in $B$ that cover it. Run any correct adaptive strategy on $T\setminus B$. Adding any $w\in B$ must change a reply on this execution. Such a query contains $w$ and misses the entire complement. The same list of queries works on all inputs by taking the disjunction of replies to the contained tests. Even a constraint on order, multiplicities or total price survives, provided it depends only on the list of reads. In particular this is a computational interpretation of the union criterion.

**Return a member of $S\cap B$, or report absence.** Discard the tests extending outside $B$ and form the incidence matrix of the remaining tests on rows $B$. Extraction is possible exactly when its stopping core is empty. A private column singles out a row. Query it and, on a negative reply, remove that row. Conversely, fill the complement of $B$ and add a nonempty stopping set. Removing any one member of that set leaves every reply unchanged. An answer on the full set must therefore fail somewhere. This obstruction also applies to a decoder seeing all replies at once.

**Pay for the reads.** Whenever extraction is possible a fixed list of $|B|$ queries suffices. Every fixed pool of queries sufficient for all inputs has at least $|B|$ members, by the distinct columns of the full triangular pattern. If *every* target subset is available as a test, adaptive extraction in $k$ reads is possible exactly for $|B|<2^k$. The empty input and the singletons require $|B|+1$ different answers. For the upper bound split off $2^{k-1}$ candidates when needed. A positive reply allows setting one candidate aside as the guaranteed fallback if all others in the group are absent.

For example, take all three pairs of a three-element set. The replies distinguish the singleton inputs, and two queries suffice to detect a nonempty input. The full set and each two-element input give identical replies. There is no common witness. [Independent checks](reports.py) enumerate 2,048 families of tests and targets on three elements. Exactly 138 admit a decision and forbid extraction. The check enumerates possible input sets at each node of an adaptive tree and tests agreement on each class of identical fixed replies.

[Katona](https://www.renyi.hu/~ohkatona/paper_127.pdf) and [Gerbner and Vizer](https://arxiv.org/abs/1611.10133) study the combinatorial search problem with arbitrary subset queries. The adaptive and nonadaptive costs for the full family are classical. The results here also handle restricted tests, outside witnesses, varying budgets, and transport of representatives through histories. These bounds count reads of the stated interface. They cannot charge a gate that sees the original input directly.

| Lean module | Main dependency and results |
|---|---|
| [BudgetTransport](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/BudgetTransport.lean) | Priced → `deletion_witness`, `safe_iff`, `safe_iff_unions`, `Safe.width_le` |
| [History](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/BudgetTransportHistory.lean) | Transport → `valid_iff`, `Valid.trans`, `Valid.compress`, `safe_of_transform` |
| [Reads](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/BudgetTransportReads.lean) | Transport and disclosure strategies → `decision_iff`, `safe_iff_decisions` |
| [Choice](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/BudgetTransportChoice.lean) | Reads and peeling → `extraction_iff`, `extraction_triangle`, `pool_lower`, `fixed_reads_iff` |
| [Adaptive](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/BudgetTransportAdaptive.lean) | Choice → `output_bound`, `Searches.lower`, `balanced_queries`, `adaptive_iff` |
| [Controls](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/BudgetTransportControls.lean) | Adaptive and history → `pairs_gap`, `surcharge`, `surcharge_restricted`, `blocked_successor`, `local_tail` |

## Petersen verification

Use the [spoke cut](../cut-spectra) of the Petersen graph. Rows are proper three-colourings of the five-cycle and columns are proper three-colourings of the step-two cycle on the same indices. The spoke test requires pointwise inequality. Each side has 30 rows or columns, ordered lexicographically as five digits in $\{0,1,2\}$. Every row has four ones.

[The histogram](peel.csv) records the exact number of rounds for every subset size. A value of $-1$ means a nonempty stopping set remains. For every finite entry the last field gives one subset mask, with bit zero for the first row. [The certificate reader](petersen.py) checks examples directly against the original relation and prints ordered diagonal entries for the four strict increases.

* [Orbit enumeration](peel.cpp) constructs the two cycles separately. Index rotations and reflections paired with colour permutations preserve the two relations and every peeling round. The program checks incidence preservation, scans for least subset masks, weights by orbit size using the stabilizer, and counts 17,916,496 orbits covering $2^{30}$ subsets.
* [Independent enumeration](check_peel.cpp) starts from the [full colouring list](../cut-spectra/cut_spectra.py). As the subset mask increases it maintains the unique owners of columns. Deleting all exposed rows gives a smaller mask whose depth is already known, or a nonempty fixed point. The program visits every subset without symmetry reduction. Both enumerations give the same 145 nonempty bins. Agreement and the small controls are independent checks of the finite implementation.

From this directory, with Python 3.10 or later, GCC or Clang, and assertions enabled, run

```sh
python3 -B controls.py
python3 -B reports.py
python3 -B petersen.py
c++ -O3 -std=c++17 -Wall -Wextra -pedantic peel.cpp -o peel
./peel | diff -u peel.csv -
c++ -O3 -std=c++17 -Wall -Wextra -pedantic check_peel.cpp -o check_peel
python3 -B petersen.py --supports | ./check_peel > independent.csv
cut -d, -f1-3 peel.csv | diff -u independent.csv -
```

[Small controls](controls.py) compare direct threshold reports and explicit subset minimization against private continuations. They cover every three-by-three support with three ordered static prices, and every two-by-two support with prices depending on both indices in the four-element Boolean lattice.

## Lean verification

[The core audit](../../PricedAudit.lean) lists 72 theorems. [The transport audit](../../BudgetTransportAudit.lean) lists 51 more. [The combined check](audit.py) adds these to the [construction index](../construction). Run from the Lean project directory with its pinned dependencies.

```sh
index=../../tools/witness-rigidity/compatible/priced/audit.py
lake build $(python3 -B "$index" --targets)
lake env python3 -B "$index"
lake env python3 -B ../../tools/witness-rigidity/replay.py PricedAudit
lake env python3 -B ../../tools/witness-rigidity/replay.py BudgetTransportAudit
lake env lean ../../tools/witness-rigidity/AllAxioms.lean
```
