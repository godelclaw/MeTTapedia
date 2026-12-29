# Choosing the labeling after seeing all filters

Let a universe $Y$ have $M$ points. Given any list of $K$ subsets $F_j\subseteq Y$, choose a point $d$ and a labeling $f:Y\to L$, where $q=|L|>0$. Each column containing $d$ must still contain every label after deleting $d$. The columns can overlap, be empty or repeat.

**Theorem.** This is possible for every list exactly when $M>Kq$.

Choose $d$ to minimize the sum of $q/|F_j|$ over all columns containing it. Each nonempty column contributes exactly $q$ to the sum over all points. Hence some point has price strictly below one when $M>Kq$.

Sort its incident columns by size. Column $i$ has more than $iq$ points, since the first $i$ terms alone would otherwise cost at least one. Reserve $q$ new points for this column, avoiding $d$ and all earlier reserves, and assign one point each label. Complete the labeling arbitrarily. Conversely if $M\le Kq$, partition the universe into $K$ pieces of size at most $q$. Every possible $d$ belongs to a piece with fewer than $q$ other points.

The price criterion is sufficient on a particular list. It can fail even when the list is solvable. For instance two copies of a three-point universe with two labels cost $4/3$ at every point, and the same two representatives suffice for both columns.

The [polychromatic coloring problem](https://arxiv.org/abs/1009.6144) asks for every color in each hyperedge. Here we may first select a point, keep only its incident edges and remove the selected point. The proof gives an additional disjointness guarantee for the chosen point. The [common-law minimax problem](../minimax/README.md) chooses a distribution before the column and charges every unsuccessful deletion. Those different quantifiers matter.

## Verification

[LabelReciprocal](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/LabelReciprocal.lean) gives the averaging and counting inequalities. [LabelTransversal](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/LabelTransversal.lean) applies Hall's theorem to pairs of columns and requested labels. This handles any subfamily of the incident columns. [LabelPost](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/LabelPost.lean) extends the disjoint representatives to a total labeling and proves both implications of the threshold.

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.LabelPost
lake env python3 -B ../../tools/witness-rigidity/replay.py LabelPostAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/post/choice.py
~~~

The control evaluates all labelings directly on 155,532 lists across 96 dimensions and compares against a greedy construction. Of 128,544 solvable lists, 126,349 have a point of price below one. This includes every list in the guaranteed range.

## The same threshold with short descriptions

On the $N$-bit cube the threshold $2^N>Kq$ still suffices with **four affine pieces and a constant number of point edits per requested label**. Here a point can carry a requested label or stay blank. A total labeling follows by sending blanks to any default label. The short individual descriptions concern the partial labeling. A blank point activates no test.

Use any finite abelian palette of size $p$ with $2q\le p\le4q$. In particular this allows the next power of two above or equal to $2q$. Two binary affine tests select one of four cells. Inside each cell use its own affine map to the palette. A requested label is recognized by a single palette value, with at most 65,536 explicit point additions and 131,072 explicit point exclusions. The constants are loose. They are independent of $N$, $K$ and $q$. The map, the names of the selected palette values and the edits can all depend on the full list. No assumption on how the columns are described enters the proof.

### How to keep the exception lists short

1. Choose $d$ as above. Write $s_j$ for the size of incident column $j$. For $b=32768$, one of the cutoffs $t\in\{b,2b,4b\}$ has fewer than $t/2$ columns of size at most $tq$. Otherwise, with $c_t$ their counts, $2c_b+c_{2b}+c_{4b}\ge4b$. But the contribution of any one column to the left side is at most $4bq/s_j$. This contradicts the choice of $d$.
2. Reserve one point for each requested label in each of the $u<t/2$ small columns, all distinct and avoiding $d$. Remove these points and $d$ from the large columns. Their remaining sizes $r_j$ are at least $s_j/2$ and at least $16384q$.
3. For any one palette value and any fixed set of size $r$, the random four-piece map misses that value with probability at most $2048q^2/r^2$ for $r>0$. Each of the two independent binary cuts has a side smaller than $r/4$ with probability at most $16/r$, by the pair collision bound. Unless both cuts have such a side, at least two cells have size at least $r/8$. The two cell maps independently miss with probabilities at most $32q/r$ each. Adding the two failure bounds gives the claim.
4. On any residual column the miss probability is therefore at most $q/(8r_j)\le q/(4s_j)$. Sum over the columns. The chance a given palette value fails anywhere is at most $1/4$. Some seed loses at most $p/4$ values. Also at most $q/2$ values have more than $2u$ reserved points in their fibers. Keep $q$ values avoiding both defects and assign them the requested names.
5. For each chosen value exclude just its own reserved points, then add the points reserved for its new name. The resulting predicates are disjoint. The small columns are covered by reservation and the large ones retain their original hits outside the reserve. A guard for at least one active predicate is necessary when using partial labels in the formula construction.

Only the middle estimate requires a particular labeling family. Any random map satisfying the same bound on a specified missing value works in step 4. In contrast with [coverage of all labels by one random linear map](https://theory.stanford.edu/~trevisan/cs174/linearhash.pdf), here a palette at least twice as large lets us discard the poorly covered values after seeing every column.

### Replay

[LabelTier](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/LabelTier.lean) and [LabelResidual](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/LabelResidual.lean) prove the cutoff and residual-size estimates. [LabelBinary](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/LabelBinary.lean) and [LabelTwice](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/LabelTwice.lean) give the quadratic tail for all alphabet sizes. [LabelResidualHits](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/LabelResidualHits.lean) and [LabelPalette](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/LabelPalette.lean) select the palette entries. [LabelEdit](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/LabelEdit.lean) proves disjointness and coverage after the changes. [LabelSuccinct](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/LabelSuccinct.lean) proves the exact equivalence and specializes it to binary inputs.

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.LabelSuccinct
lake env python3 -B ../../tools/witness-rigidity/replay.py LabelSuccinctAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/post/sparse.py
~~~

The control checks 65,536 subset and cut pairs, combining the independent cell counts exactly over $2^{40}$ seeds per subset. A separate 17-bit example mixes two reserved columns and two residual columns of sizes 98,300 and 98,301. Omitting the exclusions creates a double assignment at point 2.

## Classification at equality

Suppose $Kq\le M$ and $q\ge1$. For an individual list, failure is equivalent to **equality and a partition into $K$ disjoint sets of size $q$**. On a Boolean cube this holds even when each label needs a short test of the four-piece form above. Thus when $q\ge2$ every list that can isolate every two-element set succeeds at equality. Two points of a partition block have identical membership signatures.

Here is the local statement. At a point $d$ whose total charge is at most one, the only obstruction is a column through $d$ of size at most $q$. Suppose all incident sizes exceed $q$. Merge repeated columns. For any nonempty subfamily of $h$ distinct incident columns with union $T$, the charge is at least $hq/|T|$. If $h>1$ the inequality is strict since at least one column is a proper subset of $T$. For $h=1$ the size assumption supplies strict slack. Hence $|T|>hq$ and Hall's condition holds after deleting $d$.

For the short description, a nonempty family needs at least one reserved column to leave **strict** slack for the residual calculation. Take $b=32768$. Charge the four counts of sizes at most $bq,2bq,3bq,4bq$ with coefficients $6,2,1,3$ respectively. Each column contributes at most $12b$ times its reciprocal charge. If none of these thresholds $tq$ had $2(\#\text{small}+1)<t$, the weighted count would be at least $25b/2-12>12b$. Reserve all the small columns at a successful threshold and one arbitrarily chosen incident column. The previous edit limits still apply. The residual family has total charge strictly less than one.

If no point works then each point has charge at least one. Total charge is at most $Kq\le M$, so every point has charge exactly one. A small incident column then has size precisely $q$ and consumes the entire charge. Counting shows that no column can be unused. Conversely deletion inside any such block leaves too few points to realize all names.

[LabelTight](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/LabelTight.lean) and [LabelTightHall](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/LabelTightHall.lean) handle slack in Hall's theorem. [LabelTightTier](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/LabelTightTier.lean), [LabelTightReserve](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/LabelTightReserve.lean) and [LabelTightEdit](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/LabelTightEdit.lean) handle succinctness. [LabelBoundary](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/LabelBoundary.lean), [LabelParts](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/LabelParts.lean) and [LabelEquality](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/LabelEquality.lean) prove the classification.

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.LabelEquality
lake env python3 -B ../../tools/witness-rigidity/replay.py LabelEqualityAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/post/equality.py
~~~

Direct enumeration of labelings and lists gives 211 failures out of 414,978 lists, exactly the predicted partitions. The check includes the exceptional single-label case and a separate example with $M<Kq$ where point separation is insufficient.

## Beyond unit charge

For a fixed point $d$ and $q>0$ names, consider the incident columns. Write their sizes **before deletion** as $s_j$. The following conditions suffice for placing every name in each of these columns away from $d$.

$$
s_j>q \quad\text{for all }j,\qquad \sum_j q/s_j<6/5.
$$

On a Boolean cube the same four-piece encoding and the same edit limits work. The strict constant is sufficient. Its optimality is open here.

### Simultaneous reservations

For $r$ sets of size at least $\lfloor(r+1)q/2\rfloor$ each, there are disjoint color classes hitting every set, with at most $r$ points in each color. If a pair shares $q$ points, take one for each color and remove those points before treating the remaining $r-2$ sets. The size requirement decreases by exactly $q$. Otherwise every two sets have union size at least $rq$, which gives Hall's condition for $q$ copies of each set. In every case the reservation may use fewer points than the sum of the individual demands.

For the reciprocal condition, induct on the number $m$ of columns. With two columns the charge condition implies $s_1+s_2>3q$. If the columns after deletion share fewer than $q$ points their union then has size at least $2q$. The case of more shared points is immediate.

For $m\ge3$, put $p_j=\#\{i:s_i<s_j\}$. Some $j$ satisfies
$$
2s_j>(m+p_j+1)q.
$$
Otherwise summing and using $2\sum p_j\le m(m-1)$ yields $4\sum s_j\le m(3m+1)q$. Cauchy–Schwarz gives charge at least $4m/(3m+1)\ge6/5$. First handle the $p_j$ smaller columns inductively. After removing $d$ and at most $p_j q$ reserved points, the remaining $m-p_j$ columns meet the half-size condition above. This proof works with tied sizes without choosing a tie-breaking order.

### Keeping the same description size

Use thresholds $8192q$ times $3,4,6,8,12,16$. Weight the six cumulative counts by $4,4,2,2,1,3$. Each column contributes at most $48\cdot8192$ times its reciprocal charge. If every threshold $tq$ contained at least $t/2$ columns up to that size, the weighted sum would be at least $58\cdot8192$, exceeding $(6/5)\cdot48\cdot8192$. Reserve the small columns at a successful threshold. As before there are at most 65,536, and the large residuals retain at least half the original points, hence at least $12288q$ points.

On a residual of size $u$, the probability of missing a palette entry is at most $(256+1024q^2)/u^2\le1280q^2/u^2$. The first term comes from the binary split and the second from two independent cell tests. For original size $s\le2u$, this costs at most $(5/24)(q/s)$. Thus each entry has total loss at most $1/4$. The previous selection and edit budgets apply unchanged.

[LabelJoin](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/LabelJoin.lean), [LabelSuitable](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/LabelSuitable.lean) and [LabelHalf](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/LabelHalf.lean) prove the half-size lemma. [LabelHarmonic](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/LabelHarmonic.lean), [LabelSlope](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/LabelSlope.lean) and [LabelSixFifths](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/LabelSixFifths.lean) prove the inductive split and the unrestricted reservation theorem. [LabelSixTiers](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/LabelSixTiers.lean), [LabelSmallTail](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/LabelSmallTail.lean), [LabelAllocation](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/LabelAllocation.lean), [LabelAllocateNames](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/LabelAllocateNames.lean) and [LabelAffordable](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/LabelAffordable.lean) give the same condition with bounded edits.

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.LabelAffordable
lake env python3 -B ../../tools/witness-rigidity/replay.py LabelAffordableAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/post/affordable.py
~~~

The independent control checks all colorings on 115,264 small column multisets. All 4,585 failures lie outside the sufficient conditions. It also constructs 1,577 reservations by splitting the columns, using an augmenting-path routine where Hall applies.
