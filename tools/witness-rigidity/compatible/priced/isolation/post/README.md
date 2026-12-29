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
