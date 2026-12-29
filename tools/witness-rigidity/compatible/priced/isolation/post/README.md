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
