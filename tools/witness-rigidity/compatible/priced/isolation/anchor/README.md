# Balancing observations with shared coordinates

The [independent balancing theorem](../bands/README.md#balancing-loads-across-groups) permits a separate permutation of tests in each group. When groups overlap in the information they use, this freedom may destroy a required distinction. Here a group may depend on several sites. At each shared site its shift must agree with the shifts of all other groups using that site.

## Local translations

Let $P$ be a finite family of nonempty supports $S$ in a finite set of sites. Each has at most $b$ sites. Let $C$ be a finite abelian group of order $d$. For each $S$ let $L_S:C\to\mathbb N$ give test loads with total at most $W_S$. Write $M=\sum_S\sum_y L_S(y)$. Suppose
$$
\sum_S W_S\le n,\qquad \sum_{S\ni i}W_S\le u\quad\text{for each site }i.
$$

A choice $\sigma$ places a group element at each site. A rule $s_S(\sigma)\in C$ is local in the following sense. Adding $z$ to all sites of $S$ adds $z$ to $s_S$, and leaves $s_T$ unchanged whenever $S,T$ are disjoint. There is no condition on partially overlapping supports. For any integer $a$ with $a^2\ge d^3nbu$, some choice $\sigma$ simultaneously satisfies
$$
d\sum_S L_S(x+s_S(\sigma))\le M+a\qquad (x\in C).
$$
For fixed $d,b$ and $n\le Ku$, the additive error per label is $O(\sqrt K\,u)$. This is small on the scale $Ku$.

**Cancellation.** For a fixed $x$, center each term by taking $e_S=dL_S(x+s_S(\sigma))-\sum_y L_S(y)$. On disjoint supports the sum of $e_Se_T$ over all $\sigma$ is zero. Indeed shifting the sites of $S$ permutes the choices, fixes $e_T$ and gives zero after summing $e_S$ over the shift. On other pairs use $|e_S|\le dW_S$. Each support meets supports of total weight at most $bu$, including itself. The mean of $(\sum_S e_S)^2$ is at most $d^2nbu$. Sum over $x$ and take a minimizing choice of $\sigma$. Each square is bounded by the sum of squares.

## Shared digits and individual caps

Assign a type $\tau(i)\in\{1,\ldots,r\}$ to each site, injectively within each support. Take $C=(\mathbb Z/\ell)^r$. For each active type, read its shift from the unique site of that type in $S$. For an unused type read the shift from any site of $S$. This rule is local. For two supports sharing a site, translating by their respective shifts preserves equality in the digit of that site.

Each support supplies a table of tests with $t$ slots in each of the $d$ cells and at most $k$ objects per slot. Use the cell totals for $L_S$. After translating, independently permute the slots within each cell for each support. If
$$
M+a+dtk\le dtw,
$$
the sorting rule puts at most $w$ objects in each combined test. Within a support each test still occurs intact on the objects of that support. For a required separation across different supports, it suffices that every pair of local cells containing the two endpoints differ in the digit of some shared site. The translations then keep those endpoints in distinct cells, regardless of the slot permutations.

The theorem `Compatible.align` states this for directed pairs missing from the original observations. It assumes local tests covering every such direction from their own objects, the stated separation across supports, and the numerical inequalities. It gives a partial repair with at most $\ell^r t$ capped tests.

## Verification

* [ArrayAnchorPhase](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayAnchorPhase.lean) and [ArrayAnchorCovariance](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayAnchorCovariance.lean) prove the cancellation and the bound on intersecting pairs.
* [ArrayAnchorEnergy](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayAnchorEnergy.lean) and [ArrayAnchorTranslate](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayAnchorTranslate.lean) give `simultaneous`, `translate` and `aligned`.
* [ArrayAnchorRoute](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayAnchorRoute.lean), [ArrayAnchorMerge](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayAnchorMerge.lean) and [ArrayAnchorAlign](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayAnchorAlign.lean) verify the shared digits and the preservation of every required separation.

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.ArrayAnchorAlign
lake env python3 -B ../../tools/witness-rigidity/replay.py ArrayAnchorAlignAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/anchor/offsets.py
~~~

[Declaration audit](../../../../ArrayAnchorAlignAudit.lean) · [Exhaustive control](offsets.py)

The control exhausts 1,497 assignments in three examples with 4, 9 and 8 cells. All 23 disjoint pairs have zero cross sum. Sixteen overlapping pairs have nonzero cross sum. The example with nine cells has maximum excess, scaled by nine, ranging from 28 through 109 as the shifts vary.
