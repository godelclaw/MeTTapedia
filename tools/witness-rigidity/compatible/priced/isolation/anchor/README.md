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

## Assigning the shared digits

Here is a class of tables for which the shared-digit requirement can be met exactly. Take $b$ a positive multiple of six, $\ell\ge b^2+b$, and $t$ slots in each cell of $C=(\mathbb Z/\ell)^r$. Let $w$ be any integer with
$$
w\ell^h\le t\ell^r b^{2(h-1)}\qquad (h=1,2,3).
$$

A support uses a set $D$ of $h$ distinct types with $1\le h\le b$. Levels are indexed by $0\le i<b$. A required separation across different supports goes from $D$ at level $i$ to a strict superset $E$ at level $j\le i$. Set
$$
a_h=(h-1)b/3,\quad Q_h(i)=(i-a_h)_+^2,\quad M_i=b(i-b/2)_+.
$$
One can reserve $w(Q_h(i)-Q_h(i-1))$ distinct positions per level, disjoint across levels of a support, and a further whole cell for each support. The cells used at either end of every required separation differ on a type in $D$.

### Construction

Let $B_D(s)$ consist of the cells whose digits on $D$ are all strictly below $s$, using representatives from $0$ through $\ell-1$. Its size is $\ell^{r-h}s^h$ for $0\le s\le\ell$. Use the following cells for level $i$.

| Active types | Permitted cells |
|---|---|
| 1 | $B_D((i+1)^2)\setminus B_D(i^2)$ |
| 2 | $B_D(i^2)\setminus B_D(M_i)$ |
| 3 | $B_D(M_i)$ |
| More than 3 | None required |

The further cell has every digit equal to $b^2+h-1$. All ordinary positions use digits below $b^2$ on the active types. The difference of two nested sets of active types changes the further cell on every shared type. For ordinary positions, one active type requires a digit at least $i^2$, two require all active digits below $i^2$ with at least one at least $M_i$, and three require all below $M_i$. Both thresholds increase weakly with $i$ and $M_i\le i^2$. These conditions prove the separation.

For one type the levels are already disjoint and their sizes suffice by direct subtraction. For two or three types allocate in increasing order of $i$, avoiding all previously used positions. At most $wQ_h(i)$ are needed cumulatively. Enough are eligible at this step alone by
$$
i^4-M_i^2\ge b^2Q_2(i),\qquad M_i^3\ge b^4Q_3(i).
$$
For the first inequality put $v=(i-b/3)_+$. Then $4(i-b/2)_+\le3v$ and $5bv\le4i^2$. For the second write $b=6p$ and, when $i\ge4p$, put $z=i-4p$. It suffices that $(z+p)^3-6pz^2=(z-p)^3+2p^3\ge0$. This proof uses only integer inequalities.

### Checking the digit sets

* [ArrayAnchorSquares](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayAnchorSquares.lean), [ArrayAnchorBox](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayAnchorBox.lean) and [ArrayAnchorAllowed](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayAnchorAllowed.lean) prove both capacity inequalities and count the cells.
* [ArrayAnchorSeparate](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayAnchorSeparate.lean) proves the distinction on a shared digit.
* [ArrayAnchorReserve](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayAnchorReserve.lean), [ArrayAnchorPack](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayAnchorPack.lean) and [ArrayAnchorEscape](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayAnchorEscape.lean) give simultaneous allocation `masks` and separation `permits_apart`, including the further cell.

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.ArrayAnchorEscape
lake env python3 -B ../../tools/witness-rigidity/replay.py ArrayAnchorEscapeAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/anchor/digits.py
~~~

[Declaration audit](../../../../ArrayAnchorEscapeAudit.lean) · [Enumeration](digits.py)

The control tests 30,300 thresholds and allocates 133,488 positions across seven supports on 74,088 cells. It checks all 252 ordered level and support comparisons on the entire permitted sets. Removing the inner exclusion for two active types admits a collision at $b=6,i=j=5$ on the all-zero cell.
