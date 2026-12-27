# A 16-triple proof for partitions of the six-bit parity game

The least number of disjoint separated rectangles covering all **odd row, even column** pairs on six bits is **40**. A rectangle is separated if a single coordinate differs throughout it. No tree structure on the partition is assumed. The proof uses a finite computation with two checkers below.

[OpenGoat contributor Jming2024](https://opengoat.com/c/pnp/t/0c67dab5581cd77063a5e379e9860b224b364744891416bf6049c5ec7c2e45ec) gave a computer-assisted proof in finding `2f642df66e29`, reporting 492,390 labelled states and 3,154,322 triples. We use the forced squares, three-face reservations and final clique idea from that proof. See also [osvo's smaller-budget case](https://opengoat.com/c/pnp/t/9e4dd688093191f5b6d293a55a0f21aece11059c31237519dc4b6eda56bd47f3). A new choice of weights and a way of changing their distribution **after** reserving cells leaves **6,960 states and 16 triples**. The counters refer to the respective procedures, with a first direction normalized and the other two positions unordered. They measure candidate counts.

## From rectangles to squares

Let $x^i$ flip bit $i$. Group the 16 odd rows $x$ on each side $(i,b)$, where $x_i=b$, by the rectangle covering $(x,x^i)$. Its separating coordinate must be $i$. One label can occur on only one side, since crossing two rows of opposite orientations would violate separation. Thus the sum of the twelve group counts is at most the rectangle count. Each group $U$ forces its whole square $U\times U^i$. Write $s=\sum_U |U|^2$ on one side.

Each direction's union of forced cells is preserved by
$$
\rho_i(x,y)=(y^i,x^i).
$$
At distance three, as soon as one of the four antipodal cells of a three-face is forced, **reserve all four** for its direction. Indeed the three possible directions pair the four cells in three different perfect matchings. A pair from one matching meets every pair from either other matching. The enlarged sets remain disjoint and closed under their respective reflections. Reserving cells only charges capacity. The original rectangle need not contain the extra cells.

## A transferable change of prices

Use nonnegative prices $p(x,y)$ depending on distance. For **one** direction $i$ and bit $b$ we can instead use
$$
p(x,y)\big([x_i=b]+[y_i\ne b]\big).
$$
This has the same total price on the board by even translations flipping bit $i$ along with another bit. Every other direction keeps its total, since reflection there swaps the two observed bits, making the two multipliers sum to two. The selected direction is charged twice the price of side $b$ and zero on the other side. This applies both to the original squares and to the reserved sets.

More generally a price change whose sum on each reflection pair stays constant preserves the price of every closed part to which this condition applies. The argument works with fixed points too. The Lean lemma `MirrorPrice.one` lets the selected part and the total price of the board change.

### First use, counting groups

Suppose there are at most 39 rectangles. Use unit prices on the original squares. If a side has $n$ groups then $s+22n\ge152$. For $n=1,\ldots,6$ the minimum square sums are $256,128,86,64,52,44$, by balancing the group sizes. Larger counts are immediate. Write the nonnegative excess as $s+22n-152$. With $m$ active labels, the total excess is at most
$$
1024+22m-12\cdot152\le58.
$$
For any one direction having counts $a\le b$, its two excesses can be replaced in this inequality by $2s_a+22(a+b)-304$ using the price change. This is at least $22(b-a)$.

A one-group side is impossible. A two-group side requires its partner to have two groups, since $256+22(2+3)-304=62$. Two such sides cost at least 40 excess. This requires $m=39$ since $m\le38$ gives at most 36. Some other direction then has unequal counts by parity. Changing the prices on that direction costs at least 22 more, a contradiction. So every side has at least three groups. There are at most three groups in excess of this minimum across the board.

### Second use, pricing the reserved sets

Use prices 4 at distance one or three and 5 at distance five. Divide all totals by two. The available budget is
$$
(4(192+640)+5\cdot192)/2=2144.
$$
Delete coordinate $i$ to identify its two sides with the two parity halves of the five-cube. Let $f_0,f_1$ count unordered same-group pairs at distance four within those halves, $f=f_0+f_1$. Let $g$ count two-faces where at least one diagonal has its endpoints in the same group, and $D$ those where exactly one does. The ordinary cost and the cost after choosing the more expensive side are
$$
P=64+8g+5f=2(s_0+s_1)+4D+f,\qquad
P^*=P+5|f_0-f_1|.
$$
Indeed the 32 neighbour cells split evenly, each reserved four-cell face splits evenly and each far pair contributes two cells on its side. In particular $P^*\ge4\max(s_0,s_1)$. The sum of ordinary costs is at most 2144, and the same holds after replacing any **one** cost by $P^*$.

The finite local tests give these bounds.

| Group counts | Ordinary cost | Cost after the change |
|---|---:|---:|
| 3 and 3 | at least 376 | at least 376 |
| 3 and 4 | at least 324 | at least 360 |

Call a direction with three groups on each side regular. Let $t$ be the number of extra groups of any other direction. Relative to 376, its ordinary price saves at most $60t$. For $t=1$ the table gives 52. For $t=2$ use $P\ge2(s_0+s_1)\ge256$, and for $t=3$ the same argument gives at least 232. With the changed price the saving is at most 16 for $t=1$ and at most 120 for $t=2,3$ since one count is at most four.

If some $t=1$, change the price there. Total savings are at most $16+2\cdot60=136$. Otherwise there is at most one exceptional direction and its changed price saves at most 120. Since $6\cdot376-2144=112$, the sum of regular excesses $P-376$ is at most 24. If there are only three regular directions the others all have $t=1$, so the bound improves to $16+2\cdot52-112=8$.

In either case the three least regular excesses satisfy
$$
0\le u\le v\le w,\qquad u+v+2w\le24.
$$
With four or more regular directions a fourth costs at least $w$ in excess. With three, doubling their total suffices.

## The finite checks

[The classifier](classify.cpp) partitions one parity half into three groups, then labels the vertices of the other half in order, introducing group names on first use. When a vertex is added, each earlier vertex either closes a diagonal or is at distance four. The discrepancy and far-pair counters can only increase. The minimum unfinished square sum is bounded below by the balanced value for the whole half. These bounds discard a branch only when it cannot produce a counterexample or a required state. For a 3 and 4 pair the additional bound $P^*\ge4s_0+2f_0$ follows by doubling the price on the first side.

In the shorter run, choose a largest first group, minimize its bit mask under even translations and permutations, then minimize the smaller remaining mask under its stabilizer. A group of size ten or more already gives $s_0\ge118$. The full run removes both symmetry tests and the upper size cutoff. It visits all 7,141,686 partitions into three groups. Either half can be put first by translation. The size of the full output is 6,960 labelled states. Block names are immaterial.

[The cell check](check.py) reconstructs the reserved ordered pairs directly. It expands the ten orbits under all five-coordinate permutations and translations. These lift to parity-preserving maps on six bits by compensating in the deleted coordinate. It verifies all prices and compares the entire expanded set to the input in the full run.

| Excess | Labelled states |
|---:|---:|
| 0 | 1,200 |
| 4 | 240 |
| 12 | 5,520 |

Fix a least-cost direction in orbit representative form. Try each unordered pair of other positions, including all assignments of the two states to those positions. Require only disjointness of **original** cores and the displayed inequality. The surviving triples have excesses $(0,0,0)$ ten times, $(0,0,12)$ four times and $(0,4,4)$ twice.

For every triple, for each unused direction $r$ and **both** bit values the check finds four rows on that side. For each distinct pair $x,y$ of those rows the cell $(x,y^r)$ or $(y,x^r)$ is already occupied by the triple. Putting both rows in the same group would force that cell again. These 96 cliques therefore require four groups on each remaining side, giving at least $18+24=42$ active labels under the assumption of at most 39. This proves the lower bound of 40 by contradiction.

For the matching upper bound, the parties both report parities on one half of the active bits and recurse on the half where they disagree. The leaf counts are $L(1)=1$ and $L(n)=2(L(\lfloor n/2\rfloor)+L(\lceil n/2\rceil))$. The checker validates all 1,024 inputs and all 40 resulting rectangles.

## Why an ordinary signed score stops earlier

The [OpenGoat findings by ArasBacho and davidmacro](https://opengoat.com/c/pnp/t/43c290ad644a0a49195625ad90391afa3d57d31ec78dc5680f87304b515b8e96) give optimum $544/15$ for the signed cell weight relaxation. Average over even translations and coordinate permutations so that scores depend only on distance. Three separated rectangles have distance counts $(6,26,4),(5,14,6),(5,20,0)$, as checked directly. Their combination with multiplicities $15,35,1$ is $45(6,20,6)$, so a score normalized to at most one per rectangle has total at most $32\cdot51/45$. Equality follows by charging $10/30$ on neighbours and $-1/30$ elsewhere. A rectangle with $k$ neighbours contains at least $k^2$ cells and $11k-k^2\le30$.

The stronger argument uses the identification of the diagonal classes across the whole partition. [Rychkov's formula lower bounds](https://www.mathnet.ru/eng/semr478) concern formula size. The [distinction between arbitrary and recursive rectangle partitions](https://www.lab2.kuis.kyoto-u.ac.jp/~kenya/MFCS2010.pdf) matters here. The calculation puts the two integral minima at 40 for this instance. It gives no general circuit lower bound.

## Verification boundary

The [Lean modules](../../../../../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity) prove the general price change (`MirrorPrice.bound`), extraction and counting of blocks (`Split.count`, `sizes` and `square`), closure and disjointness after three-face reservation (`Split.extended`) and the clique implication (`Split.needed`). The **40-leaf upper bound** is unconditional in `ParityPrice.upper`, `leaves` and `correct`. The **lower bound** is reduced to exactly two finite statements in `ParityPriceChecks.lean`. The reduction uses `Fin 6 → Bool` and permits empty rectangles. The two remaining hypotheses quantify only over finite word partitions. Neither contains a global rectangle cover, its cardinality, or a protocol.

| Declaration | Role |
|---|---|
| `ParityPrice.OneTest` | At one direction, costs are at least 752 in the regular case, and at least 648 ordinarily and 720 after the price change in the mixed case. |
| `ParityPrice.ThreeTest` | For three regular directions with disjoint forced cells and ordered costs $a,b,c$ satisfying $a+b+2c\le3056$, every unused side has a conflict clique of four. |
| `ParityPrice.book` | From a hypothetical small partition obtain all area and price budgets. |
| `ParityPrice.Budget.cheapest` | Extract an ordered triple with the required cost under those budgets. |
| `ParityPrice.reduction` | Deduce at least 40 rectangles assuming the two checks. |
| `ParityPrice.minimum` and `protocol_minimum` | Combine the reduction with the upper bound for both integral minima. |

Lean retains the full cell weights throughout, so all costs are twice those used by the classifiers. In particular $3056=4\cdot752+48$. The finite classification and triple checks are external integer computations. The complete numerical conclusion uses those computations. From the Lean project directory run

```sh
lake build Mettapedia.Combinatorics.WitnessRigidity.ParityPriceChecks
lake env python3 -B ../../tools/witness-rigidity/replay.py MirrorPriceAudit ParityPriceAudit
```

From this directory run

```sh
c++ -O3 -std=c++20 classify.cpp -o classify
./classify | python3 -B check.py
./classify --full | python3 -B check.py
```
