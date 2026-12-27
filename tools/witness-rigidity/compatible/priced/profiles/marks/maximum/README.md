# Two prices give the sharp ratio at every size

In the [proper three-colouring cut](..), every left vertex is a private leaf and each right vertex has at least one leaf. Right edges are arbitrary. Let $n$ count all vertices, $N$ just the right vertices, $k$ the right vertices with two or more leaves (the marks), and $u=N-k$. Colours are labelled. Assume the number of distinct nonzero rows reaches the ceiling

$$D=3^N 2^k.$$

This says every possible nonempty local list assignment gives a distinct, feasible global row. It is a substantive restriction on the right graph. The [full-row criterion](..) says every component is a tree with at most one mark or is unmarked with a single even cycle.

Let $B_L$ be the maximum [representative width](../../..) over fixed row prices drawn from a nontrivial linear order $L$. In particular $B_2$ uses just two prices. A row is indispensable if it has a continuation that rejects all other rows in the offer at equal or lower price. The largest number of simultaneously indispensable rows equals the width. Let $r_K$ denote the ordinary matrix rank over $K$.

## Exact maxima

Write $n=3q+j$ with $0\le j<3$. The [maximum theorem](../../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/LeafExtremumMaximum.lean) gives the following table for the entire class above, allowing arbitrary sizes of the two sides. There is no example at $n=1$.

| $j$ | Maximum $D/B_L$ | Maximum $D/r_K$ |
|---:|---:|---:|
| 0 | $2^q$ | $2^q$ |
| 1 | $(9/8)2^q$ | $(9/8)2^q$ |
| 2 | $(3/2)2^q$ | $(3/2)2^q$ |

There are two exceptions in the rank column, both outside characteristic two. The maxima are 1 at $n=2$ and 2 at $n=4$.

For the common formula, equality in the width column or in characteristic two holds exactly when $u\le 2$ and $n=3k+2u$. Equivalently, at most two right sites are unmarked and each mark has exactly two leaves. For equality in the common formula over other fields, every right component must also contain a mark. These [equivalences](../../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/LeafExtremumClassification.lean) concern a given cut satisfying the full-row hypothesis.

To attain the bounds, write $n=3k+2u$ with $u\in\{0,1,2\}$. Take $k$ marks with two leaves each, and $u$ other sites with one leaf each. If $k>0$, join all unmarked sites to the same mark by right edges. Use no other right edges. If $k=0$ the two nonempty examples have size 2 or 4 and attain the width and binary bounds. At size 4 outside characteristic two use one centre with three leaves. See the [constructions](../../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/LeafExtremumExamples.lean) and [exception proofs](../../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/LeafExtremumSmall.lean).

## Where a second price earns its keep

On a square with one leaf per site, $n=8$, $D=81$ and the table gives 6. With tied prices the largest identity minor has order 13, so the ratio is $81/13>6$. Two prices give 15 indispensable rows and reduce the ratio to $81/15<6$.

Here is a [certificate](../../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TwoPriceSquare.lean) in cyclic order. Each query is the sequence of colours excluded by the four leaves. Each reply is a proper right word. Pair entries by position within each line.

| Price | Queries | Replies |
|---|---|---|
| Low | 0000 0002 0011 0012 0211 | 1212 1210 1202 2101 1020 |
| Low | 1001 1002 1111 1201 1211 | 0212 0121 0202 2010 0102 |
| High | 1202 2200 2202 2112 2212 | 2021 1012 1010 0201 0101 |

Each reply accepts its own query and rejects all other queries at equal or lower price. Lean checks the table and transports it to any four-cycle in the pruned graph. The upper bound of 15 follows from the [binary rank criterion](..) since this graph has a cycle and the general ceiling is 16. The tied upper bound of 13 uses the independent exhaustive check in [extremal.py](../extremal.py).

### One square suffices

Write $M(n)$ for the common formula, and $H(n)=8M(n)$. We show $D\le M(n) B_2$. The [price comparison](../../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TwoPriceRatio.lean) gives $B_2\le B_L\le r_K$. Direct comparison of the nine residue pairs gives $M(a)M(b)\le M(a+b)$. Also $M$ is strictly increasing and $M(a+3)=2M(a)$.

First consider an unmarked graph with $u$ sites. Its $3^u$ rows require a minor of size at least $3^u/M(2u)$ to prove the desired bound.

* Without square components in the pruned graph, use tied prices. Restore leaves with two choices each. The [cycle construction](..#two-ways-around-the-same-cycle) gives at least $3\cdot 2^{m-2}$ choices for an even cycle of length $m\ge6$. This strictly exceeds $3^m/M(2m)$, by the cases 6, 7 and 8 and growth by three sites. Independent tied minors multiply. If only leaves are restored, equality requires $u\le2$ since three singles cost less than two stars in the comparison $M(2)^3<M(6)$.
* If there is a square in the pruned graph, use the two prices on **one** square. Give the other components tied prices. Each copy of a row inherits its price when other components are added or a leaf is restored. The [extension lemmas](../../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TwoPriceExtension.lean) preserve the private continuations. The fourth power of the resulting size is at least $15^4 13^{u-4}$ by the tied estimate on the remainder and $2^4>13$ for restored leaves. This is strictly sufficient because

$$
(13\cdot8\cdot3^u)^4 < H(2u)^4 15^4 13^u .
$$

Check $u=0,1,2$ and advance by three. The two sides grow by $27^4$ and $4^4 13^3$, respectively. This is the [rounding estimate](../../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TwoPriceEstimate.lean). Pricing two independent squares separately could introduce more price levels. The estimate avoids that issue.

Restore marked tree components. An isolated mark gives three choices and contributes a factor of six to $D$, using at least three vertices. Each restored unmarked site gives two choices and contributes a factor of three to $D$, using two vertices. The [equality argument](../../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TwoPriceEquality.lean) propagates tightness back through products. Surplus leaves give strict inequality by strict increase of $M$.

With at most two unmarked sites and no surplus leaves the right graph must be a forest. Tied width already attains $3^k2^u$, the binary rank ceiling. Outside characteristic two rank is the number of proper right colourings. It equals this ceiling when every component is marked. Otherwise [add a mark](../../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/LeafExtremumRoots.lean) to a previously unmarked component. The colouring count stays fixed while the binary ceiling increases by a factor $3/2$ and is attained for the new marking. This proves strictness for the original marking.

## Comparison and scope

[Groenland et al.](https://arxiv.org/abs/2312.03859) relate representative sets to induced matchings and triangular submatrices to asymptotic induced matching bounds. Here the number of price levels is fixed before the graph size grows. The two-block certificate yields the same extremal formula as arbitrary ordered palettes and binary rank. Their values can differ on a fixed graph.

The [OpenGoat question](https://opengoat.com/c/pnp/t/6c6d1779a01cdee1298eacb0652e41758447cdd13517201a4f23ebd21b29aa0f) permits cuts outside this class. These formulas coincide with the [unrestricted census](../../gap) for sizes 2 through 9. Already at size 20, a [cut with fewer distinct rows](../..) beats the formula. Thus any argument reducing that question to the stated class would need to account for the loss in the ratio. This result measures witnesses at a prescribed cut. It gives no general circuit lower bound.

## Verification

The [independent control](../two_prices.py) compares binary and ternary elimination with the predictions on 3,364 full-row graph and mark configurations through five right sites. It allows surplus leaves through 15 total vertices. The common formula is attained in 398 cases over the binary field and 253 over the ternary field. The census includes an extremizer for each attainable size through 15 in both fields. On the square it tries every 15-column set. Of 400 that permit some triangular ordering, 244 work in two price blocks, including 72 that peel in blocks of ten and five.

The [TwoPrice audit](../../../../../TwoPriceAudit.lean) covers 33 results and the [LeafExtremum audit](../../../../../LeafExtremumAudit.lean) covers 29. Run from the Lean project directory.

```sh
lake build Mettapedia.Combinatorics.WitnessRigidity.LeafExtremumMaximum
lake env python3 -B ../../tools/witness-rigidity/replay.py TwoPriceAudit LeafExtremumAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/profiles/marks/extremal.py
python3 -B ../../tools/witness-rigidity/compatible/priced/profiles/marks/two_prices.py
```
