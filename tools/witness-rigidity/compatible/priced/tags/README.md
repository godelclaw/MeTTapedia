# When can groups of continuations be priced separately?

Suppose a continuation first discloses a tag $i$, such as the colour of a marked vertex. A single witness may serve multiple tags. How much does it cost to maintain a separate summary for each tag instead of one summary for the whole table?

Let $R_i(w,x)$ mean $R(w,x)$ and $\mathrm{tag}(x)=i$. Use a finite set of tags and a finite universe $T$ of witnesses. Say that **restrictions are available** if every nonempty $R_i(w,-)$ for $w\in T$ is itself $R(v,-)$ for some $v\in T$. For example, the option to pin a marked vertex to any one colour makes the restrictions available when this pin leaves all other constraints unchanged. The original witness and its restriction may have different prices. Several witnesses may have the same restriction.

For a nonempty preorder $P$, write $B_P(R)$ for the largest [width](..) over assignments $T\to P$. Each assignment stays fixed across continuations. Width takes the worst offer contained in $T$, then the smallest suboffer that preserves every continuation and budget test.

**The exact uniform factor is the largest antichain size of $P$.** More precisely, for integers $r\ge 0$, $s>0$ the inequality

$$
s\sum_i B_P(R_i)\ \le\ r B_P(R)
$$

holds for all finite tables with restrictions available if and only if every finite antichain in $P$ has at most $\lfloor r/s\rfloor$ elements. The upper bound even allows infinitely many continuations. In all cases $B_P(R)\le\sum_i B_P(R_i)$. Thus equality holds universally exactly for total preorders. This gives additivity for induced matchings, for triangular patterns with any fixed number of price blocks, and for half-induced matchings.

## How collisions measure the loss

For the easy inequality take the union of separate representatives of the same offer. For the other direction choose an optimal price assignment and a maximum private family in each group. Each selected row has a test accepting it and excluding any competing selected row at equal or lower price.

1. Choose one witness realizing each selected restriction. Two selected rows mapping to the same witness belong to the same tag since their common restriction is nonempty. Their prices are incomparable, since either comparison would defeat privacy at one of their tests.
2. Keep one selected row for every different realizing witness. Give the witness that row's price. These assignments extend arbitrarily to the rest of $T$. The private tests still work within each group. Tests from different groups see disjoint supports.
3. For an antichain bound $a$, at most $a$ selected rows map to any one witness. Hence the separate total is at most $a$ times the joint width.

Conversely, given $n$ incomparable prices, take $m$ singleton columns, a row supported on each singleton, and $n$ additional rows supported on every column. Each group can force the $n$ shared rows, whereas the joint width is at most $n+m$. If $ns>r$, choosing $m=nr+1$ violates the proposed inequality. Even three rows on two columns suffice to refute universal additivity with two incomparable prices. Repeated support can carry real information under a partial order.

## Prices fixed in advance

For a specified price function $p(w,x)$, separate widths still bound joint width from above. Equality follows if restrictions can be realized by maps $\pi_i:T\to T$ which reflect price comparisons. At every $x$ accepting both $w,v$ in group $i$ we require

$$
p(\pi_i v,x)\le p(\pi_i w,x)\quad\Longrightarrow\quad p(v,x)\le p(w,x).
$$

This prevents new competitors in the private tests. It allows context-dependent prices and ties. Equality can hold without reflection. On two columns take two universal rows of costs one and two, and a cost-zero singleton row on each column. The singletons force width two, also the sum of the two one-column widths. Both universal rows must restrict to the same singleton in each group, losing their strict price distinction.

**The loss can be unbounded even for fixed integer prices.** Take $m>0$ tags with test indices $0,\ldots,k$ in each. For $0\le j\le k$ a global row accepts the initial segment through $j$ in every tag and costs $j$. Its local copy in a single tag costs $2k+1-j$.

| Quantity | Exact value |
|---|---:|
| Width of one group at the specified prices | $k+1$ |
| Sum over groups | $m(k+1)$ |
| Joint width at these prices | $m+k$ |
| Joint maximum over $d\ge1$ ordered levels | $m\min(d,k+1)$ |
| Rank of any matrix with this support over any field | $m(k+1)$ |

The global rows force all $k+1$ levels in each group. Jointly we can take the first $k$ global rows and the last local row in each tag. No private family can use two local rows of the same tag because the larger support costs less. The last global row excludes every local row from a private family. For $d$ levels, one group admits at most one row per level and at most one per column, attained by a prefix of the global rows. With $k+1$ levels the optimized triangular pattern has full column size, proving the rank assertion.

## Rank and row count

For any finite matrix over a field, zero out the columns outside each tag to form its pieces. The original row space lies in the direct sum of the piece row spaces, by splitting each row. Hence rank is at most the sum of the piece ranks. Equality holds precisely when every restricted row lies in the original span. Available restrictions imply this for the zero-one table.

For the number $D$ of distinct nonempty rows, with $D_i$ the corresponding counts in the pieces,

$$
\sum_i D_i\ \le\ D,\qquad D+1\ \le\ \prod_i(D_i+1).
$$

The first bound assumes restrictions are available. It counts disjoint sets of nonempty rows and is tight precisely when every active row meets one tag. The second always holds by projecting each row, including a formal zero row, to its tuple of restrictions. Equality means every such tuple occurs. All nonempty subsets of $m$ singleton columns achieve $2^m-1$ distinct rows even though rank and constant-price width are both $m$.

Without available restrictions, rank additivity and constant-price width additivity are independent. Rows $11,10$ have full rank but width one. Conversely take two triples of columns. In each place the rows $110,101$ extended by zeros. Add a fifth row $011$ on both triples simultaneously. The four localized rows give width four, the sum of the two piece widths. Over $\mathbb F_3$ each piece has rank three while the whole table has rank five. Over $\mathbb F_2$ the whole table has rank four and rank adds.

## Comparison and scope

[Groenland et al.](https://arxiv.org/abs/2312.03859) study representatives and the induced and half-induced matching parameters. [Bodlaender et al.](https://arxiv.org/abs/1211.1505) preserve minimum weights for future connectivity queries by rank-based methods. The result here asks for the precise loss from separate optimization with shared rows, arbitrary price orders and available restrictions. The row-space argument uses ordinary direct sums. The width bounds concern retention of actual witnesses. A computation allowed to synthesize a fresh witness from an arbitrary encoding need not retain one of these rows. There is no general circuit lower bound here.

## Verification

The Lean modules live in [WitnessRigidity](../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity). Dependencies run from `PricedPatterns` through `TaggedWitnessWidth` and `TaggedWitnessSum` to the row-space results and `TaggedWitnessPins`. The optimized problem goes through `TaggedWitnessMaximum`, `TaggedWitnessCombine` and `TaggedWitnessAntichain` to [the sharp equivalence](../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TaggedWitnessSharp.lean). The finite counts are in `TaggedWitnessCount` and `TaggedWitnessProduct`. The nested examples run from `TaggedChainRows` through `TaggedChainCollapse` and `TaggedChainLevels` to `TaggedChainRank`.

The [independent check](tags.py) enumerates all 330 four-row tables on three labelled columns up to row order, including zero and duplicate rows. For the split into a pair and a singleton, 88 contain every nonempty restriction. Among these tables and five price systems there are 34 table and price combinations with strict optimized loss, all with incomparable prices. The check computes minimum suboffers directly from unions of served column and budget pairs. It also checks 12 nested examples, 12 families with universal rows, and the two rank controls.

Run from the Lean project directory. The [partition audit](../../../TaggedWitnessAudit.lean) names 48 results and the [nested example audit](../../../TaggedChainAudit.lean) names 13.

```sh
lake build Mettapedia.Combinatorics.WitnessRigidity.TaggedWitnessProduct Mettapedia.Combinatorics.WitnessRigidity.TaggedChainRank
lake env python3 -B ../../tools/witness-rigidity/replay.py TaggedWitnessAudit TaggedChainAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/tags/tags.py
```
