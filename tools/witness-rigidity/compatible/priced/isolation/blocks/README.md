# The exact price of forcing isolation to disclose a budget test

A menu $s$ contains finitely many witnesses. In context $x$, a witness $w$ may be usable and has price $p(w,x)$ in any preorder. A budget test $(x,b)$ asks whether some usable witness in $s$ costs at most $b$. A subfamily represents $s$ when it preserves every such answer.

Suppose each of $M$ points can hold a permitted group of witnesses from $s$. Empty groups are permitted. For any test, mark as solutions one common point $d$ and every point whose group passes. There are $K>0$ fixed filters. An index succeeds when its filter contains exactly one solution.

**Question.** After seeing the filters, can we place the groups and choose $d$ once, so that for every test and every successful index, membership of $d$ in the filter means precisely that the test failed?

**Theorem.** This is possible against every list of $K$ filters if and only if there are $m$ permitted groups whose union represents $s$ and

$$
K m < M .
$$

The permission rule can restrict the combinations of witnesses packed together in any way. Prices may depend on the context. No total order, cancellation, numeric prices or bound on the number of contexts is required.

## Why this is exact

For one fixed placement, a filter containing $d$ succeeds exactly when its other points all fail the test. Thus those other points must collectively preserve every passing test. On a failing test the only solution is $d$, so an index omitting $d$ cannot succeed. This proves an equivalence with simultaneous representation inside every incident filter, even if some tests have no successful index. Existence of successful indices is a separate validity hypothesis.

Given a cover by $m>0$ groups, use [the exact post-choice threshold](../post/README.md) to place every group in every incident filter away from $d$. For $m=0$ place empty groups everywhere. Conversely, split the $M>0$ points as evenly as possible into $K$ filters. Whichever part contains $d$ has at most $\lfloor(M-1)/K\rfloor$ other points. Their contents must represent the menu. If $M=0$ there is no possible $d$.

The proof connects the [representative family interface](../../README.md) to a constraint on all successful isolation answers. For comparison, [Groenland et al.](https://arxiv.org/abs/2312.03859) relate induced matchings under powers to state counts for a dynamic program. The quantity here is the number of permitted groups needed for **one** menu. Taking a worst case over its submenus brings the private continuation invariant back into the statement.

## When each point holds at most b witnesses

If any group of at most $b>0$ witnesses is permitted, and $\tau$ is the smallest representative size, then the least $m$ equals $\lceil\tau/b\rceil$. Partition a smallest representative family into groups. Conversely the union of $m$ such groups has at most $mb$ members. Uniformly over all submenus, replace $\tau$ by the maximum size of a family with private continuations at its own prices. This is exactly [Priced](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/Priced.lean)'s width. Each submenu gets its own placement.

Restrictions on which witnesses may be combined can break the division rule. Take three witnesses with two contexts. Only the first witness passes the first context and only the third passes the second. If singletons and the pair of the first two witnesses are permitted, the maximum group size is two but two groups are required.

For binary point spaces and a fixed nonempty cover, [four affine pieces with bounded edits](../post/README.md#the-same-threshold-with-short-descriptions) suffice to recognize each group. This controls the cost of the placement description. It leaves the cost of testing each group's contents explicit.

## Verification

[PricedIsolation](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PricedIsolation.lean) proves the per-column characterization. [PricedBlocks](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PricedBlocks.lean) moves between a placement and a group cover. [PricedCapacity](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PricedCapacity.lean) proves the exact equivalence. [PricedGrouping](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PricedGrouping.lean) proves the size restriction and the hereditary statement, including the zero-capacity case without division. [PricedEdited](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PricedEdited.lean) realizes a chosen cover on the Boolean cube.

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.PricedEdited
lake env python3 -B ../../tools/witness-rigidity/replay.py PricedEditedAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/blocks/groups.py
~~~

The control evaluates exact-one success directly on 7,507,152 placement and column pairs and compares the universal statement on 34,224 lists. It includes incomparable prices, context-dependent prices, an infeasible menu and a permission rule that prevents optimal grouping.

## Directed certificates and a normal form

Let $X$ be a partially ordered input space. Declare $x$ bad exactly if it lies above some generator in a fixed finite set $s$. Assume some input is good. The minimal generators $B$ form the unique least representative subfamily, using the order as continuation relation and constant price.

Keep a common witness $d$. For every other witness require two properties.

* It can certify only bad inputs.
* Any two inputs it certifies have a common lower bound that it also certifies.

This second condition is downward directedness of each nonempty support. It allows nonmonotone supports. For example, among subsets of four elements, the bit masks $\{1,7,11\}$ have a common minimum but omit the intersection of 7 and 11.

**For each individual list and fixed $d$**, there is a directed certificate system with some Boolean decoder on all successful indices if and only if there is a partial labeling by $B$ that places every name in each column containing $d$, away from $d$. The new system can just accept the entire principal up-set of each name, and decode by membership of $d$. Only existence of a decoder is preserved. The set of successful indices may change.

Indeed, good inputs have only the common witness. If an incident column lacks another solution to a minimal violation, its index succeeds on both sides. A witness shared by two minimal violations would supply a bad input below both, forcing equality. These are precisely the two facts needed to extract the partial labeling. In reverse, every bad input dominates a minimal violation. The name of that violation supplies another solution in each incident column.

Consequently, when $B$ is nonempty, feasibility against **every** $K$-column list is equivalent to $K|B|<M$. Allowing an arbitrary decoder and arbitrary directed supports gains nothing over one name per point. If one drops directedness, the set of all nonempty subsets of two elements can share a certificate. On two points, with the full set as the only filter, that single extra certificate suffices for decoding. A directed system requires two extras. The full filter alone is invalid as a selector list for that example, illustrating why decoding and validity are separate.

### Boolean inputs

For a proper increasing bad predicate, every minimal violation is a nonempty conjunction of coordinates. Put its name in precisely those rows. This is the usual minimal monotone DNF viewed by input coordinate. Every equivalent incidence table must contain those same columns up to an injective renaming. Evaluating a minimal violation forces some active name, and the support of that name must be the full violation by minimality. Thus all row sizes are simultaneously minimal.

On $n$ witness bits, the exact universal threshold $K|B|<2^n$ still holds with this single table and succinct [edited labels](../post/README.md#the-same-threshold-with-short-descriptions), using the all-zero input as the good control. A blank never enables any conjunction. The conclusion concerns the existence of an encoding after the list is fixed. It supplies neither a uniform algorithm to find it nor a lower bound against all read-once formulas.

[IsolationBasis](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/IsolationBasis.lean), [IsolationDirected](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/IsolationDirected.lean) and [IsolationPrincipal](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/IsolationPrincipal.lean) prove the order-theoretic statement. [IsolationRows](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/IsolationRows.lean), [IsolationMinimal](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/IsolationMinimal.lean), [IsolationBlank](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/IsolationBlank.lean) and [IsolationNormal](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/IsolationNormal.lean) prove the Boolean normal form, row optimality and exact succinct threshold.

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.IsolationNormal
lake env python3 -B ../../tools/witness-rigidity/replay.py IsolationNormalAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/blocks/principal.py
~~~

The control checks 22 predicates from 134 tables, enumerates 467,878 directed support assignments and compares every successful index on 29,004 lists. It also checks the example where directedness fails.

## Exact threshold in physical prefix formulas

Fix a proper increasing violation predicate on $v$ varying bits with $q>0$ minimal violations. Suppose no coordinate belongs to more than 100 of them. Use the [ordinary prefix representation](../README.md) with $n$ witness bits, arbitrary injective symbol headers and at least the following number of slots.

$$
\operatorname{editSlots}(v,n,\lceil\log_2 q\rceil)
$$

**Equivalence.** For every list of $K$ filters one can encode all inputs into well-formed satisfiable formulas, using each varying bit at most once, with a common witness, directed supports and a decoder for every successful index, exactly when $Kq<2^n$. The encoding and decoder may depend on the list. The reverse direction bounds any such encoding, even if it uses more slots. Validity is a separate condition. The strict converse quantifies over all filter lists, including ones that fail validity.

For a symmetric bipartite graph of maximum degree 100 with at least one edge, take the bad inputs to be those containing an edge. Then $q$ is exactly the undirected edge count. Counting endpoint vectors gives a bijection of directed arcs with minimal violations tagged by the side of their first endpoint. Row minimality bounds the size at each vertex by its degree.

### Consequence for selectors

There is a constant $D>0$ such that for every sufficiently large even $v$, every $n$ and every list with $50vK<2^n$, taking at least $\operatorname{editSlots}(v,n,\lceil\log_2(100v)\rceil)$ slots suffices for both conclusions below.

* Some distribution on uniquely satisfiable well-formed descriptions bounds the probability of a cheap answer by $\exp(-v/D)$ simultaneously for all reliable partial deterministic selectors with at most $2^{\lfloor v/D\rfloor}$ states. Reliability requires correctness whenever an index is returned on a promised input, even over budget. The distribution may depend on the list.
* Every deterministic selector answering within budget on every satisfiable well-formed input needs strictly more than $2^{\lfloor v/D\rfloor}$ states.

A cheap answer retests at most $\lfloor v/95\rfloor$ distinct physical bit positions, each arbitrarily many times. The actual input length can be much larger than $v$. The argument uses [resistant graphs](../advice/README.md) and post-choice of witnesses. It does not give a single distribution for all lists at this threshold. On smaller lists one can use the separate simultaneous law.

[PrefixFour](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PrefixFour.lean) and [PrefixEdit](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PrefixEdit.lean) check the size of the tests, including exclusions to prevent double activation. [IsolationEdgeSet](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/IsolationEdgeSet.lean) and [IsolationEdgeCount](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/IsolationEdgeCount.lean) count the necessary edge names. [AdviceEdits](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AdviceEdits.lean) and [AdviceNormal](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AdviceNormal.lean) prove the physical equivalences. [AdviceDirected](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AdviceDirected.lean), [AdviceForest](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AdviceForest.lean) and [AdviceEdgeLaw](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AdviceEdgeLaw.lean) give the distributional and deterministic results.

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.AdviceEdgeLaw
lake env python3 -B ../../tools/witness-rigidity/replay.py AdviceEdgeLawAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/blocks/edges.py
~~~

The control checks two-column lists on eight points. All 65,536 admit the three required labels for a four-vertex path. At four labels exactly 70 lists fail, the ordered partitions into two four-point sets. A separate prefix evaluator checks 5,632 formula and witness pairs with partial labels, sampling both active and inactive assignments. It checks all successful indices and includes a three-filter list valid for a particular matching template. If no column contains the common witness, decoding alone does not force any additional solution on a bad input.

## Validity and the remaining interval

For an individual list with $Kq\le 2^n$, where $q\ge2$ counts the minimal violations, directed decoding in the same prefix capacity fails **exactly** for [partitions at equality](../post/README.md#classification-at-equality). Such a list cannot be valid. Indeed every prescribed set of at most $a$ assignments is expressible in $1+a(2+3n)$ slots by a disjunction of point tests. So validity forces the filters to isolate a member of each nonempty set of size at most $a$ whenever these slots fit. This is the selective family condition studied in [broadcasting](https://scholars.lib.ntu.edu.tw/entities/publication/eb436f63-f305-43c2-a7c6-a6e5b99a4ec7). Here the case $a=2$ separates all membership signatures. In contrast, the demand to realize every name in each column through a chosen point after deletion is a [polychromatic coloring](https://people.maths.ox.ac.uk/~scott/Papers/coveringsjournal.pdf) condition on those residual columns.

This extends the selector bound to $Kq=2^n$ on the same resistant graph when there are at least two edges. A selector itself certifies pair validity by executing on the corresponding formulas. For the uniform sufficient condition using $50v$ in place of $q$, equality is arithmetically impossible for positive $v,K$ since $50$ has an odd prime factor. The useful boundary statement uses the actual edge count or the general minimal-violation count.

For the converse, let $B$ bound the number of physical description bits. A universal list for validity costs at most

$$
L=8(n+2)(B+1)
$$

columns. Append it to a partition into $K-L$ sets of size at most $q$. The resulting list has exactly $K$ entries and defeats every directed decoder for every proper violation family with at least $q$ minimal violations. No choice of the common point avoids all the small columns.

Writing $E$ for the existence of a directed encoding for **every valid list of at most $K$ filters**, the two results give

$$
Kq\le 2^n \quad\Longrightarrow\quad E
\quad\Longrightarrow\quad (K-L)_+ q < 2^n.
$$

When $2L\le K$ this confines the uncertainty to $2^n<Kq<2^{n+1}$ at fixed dimensions. The condition holds for $K=B^d$, $d\ge2$ and $32(n+2)\le B$. The converse rules out this particular transfer. It gives no upper bound for computing the selector. The two dimensions $B$ and $n$ must be checked together if the encoding changes.

[IsolationSmallSets](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/IsolationSmallSets.lean) and [PrefixSmallSets](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PrefixSmallSets.lean) supply the exact-one and realizability lemmas. [AdvicePair](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AdvicePair.lean) and [AdviceValid](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AdviceValid.lean) prove the fixed-list classification and the graph bound. [AdviceNecessary](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AdviceNecessary.lean) and [AdviceInterval](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AdviceInterval.lean) establish the converse and the numerical interval.

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.AdviceInterval
lake env python3 -B ../../tools/witness-rigidity/replay.py AdviceIntervalAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/blocks/valid.py
~~~

The control checks 5,040 lists valid on singletons and pairs, 5,040 extensions of a partition and 5,520 numerical instances. The small examples check pair validity separately from full formula validity.
