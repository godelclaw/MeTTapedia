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
