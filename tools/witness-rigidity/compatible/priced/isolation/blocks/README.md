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
