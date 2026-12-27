# Colouring cuts with one or more private leaves at every site

Let $H$ be a simple graph on the $N$ right vertices. Each left vertex is a leaf with one right neighbour and each right vertex has at least one such leaf. Write $A$ for the right vertices with two or more leaves and $k=|A|$. Call these the marked vertices. Let $Z$ count the proper three-colourings of $H$, with labelled colours.

Use all left colour words as rows and all right words as columns. A one means the combined colouring is proper. Write $D$ for the number of distinct nonzero rows, $r_K$ for rank over a field $K$, and $W_p$ for [representative width](../..) with a fixed linearly ordered price on each row. This is the worst over all offers of the minimum number of retained rows preserving every continuation and budget test. Write $W_0$ for tied prices.

## Two exact thresholds

| Quantity | Upper bound | Necessary and sufficient condition for equality |
|---|---:|---|
| $D$ | $3^N 2^k$ | Every component is a tree with at most one mark or is unmarked with exactly one cycle of even length |
| $r_K$ in characteristic two | $3^k 2^{N-k}$ | Every component is a tree with at most one mark |
| $W_p$ for any particular fixed ordered prices, including ties | $3^k 2^{N-k}$ | Every component is a tree with at most one mark |
| $r_K$ outside characteristic two | $Z$ | Always |

The ordered-width statement applies to each assignment separately. The same criterion therefore works for every nonempty palette of ordered prices and every optimized number of price levels.

If a set $S$ of extra sites makes $A\cup S$ meet every component, then

$$
(2/3)^{|S|} Z \ \le\ W_0\ \le\ W_p\ \le\ r_K\ \le\ Z
$$

over **every** field. Thus one mark in each component, even in a graph with many cycles, makes every quantity in this display equal to $Z$. In particular, if every tree has exactly one mark and there are no other components, then

$$
D=3^N 2^k,\qquad W_0=W_p=r_K=Z=3^k2^{N-k},
\qquad D/r_K=2^k(3/2)^{N-k}.
$$

This explains the trees attaining the [small maxima](../gap) at 3 and 5 through 9 vertices. The formula requires only the multiplicity threshold at two leaves. Extra leaves still increase the total number of vertices.

## Which distinctions survive?

A single leaf excludes one colour. At a mark, two leaves can exclude two colours and hence force the third. The possible nonempty local lists are all three pairs, with all three singletons also available at a mark. Additional leaves can duplicate a restriction or give an empty row. The [table restriction lemmas](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TableRestrictionMaps.lean) permit repeated rows and columns and zero padding. Restriction in both directions preserves $D$, rank, induced matchings and the entire optimized ordered-price spectrum. Distinct prices on identical rows can matter for a partial order, as in the [antichain bound](../../tags).

All $3^N2^k$ list assignments give different nonempty rows exactly when they are all feasible and the original lists can be recovered from their solution sets. Two independent conditions suffice.

* The unmarked problem on the same graph must already have this property. By the [pair-list classification](../recovery) this says that each component has at most one cycle and each cycle is even.
* A marked component can have neither another mark nor a cycle. On a simple path the internal pairs can exclude a prescribed starting colour together with some terminal colour. Two marks can then force this forbidden pair. On a cycle through a mark, two or more internal sites let us forbid a prescribed return to the same colour. If a path runs from the mark into a cycle, let the path forbid one colour at the junction, the cycle a second, and the junction list the third.

For the converse, prune an unmarked vertex of degree at most one or an isolated mark. The remaining graph with no such move has no marks. Indeed, from a surviving mark a walk avoiding immediate reversal must encounter another mark or repeat a vertex. The formal equivalence uses reachability and subgraphs of minimum degree two in [MarkedListsComponents](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/MarkedListsComponents.lean). Restore the deleted sites in reverse order. Every old solution extends. For a leaf the old neighbour excludes at most one colour. The three pairs still have three different intersections with the available colours. At an isolated mark all six choices are distinguishable. Projection recovers the old solution set, so all previous distinctions survive.

The argument also gives a separate feasibility result. Every mixed list assignment is feasible exactly when every all-pair assignment is feasible and each marked component is a tree with one mark.

## Splitting a column into its tag and its remaining letters

Fix **any** permitted set of colour words $P$, including non-graph constraints. The letters on the marks form a tag $c$. Write $P_c$ for the remaining words which extend $c$ into $P$. The residual table for this group tests $P_c$ and one exclusion per remaining site.

Every nonempty restriction of a row to a tag is a row of the whole table. Simply force the marked letters to be $c$. By the [partition theorem](../../tags), ordinary rank, $W_0$ and the optimum at each ordered palette all equal the respective sums over the residual tables. This is the point at which the ability to impose a specific colour has a mathematical effect.

In characteristic two, the [cube basis](../forests) bounds each rank by $2^{N-k}$. Equality in the sum requires equality for all $3^k$ tags. Equivalently, on each $P_c$ the values determine every function on the ternary cube whose three values along each coordinate sum to zero. This condition forces every remaining pair-list assignment to be feasible, since otherwise a nonzero product of exclusion indicators would vanish on $P_c$.

For proper colourings this forces feasibility for every precolouring of the marks and pair lists elsewhere. Hence no mark can see a cycle or another mark. Full rank also forces the unmarked induced graph to be a forest. Its proper colourings contain each $P_c$, so they still determine every such function. The [unmarked binary criterion](../forests) applies. Conversely remove unmarked leaves and isolated marks from a forest with at most one mark per component. Reversing the removals builds an identity minor. An isolated mark gives three choices and a leaf gives two. This yields $3^k2^{N-k}$ even at constant price. The usual triangular rank bound sandwiches every ordered price width.

Outside characteristic two the all-pair rows already span all functions on the allowed columns, by tensoring the inverse of the three-by-three inequality matrix. Extra rows preserve this rank.

## Exposure with some free sites

At each extra site in $S$, discard the least total weight among the three colour classes. This retains at least two thirds of any given nonnegative integer weight at each step. On the retained words a pair list can now distinguish the two remaining letters. At marked sites pin the desired letters directly. Once a neighbour is fixed, at most two letters remain possible at the next site. A pair list distinguishes them. Reaching every site yields an identity minor on the retained words. The proof works for arbitrary subsets of proper colourings and for the more general adaptive [exposure rule](../forests).

A mark in each component is sufficient to isolate every proper word. It is not necessary. On the unmarked diamond, the two nonadjacent vertices have the same colour in every proper word. Two different pair lists force their common colour. The remaining two vertices each have two possibilities, so one pair list at each suffices to isolate the target. Conversely, in an unmarked connected bipartite graph with at least one edge, a given two-colour word cannot be isolated. Either a list permits a switch at one vertex to the unused colour or all lists consist of the two colours and the global swap survives.

## Comparison and scope

[Erdős, Rubin and Taylor](https://old.renyi.hu/~p_erdos/1980-07.pdf) study feasibility for lists of prescribed sizes. [Ganjali et al.](https://yuba.stanford.edu/~yganjali/research/publications/Uniquely-2-list-colorable-graphs.pdf) ask whether some list assignment yields a unique colouring and study palette size. Here full row count requires all permitted assignments to give distinct nonempty solution sets. Full column isolation asks for a separate list assignment for every prescribed proper word. These are different quantifiers. The split by a mark uses direct sums and [matrix representatives](https://arxiv.org/abs/2312.03859).

All results concern one cut, with witnesses restricted to actual rows. They do not bound an unrestricted circuit that may change the cut or synthesize new summaries.

## Verification

The [independent census](marked.py) tests all 33,867 labelled graph and mark configurations on zero through five right vertices. It counts solution sets, eliminates binary vectors, checks singleton rows, and classifies components by their edge surplus and bipartiteness. Of these configurations 3,374 are universally feasible, 3,364 reach the distinct-row ceiling, and 3,271 reach the binary-rank ceiling. In 271 cases $Z>0$ and all $Z$ singleton rows occur despite a component with no mark. The script also compares 150 actual leaf tables through three right vertices with the list predictions, including three leaves per mark.

| Lean dependency | Checked results |
|---|---|
| [MarkedLists](../../../../MarkedListsAudit.lean) | 41 on extensions, pruning, walk obstructions and connected components |
| [TableRestriction](../../../../TableRestrictionAudit.lean) | 17 on zero padding, restriction, repetition and price comparisons |
| [MarkedTable](../../../../MarkedTableAudit.lean) | 41 on multiplicities, projection and the simultaneous interpolation criterion |
| [MarkedWidth](../../../../MarkedWidthAudit.lean) | 38 on identity minors, rank, price thresholds and weighted exposure |

Run from the Lean project directory.

```sh
lake build Mettapedia.Combinatorics.WitnessRigidity.MarkedListsComponents Mettapedia.Combinatorics.WitnessRigidity.MarkedWidthAll
lake env python3 -B ../../tools/witness-rigidity/replay.py MarkedListsAudit TableRestrictionAudit MarkedTableAudit MarkedWidthAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/profiles/marks/marked.py
```
