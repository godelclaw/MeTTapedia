# One budget shared across several states

Suppose an offer lists a price for each of some services. A request lists the services it can use and one budget. It accepts if any listed service is available at an affordable price. For three services with two ordered prices there are 27 possible offers, including the empty one.

| Observation | Exact cost |
|---|---:|
| Worst minimum number of offers retained to preserve service at every request | 3 |
| Rank of the acceptance matrix, with one common budget | 14 |
| Rank with an independent budget for each requested service | 26 |

The first result lets a summary keep different offers for different requests. The second and third concern a linear factorization of the entire answer matrix. Their fields can be arbitrary.

## How many witnesses must survive?

Let $i$ range over finitely many states. At state $i$, local offer $a_i$ can serve local request $b_i$ when $R_i(a_i,b_i)$ holds. The price is $p_i(a_i,b_i)$ in a common preorder. A left input specifies which states are offered and their local letters. A right input specifies which states are requested, their local letters and one budget. The observable bit means some state on both lists can serve the request within that budget. This makes sense even when the feasible prices have no least member.

For each state write $w_i$ for the [priced representative count](../../..) of its local table, the worst minimum over submenus. The global count is **at most $\sum_i w_i$**, with no independence assumption on the letters used by the same side. For an individual ambient menu, one can use the local counts on just its projections. Both statements allow infinitely many possible requests.

Indeed, in a private family choose a successful state for each row at its private request and budget. Among rows assigned to the same state, the projected local rows are distinct. Their local requests with these budgets are still private. This proves the sum bound. The [general budget theorem](../../..) allows the test at a row's actual price to stand for every larger budget.

If both sides vary their local letters freely and can enable any one state by itself, the sum is attained. Place each state's maximum private family on its own singleton offers, with corresponding singleton requests. No cross-state confusion is possible. This construction needs neither multiple enabled states nor a choice of one common minimizing state across requests.

## Why rank behaves differently

Let $F$ be a family of permitted state sets closed under subsets. Take all partial offers and all partial requests with domains in $F$, and a finite price preorder $P$. For each nonempty $T\in F$ form the zero-one matrix

$$
D_T(a,(b,c)) =
\left[\forall i\in T,\ R_i(a_i,b_i)\text{ and }p_i(a_i,b_i)\le c\right].
$$

Use all full tuples of local letters $a,b$ and all $c\in P$. The rank of the global acceptance matrix is **exactly**

$$
\sum_{\varnothing\ne T\in F}\operatorname{rank} D_T.
$$

Apply [the subset incidence change of basis](../) on each side, carrying the budget with the right input. Each nonempty interaction has sign $\pm1$. Within a block one first multiplies at a common price threshold, then places the resulting matrices side by side for the different thresholds. Taking a tensor product of the full individual budget tables would allow the threshold to vary independently between states.

### The observable statistic is a join

When every local letter is feasible and $p_i$ depends only on the left letter, suppose $P$ has binary joins and a bottom element. For nonempty $T$ the contribution is the number of distinct attainable joins

$$
\left|\left\{\bigvee_{i\in T}p_i(a_i):a\text{ a full tuple}\right\}\right|.
$$

The join determines the row. Restricting budgets to the attained joins and selecting one offer for each join gives the order matrix on that finite subposet, of full rank. The formula can give a strict saving even if all the individual local price levels are distinguishable.

### All prices available

Suppose every state can offer any element of a common finite poset $P$ as its price. Each nonempty interaction contributes exactly $|P|$, even when the poset has no joins. There are only $|P|$ relevant columns. Constant tuples already give the full order matrix. With $m$ states, all subsets permitted and $q=|P|>0$, the three costs are

$$
m\,\operatorname{width}(P),\qquad q(2^m-1),\qquad (q+1)^m-1.
$$

Here the width of the price poset means the largest antichain, by [the single universal relation](../../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PricedControls.lean). A chain of prices contributes one representative per state. Incomparable prices can force several. The common-budget rank does not change.

The price bound counts retained offers. It puts no lower bound on the number of gates in a program allowed to read the entire request, store arbitrary intermediate values and choose a new representation.

[Communication protocols](protocols/) give exact deterministic, nondeterministic and unambiguous costs for this problem. With three services and two ordered prices the six accepting certificates become fourteen when each yes input needs a unique certificate.

## Verification

The [Lean modules](../../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity) use the prefix `MenuSum`.

| Modules | Results |
|---|---|
| Local, Projection | `threshold`, `subadditive`, `cost` for arbitrary local maps and finite offers |
| Isolated, Panels | `lower_cost`, `identity` for offers and queries in isolation |
| Blocks, Stack | `stack` for general local prices |
| Join, Uniform, Rank | `join_sum`, `menu`, `chain`, `rank` |

The [finite checks](../menus.py) enumerate private subfamilies directly, test the rank sum on 150 tables with partial availability, verify 1,280 instances of the join formula on the subsets of a two-element set, and compare shared and independent budgets. The rank checks use exact elimination over the rationals and the fields of orders two and three.

For prior rank lifting results see [the comparison with Pitassi and Robere and the AND composition formula](../#sources-and-scope). The main extra condition here is the shared threshold. The proof makes explicit which interactions are preserved when that threshold is part of the continuation.

Run from the Lean project directory.

```sh
lake build Mettapedia.Combinatorics.WitnessRigidity.MenuSumRank
lake env python3 -B ../../tools/witness-rigidity/replay.py MenuSumAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/networks/shared/menus.py
```
