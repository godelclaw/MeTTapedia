# Exact decompositions at fixed prices

A witness that can be isolated up to ambiguity $r$ can be placed in one of $r$ families with no ambiguity. All the families use the original price order. There is also a weighted version that preserves every individual demand.

## Statement

Let $S$ be a finite set of rows. A continuation $x$ accepts some of them according to $R(y,x)$, and each incident pair has a price $p(y,x)$ in any preorder. A test at threshold $a$ sees

$$
C(x,a)=\{z\in S\mid R(z,x),\ p(z,x)\le a\}.
$$

Call a family private if each of its rows is alone in that family on some test. The threshold may always be lowered to that row's own price. Let $w_y>0$ on $S$, zero elsewhere. Assume that **each** row $y$ has **some** incident continuation $x$ such that

$$
\sum_{z\in C(x,p(y,x))}w_z\le b .
$$

Other tests can have arbitrary load. Suppose $b\ge 0$. Then there are at most $|S|$ private families $T_i\subseteq S$ with positive durations $\delta_i$ such that

$$
w=\sum_i\delta_i \mathbf 1_{T_i},
\qquad \sum_i\delta_i\le b.
$$

Every test meeting a later family meets each earlier one. This holds simultaneously for every threshold and every continuation. Demands, durations and budget can belong to any linearly ordered cancellative commutative additive monoid admitting differences between comparable elements. In particular, integer inputs give integer durations.

## Why this holds

On the support of the remaining demand take a [private cover](../../README.md), for example by deleting redundant rows until no further deletion is possible. It meets every test still meeting that support. Subtract the smallest demand in this cover from every row of the cover. Each still-active test lost at least this amount, so the budget can decrease by the same amount. At least one row disappears. Iterate. The next cover need not be contained in the last one. Every observation of the next cover is available from the last one at the same or a lower price.

[PricedLayersLoad](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PricedLayersLoad.lean) proves the load inequality, [PricedLayersStep](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PricedLayersStep.lean) gives the strict decrease in support and [PricedLayersSchedule](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PricedLayersSchedule.lean) proves `schedule` by induction. Prices may depend on the continuation. There is no ordering or finiteness assumption on the set of continuations.

## Consequences

* **Integer layers.** Repeat each family for its duration in [PricedLayersIntegral](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PricedLayersIntegral.lean). The resulting list has length at most $b$ and uses each row exactly $w_y$ times. Unit demands give a partition. If $W$ is the largest size of a private subfamily, total demand is at most $bW$ by [PricedLayersCapacity](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PricedLayersCapacity.lean). Taking demand $b$ on a largest private family realizes equality for positive integer $b$ on its support.
* **Convex hull.** In a fixed finite universe allow every support. For real demands at budget one the convex hull of feasible vectors is exactly the convex hull of private indicators, proved by `hull` in [PricedLayersConvex](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PricedLayersConvex.lean). Fill unused duration with the empty set. Every private indicator is itself feasible. Hence any linear objective, even with signed coefficients, has a private maximizer. Feasibility itself need not be convex. With three rows and all pairs as tests, every pair indicator is feasible. Their average gives each row weight $2/3$ and every test load $4/3$.
* **Sharper estimates for [charts](../ports/README.md).** [PricedLayersCharts](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PricedLayersCharts.lean) uses the actual fixed-price width in the double count. In the case of ordinary faces this replaces the ordered width by the maximum size of a family of words that each have a private face at constant price. On the [binary square](../faces/README.md#a-square) the factor falls from three to two.

## Collisions inside layers

Given a test $C$, let $h$ count layers that meet it and let $e$ count extra occurrences beyond the first in each layer. Then $h+e=\sum_{y\in C} w_y$. Both $h$ and $e$ are monotone under inclusion of tests. Pad the list to $b$ with empty layers. For a test with load at most $b$, the number of missed layers equals the unused budget of the test **plus** its excess $e$. All misses form a suffix. See [PricedLayersBalance](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PricedLayersBalance.lean) and [PricedLayersNested](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PricedLayersNested.lean).

A tight test can still miss a layer. On rows $a,b,c,d$ take the three tests $\{a,b\},\{a,c\},\{b,d\}$ with unit demands and constant prices. Use $\{a,b\}$ and then $\{c,d\}$. Every test has load two. The first test sees two rows and then none. `Square.drops` verifies the example.

## Context and checks

In the hypergraph of threshold tests the private families are exactly the irredundant sets of [the incidence formulation](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.MFCS.2026.46). The minimal-cover argument is elementary. The statement here concerns exact decomposition with one locally light test per positive row and simultaneous preservation of the order of observations. We make no priority claim. It gives a bound for fixed views and does not limit the cost of a general circuit.

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.PricedLayersConvex Mettapedia.Combinatorics.WitnessRigidity.PricedLayersNested Mettapedia.Combinatorics.WitnessRigidity.PricedLayersCharts
lake env python3 -B ../../tools/witness-rigidity/replay.py PricedLayersConvexAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/layers/weights.py
~~~

The control checks every possible minimal cover at each step over all systems of nonempty tests on three rows and all demands in $\{0,1,2,3\}$. It checks 8,586 schedules with nonzero covered demand and finds 858 instances of a tight test with excess. [Declaration audit](../../../../PricedLayersConvexAudit.lean)
