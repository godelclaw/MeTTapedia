# Which mass survives a threshold observation?

A path of $n$ edges has unit capacity at each vertex. Pack weights on edges subject to these capacities, giving priority to earlier edges. The unique weights that simultaneously maximize **every prefix** are $1,0,1,0,\ldots$. Remove the capacity at the first vertex. They become $0,1,0,1,\ldots$. Each prefix total changes by at most one. Every individual weight changes by exactly one. Even the total can stay fixed while the full support is replaced.

[The path proof](../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/LatticePackingPath.lean) works at every length. A cover of each prefix pairs the last two edges at their common vertex and continues backwards. This example attains the following stability bounds everywhere at once.

[A different threshold problem](threshold) asks when sorting preserves the pass or fail boundary of a loss with fixed marginals. Three input atoms suffice to detect every failure. Two can miss one. The local test also characterizes which observations suffice on any finite lattice.

[Conditional resampling](refinement) characterizes the least observers that retain joint costs and the hidden tests that can remain balanced under those observations.

[Conditioning on all but one coordinate](cube) characterizes the joint law of two fair binary vectors and gives a sharp total variation bound for approximate tests.

## Ordered packings

Let $S$ be a finite set of outcomes closed under meet and join in a lattice. An outcome $x$ uses one unit of each resource in a finite nonempty set $D(x)$. Assume

* a meet or join uses only resources in the union of the two input sets,
* along any chain each resource is used consecutively.

A packing has nonnegative weights $w(x)$, with total usage at resource $v$ at most $b(v)\ge 0$. All quantities can belong to any linearly ordered abelian group. A cover of $T$ hits $D(x)$ for every $x\in T$. Its price is the sum of its resource capacities.

[The simultaneous theorem](../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/LatticePackingExact.lean) gives one chain packing such that for every lower set $I$ closed under joins,

$$
\sum_{x\in S\cap I}w(x)
=\max_{p\text{ packing}}\sum_{x\in S\cap I}p(x)
=\min_{C\text{ covering } S\cap I}\sum_{v\in C} b(v).
$$

This includes the whole family and every principal lower set. The mass at each outcome is determined by the principal values, by [finite inversion](../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/LatticePackingThreshold.lean). Zero-weight entries in a support list can be discarded. The construction respects integral capacities.

There is a direct interpretation for witnesses. Take tuples in a product of ordered answer sets. Resources are pairs of a request and an answer. Each tuple uses its selected answers. Meet and join take coordinatewise minima and maxima. Every product interval on a **single** coordinate also satisfies the two resource axioms, so one may impose overlapping interval capacities. The cover price measures how much mass can survive, even when full marginal realization fails.

## Why a private outcome matters

Start at the least available outcome $a$ and pay the smallest remaining capacity $b(u)$ on $D(a)$. Subtract that amount from every resource at $a$ and exclude outcomes using $u$. The remainder stays closed under both operations. Continue on this smaller family. For any ideal observation, the steps inside the ideal are an initial segment.

Take an irredundant cover of the remainder. If it misses $a$, add $u$. Otherwise let $v$ hit $a$ and let $x$ be a private outcome hit only by $v$. For any old outcome $y$ missing $v$, the join $x\vee y$ avoids $u$ since $x$ avoids it and $a$ uses it. Its covering resource must come from $y$, since a hit from $x$ would have to be $v$, which would force $y$ to use $v$ by consecutivity. This resource cannot occur at $a$, since it would then occur at $x$ as well.

Thus the old family is covered. A second hit on $a$ is impossible by taking its private outcome as $y$. In either case the price increases by exactly $b(u)$. This is the [dual extension argument](../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/LatticePackingLift.lean). It gives a role to the same private continuations as in [priced representatives](../).

## Sharp sensitivity

Write $F_b(x)$ for the optimal mass at or below $x$. If the price of each finite resource set increases by at most $\epsilon$ and decreases by at most $\eta$, then

$$
-\eta\le F_{b'}(x)-F_b(x)\le\epsilon,
\qquad
|w_{b'}(x)-w_b(x)|\le\epsilon+\eta.
$$

For finitely many changed resources, take the total positive and negative changes. Their sum is the $\ell_1$ change of capacities. The first bound follows by reusing a cover. For the second, the strict predecessors of $x$ need not be closed under joins. On each support chain the strict predecessors, if present, have a greatest element. Evaluating the other packing there bounds the one-sided change in strictly lower mass. Subtracting gives the [atom bound](../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/LatticePackingStability.lean).

A lower set without join closure can fail even on two bits with unit capacities on all four coordinate values. Maximizing mass at $00$ leaves at most one unit in the lower set excluding $11$, while $01,10$ give two. Without consecutivity, the three two-element subsets of three resources in a linear order have fractional packing value $3/2$ and minimum unit cover price $2$.

## Relation to prior work and scope

This is a binary consecutive submodular lattice system in the framework of Hoffman and Schwartz. Compare [Faigle and Peis](https://doi.org/10.1145/1824777.1824785) and the [path formulation of Matuschke and Peis](https://arxiv.org/abs/1211.2189). Consecutivity ensures that a resource on both the meet and the join occurs on both inputs. Together with the union condition this gives the usual submodular incidence inequality. Ideal indicators are monotone in the reversed order and supermodular. The classical greedy optimality principle is prior work. The development here gives a direct ordered-group proof by private outcomes, simultaneous irredundant cover certificates and the sensitivity comparison with a sharp family. There is no charge here for listing the outcomes, and no implication for unrestricted computation or P versus NP.

## Checks

From the Lean project directory run

```sh
lake build Mettapedia.Combinatorics.WitnessRigidity.LatticePackingPath
lake env python3 -B ../../tools/witness-rigidity/replay.py LatticePackingAudit
```

From this directory run `python3 -B check.py`. The control enumerates all packings and covers for 3,510 tables on a diamond with three resources up to relabelling and capacities in $\{0,1,2\}$. It checks 7,020 unit changes, both failure examples and all paths through 13 edges.
