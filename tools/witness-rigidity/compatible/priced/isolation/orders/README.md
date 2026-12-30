# The cost of forgetting prices

A center $y$ has feasible witnesses $z$ with $R(y,z)$, always including $y$. Give witness $z$ a price $c(y,z)$ at this center. An anchored filter must isolate $y$ among feasible witnesses **at most as expensive as the center**. A fixed filter family must do this for every center, with the choice of filter allowed to depend on the center. This is the [shared-answer problem](../anchors/README.md) for the relation

$$
R_c(y,z)\quad\Longleftrightarrow\quad R(y,z)\ \land\ c(y,z)\le c(y,y).
$$

The observation of words is fixed and injective. The equivalence with coloring allows overlapping filters and arbitrary descriptions. We count filters. The time needed to construct a filter or select its index is a separate question.

## One sum of ranks is sufficient and sharp

When $c(y,z)=p(z)$ for a common linear order, a color class is allowed precisely when every directed edge between distinct members strictly increases $p$. Optimizing $p$ therefore amounts to partitioning into acyclic sets. On symmetric relations each direction is available, so a common ranking cannot save a single filter.

Now use any finite set of coordinates $i$, possibly with different alphabets, relations, and local colorings. A product arc requires every local arc. In coordinate $i$ suppose the color set is $K_i$. Each member of class $c$ has a local integer rank in $[0,h_i(c)]$ and all distinct arcs inside the class strictly increase rank. **After dropping all price tests** a sufficient number of colors on the product is

$$
B(h)=\sum_{k\in\prod_i K_i}\Big(1+\sum_i h_i(k_i)\Big).
$$

Report the local color vector and the sum of ranks. A comparable pair with equal colors has nondecreasing ranks in every coordinate, so equality of their sums forces equality everywhere. This proof works also when a bound exceeds the number of ranks actually used. Arbitrary finite total rankings can be compressed within each class to consecutive integer ranks before applying the construction.

For **every** profile of nonnegative integer heights the bound is attained. In coordinate $i$ make the letters $(c,j)$ with $0\le j\le h_i(c)$. Within a color allow transitions to the same or a larger rank. Across colors allow every transition in both directions. The sum of ranks as a single word price gives exact cost $\prod_i |K_i|$. Each color vector works, and all words at rank zero are mutually compatible. Even a different total price cannot do better there.

For the unpriced lower bound, fix one ordering of all unit increments $(i,c,j)$, $0\le j<h_i(c)$. Start one word for every color vector at rank zero. At each increment advance all words whose color at $i$ is $c$, recording just the words that moved. This records $B(h)$ different words. Any two are comparable in time order. Wherever their colors coincide, both obey the same history of increments. At other coordinates there is no restriction. Thus each recorded word needs a different filter.

With $n$ copies, $q$ classes each and $d+1$ possible ranks per class, the sharp bound is $(nd+1)q^n$. The factor $nd+1$ is the exact worst-case overhead for these local certificates. The proof of Theorem 7 of [Simonyi and Tóth](https://arxiv.org/pdf/1406.0767#page=13) gives the familiar asymptotic dichromatic bound by refining with symbol counts. Here a single sum gives the sharp finite count even with different profiles across coordinates. This is also the equal-sum argument used in [ordered representative families](../layers/README.md), applied to cover every word by colors.

## Proof map and checks

* [AnchorOrderPrice](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AnchorOrderPrice.lean) proves the equivalence with budget tests. [AnchorOrderHeight](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AnchorOrderHeight.lean) proves the heterogeneous upper bound.
* [AnchorOrderTicks](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AnchorOrderTicks.lean) and [AnchorOrderSchedule](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AnchorOrderSchedule.lean) build an ordered family attaining the bound. [AnchorOrderExact](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AnchorOrderExact.lean) proves `chain_min`, including arbitrary injective observations, and the formula for repeated profiles.
* [AnchorOrderAggregate](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AnchorOrderAggregate.lean) proves `aggregate_min` for the sum price and the lower bound for all total rankings.

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.AnchorOrderAggregate
lake env python3 -B ../../tools/witness-rigidity/replay.py AnchorOrderAggregateAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/orders/profiles.py
~~~

[Declaration audit](../../../../AnchorOrderAggregateAudit.lean) · [Independent check](profiles.py)

The control tests 2,380 profiles with up to three coordinates, two colors per coordinate and rank caps up to two, including empty cases. It checks the upper coloring on 75,895 words and every pair in the constructed lower-bound families, totaling 38,410 recorded words.
