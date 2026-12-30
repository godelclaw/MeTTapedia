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

## Contextual prices and balanced transitions

A price may depend on the center as well as the witness. Write $c(x,y)=p(x,y)-p(x,x)$ for the cost of replacing $x$ by $y$. Use **one budget test after addition**. A word $y$ competes at $x$ when

$$
(\forall i,\ R(x_i,y_i))\quad\text{and}\quad\sum_i c(x_i,y_i)\le 0.
$$

On a fixed finite nonempty alphabet $X$, let $P_n$ be the minimum number of filters and $A_n$ the largest number of centers one filter can serve. One filter serves a set precisely when no two distinct members compete in either direction. A class can itself be used as the filter in the space of injective observations. Both limits exist and satisfy

$$
\rho=\inf_{n>0} P_n^{1/n},\qquad
\gamma=\sup_{n>0} A_n^{1/n},\qquad
\rho\gamma\ge |X|.
$$

Concatenation works because a feasible change inside a class costs strictly more than zero whenever the block changes, and exactly zero when it stays fixed. Thus $P_n$ is submultiplicative and $A_n$ is supermultiplicative. Covering all words gives $P_n A_n\ge |X|^n$.

**Comparison rule.** Compare two systems on the same alphabet, even with different feasibility relations. Suppose every competition in system 1 between words of equal symbol counts is also a competition in system 2. Then

$$
P_n^{(1)}\le (n+1)^{|X|} P_n^{(2)},\qquad
A_n^{(2)}\le (n+1)^{|X|} A_n^{(1)}.
$$

Simply split a coloring or a single class by symbol counts. In particular $\rho_1\le\rho_2$ and $\gamma_1\ge\gamma_2$. The ordered pairs of letters in an equal-count transition form a nonnegative integral circulation. Conversely, listing each arc with its given multiplicity realizes any such circulation. Thus the signs of the total costs on these circulations determine both rates.

Changing $c$ to $\lambda c(x,y)+f(y)-f(x)$ for any $\lambda>0$ preserves both rates. If $R$ is symmetric and $c(x,y)+c(y,x)\le 0$ on every feasible pair, **both finite optima** already agree with the zero-price case. At least one of the two totals is nonpositive.

For zero prices, $\log\rho$ is the [directed Dilworth rate of Simonyi and Tóth](https://arxiv.org/abs/1406.0767), with loops implicit. For unrestricted feasibility and utility $U(y,x)=-c(x,y)$ for reporting $y$ at truth $x$, the undirected conflict graph is the sender graph of [Vora and Kulkarni, Definition 3.2 and Theorem 3.2](https://arxiv.org/pdf/2006.10641#page=11). Thus $\gamma$ specializes to the noiseless information extraction capacity. The Lean results concern the combinatorial quantities. The game-theoretic interpretation uses their theorem.

* [AnchorOrderCount](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AnchorOrderCount.lean) connects `menu` and `danger_eq` to filters. [AnchorOrderConcat](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AnchorOrderConcat.lean) and [AnchorOrderRate](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AnchorOrderRate.lean) prove the coloring limit.
* [AnchorOrderIndependent](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AnchorOrderIndependent.lean) and [AnchorOrderCapacity](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AnchorOrderCapacity.lean) prove the packing limit and `product_rate`.
* [AnchorOrderLoss](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AnchorOrderLoss.lean) removes fixed polynomial factors. [AnchorOrderTypes](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AnchorOrderTypes.lean) proves `Refines.rates`. [AnchorOrderPotential](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AnchorOrderPotential.lean) proves `potential` and `symmetric`.

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.AnchorOrderPotential
lake env python3 -B ../../tools/witness-rigidity/replay.py AnchorOrderPotentialAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/orders/potentials.py
~~~

[Declaration audit](../../../../AnchorOrderPotentialAudit.lean) · [Independent check](potentials.py)

For each directed off-diagonal entry the control allows an absent edge or cost $-1,0,1$. It computes both optima exactly before and after the change $c\mapsto 2c+y^2-x^2$ through length four on two letters and length two on three letters. There are 12,368 table-length pairs and 502 distinct labelled conflict graphs. At least one finite optimum changes in 3,177 cases.
