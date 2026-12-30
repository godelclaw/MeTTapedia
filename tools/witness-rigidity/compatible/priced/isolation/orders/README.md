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

## The exact cycle test

Assume a finite nonempty alphabet of size $N$, reflexive feasibility $R$ and $c(x,x)=0$. Ignore loops when testing cycles. The following three conditions are equivalent.

1. Every simple directed cycle in $R$ has strictly positive total cost.
2. The filter rate $\rho$ is one.
3. The packing capacity $\gamma$ is $N$.

There is a finite bound on either side of the test. In the positive case $P_n\le (n+1)^N$. A single cycle of length $\ell\ge 2$ with total cost **at most zero** instead gives, at every length including one,

$$
P_n(\ell-1)^n\ \ge\ \ell^n,\qquad A_n\ \le\ (N-1)^n.
$$

The result also applies to a fully observed strategic sender. In that case the positive cycle condition is the full-alphabet feasibility criterion in [Vora and Kulkarni, Proposition 4.3](https://arxiv.org/pdf/2006.10641#page=16) after reversing utility signs. Their single-letter lower bound gives full capacity in the positive case. The converse here uses an explicit rank defect, including when a cycle ties at zero. For zero costs the cycle factor is the exponential of the directed cycle rate in [Simonyi and Tóth, Corollary 5](https://arxiv.org/pdf/1406.0767#page=12). The argument below permits different real costs on each edge and arbitrary additional edges.

**Proof.** In an equal-count transition discard loops and decompose the remaining arcs into simple cycles. When all cycles are positive, a change within one type costs strictly more than zero. Symbol counts therefore give a proper coloring. At the opposite extreme, if all cycles have nonpositive cost, every feasible same-type change competes. The comparison rule then identifies both rates with their zero-price values.

Now fix just one nonpositive cycle. Retain the loops and its forward edges. Each nontrivial simple cycle of this subrelation traverses the chosen cycle once. Within a type any feasible change using these edges therefore competes. Take the identity matrix and subtract one at each forward edge of the cycle. This matrix has exactly the retained support and kills the indicator vector of the cycle vertices. Factoring through $N-1$ columns and tensoring gives rank at most $(N-1)^n$. On any single class of a fixed type the tensor restricts to the identity, so $A_n\le (n+1)^N(N-1)^n$. Repeat a length-$n$ class independently an arbitrary number of times. Supermultiplicativity removes the polynomial loss **at the original length**. Finally restrict to the $\ell$ letters on the cycle, apply the same bound there and cover all $\ell^n$ words.

* [AnchorOrderCycle](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AnchorOrderCycle.lean), [AnchorOrderExtract](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AnchorOrderExtract.lean) and [AnchorOrderCirculation](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AnchorOrderCirculation.lean) give a decomposition valid simultaneously for all normalized tables. [AnchorOrderExtremes](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AnchorOrderExtremes.lean) gives the positive and nonpositive cases.
* [AnchorOrderRank](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AnchorOrderRank.lean) constructs a factorization from a null vector and invokes the [ordered representative rank argument](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/SpokeFitPower.lean). [AnchorOrderTrack](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AnchorOrderTrack.lean) identifies the cycles of the smaller support. [AnchorOrderDefect](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AnchorOrderDefect.lean) removes the loss.
* [AnchorOrderDichotomy](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AnchorOrderDichotomy.lean) proves `Cycle.packing`, `Cycle.filters`, `Cycle.gap` and `dichotomy`.

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.AnchorOrderDichotomy
lake env python3 -B ../../tools/witness-rigidity/replay.py AnchorOrderDichotomyAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/orders/circulation.py
~~~

[Declaration audit](../../../../AnchorOrderDichotomyAudit.lean) · [Independent check](circulation.py)

The independent check enumerates all simple cycles and computes both finite optima over the preceding two- and three-letter tables. Of 4,112 tables, 866 pass the strict test, 3,102 have a nonpositive two-cycle and 144 first fail on a three-cycle. It also checks all 81 cost assignments in $\{-1,0,1\}$ on a directed four-cycle at length two.

## Fractional covers with potentials

A cover may exploit the fact that positive and negative charges add before the budget test. Let $S(x)\subseteq K$ list the sets containing $x$. Suppose every letter has at least $a>0$ memberships. For each set $j$ supply a real potential $u_j$ satisfying

$$
u_j(y)-u_j(x)<c(x,y)
\quad\text{if } R(x,y),\quad x\ne y,\quad j\in S(x)\cap S(y).
$$

Then $a\rho\le |K|$. More generally a cover of length-$k$ words under the aggregate cost gives $a\rho^k\le |K|$. A set can contain competitors at length one. What matters is the strict inequality after subtracting its own potential.

Indeed, there are $|K|^n$ products and every word is covered at least $a^n$ times. Sampling $\lfloor |K|^n/a^n\rfloor+1$ products misses any fixed word with probability at most one half. Repeating this batch $n|X|+1$ times hits every word for some choice of products. Report a chosen product and the symbol counts of the pairs (set index, letter). This last refinement is polynomial in $n$ and makes the total potential difference vanish. The strict inequalities rule out every nontrivial competition within a color.

On the directed $\ell$-cycle with loops and no other edges, use zero prices first. Delete any one vertex. The distance forward to this vertex strictly decreases along every surviving forward edge. This gives $\ell$ sets with $\ell-1$ memberships per vertex. Every priced problem has at most the unpriced conflicts. Combining this bound with the cycle test proves the exact rates for arbitrary normalized costs.

| Total along the cycle | Filter rate | Packing capacity |
| --- | --- | --- |
| Positive | $1$ | $\ell$ |
| Zero or negative | $\ell/(\ell-1)$ | $\ell-1$ |

The zero-cost row recovers the classical cycle calculation cited above. For general systems the argument gives a certificate for an upper bound. Optimality of such a certificate requires a separate lower bound.

* [AnchorOrderHitting](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AnchorOrderHitting.lean), [AnchorOrderCover](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AnchorOrderCover.lean) and [AnchorOrderFraction](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AnchorOrderFraction.lean) prove the finite rounding bound and `Cover.rate`. [AnchorOrderGrouped](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AnchorOrderGrouped.lean) proves `Cover.grouped` using an arbitrary bijective representation of fixed-length blocks.
* [AnchorOrderDistance](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AnchorOrderDistance.lean) and [AnchorOrderIsolated](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AnchorOrderIsolated.lean) prove `Cycle.path_cover` and `Cycle.exact_rates`.

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.AnchorOrderIsolated Mettapedia.Combinatorics.WitnessRigidity.AnchorOrderGrouped
lake env python3 -B ../../tools/witness-rigidity/replay.py AnchorOrderIsolatedAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/orders/paths.py
~~~

[Declaration audit](../../../../AnchorOrderIsolatedAudit.lean) · [Independent check](paths.py)

The control uses a deterministic greedy cover and one sum of distances per selected product. It checks every forward transition for cycles with two through six vertices through length four. In 25 cases it covers 2,829 words by 100 products and 308 colors in total. The six-cycle at length four uses five products and 45 colors. These are counts for the constructed colorings.

## Tuple bound for large penalties

Allow all replacements on $N$ letters. Let $G$ describe the allowed **pairs in a column**, including every loop, and let $t\ge1$ be an integer. The hypothesis on normalized prices is

$$
c(x,y)+c(y,x)\le 4-4t^3\,\mathbf 1_{\neg G(x,y)}.
$$

Suppose there are at most $D\ge1$ columns of length $t$ in which every ordered pair satisfies $G$. Then

$$
A_n^t\le(2ND)^n,\qquad \gamma^t\le 2ND.
$$

Choose an ordered tuple of $t$ words in one class, allowing repetition. For each of the $t^2$ ordered pairs the two cost sums add to a nonnegative number, so there are at most $n/t^3$ failing sites. At most $n/t$ sites fail for any pair. Encode their locations in $2^n$ ways and their columns in at most $N^n$ ways. The remaining columns have at most $D^n$ possibilities. Transposition recovers the original tuple.

If each clique is contained in one of $f$ sets of at most $k$ letters, take $D=f k^t$. Using every subset gives $\gamma\le 2k$ once $t\ge 2N+1$ and the largest clique has at most $k$ letters. The bound tolerates arbitrary antisymmetric changes in the cost. The next comparison uses only this estimate and the product inequality.

Suppose a second table has filter rate at most $B$. For any $a\ge 0$ with $2akB<N$, the first table has filter rate greater than $a$ times the second's, and the second has packing capacity greater than $a$ times the first's. This compares opposite changes in two distinct optima. It requires no transitivity of either conflict graph.

* [AnchorOrderPenalty](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AnchorOrderPenalty.lean) counts the exceptional coordinates. [AnchorOrderTuple](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AnchorOrderTuple.lean) proves `Penalty.bound` and `Penalty.capacity`. [AnchorOrderClique](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AnchorOrderClique.lean) and [AnchorOrderContrast](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AnchorOrderContrast.lean) give the clique and simultaneous comparison corollaries.

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.AnchorOrderContrast
lake env python3 -B ../../tools/witness-rigidity/replay.py AnchorOrderContrastAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/orders/tuples.py
~~~

[Declaration audit](../../../../AnchorOrderContrastAudit.lean) · [Independent check](tuples.py)

The control encodes 9,352 tuples, including 22 with an exceptional column. Removing one compensating site from the latter construction creates a tie. A five-cycle control adds a large skew, checks cancellation on equal-composition words and counts compatible columns directly.

## Keeping all simple cycle signs fixed

Partition the alphabet into groups. Choose a symmetric relation of good pairs, including the loops. Within a group set the symmetric base charge $b_d$ to zero on loops, $2$ on other good pairs and $-d$ otherwise. We will compare $d=1$ with $d=A$ for a fixed $A\ge 2$.

Assign each unordered pair of distinct letters within a group its own exponent $e$. Exponents may be reused across groups. Choose either orientation and put $w(x,y)=2^e$ in that direction, $-2^e$ in the reverse direction, zero on loops. Write $L=NA+1$ and define the internal cost to be

$$
c_d(x,y)=b_d(x,y)+Lw(x,y).
$$

On crossing edges set $c_d=-B$, where $B=N(2+L\sum_{x,y}|w(x,y)|)+A$. Both tables have the same sign on every individual directed edge and the same sign of the sum on **every simple directed cycle**.

* Any crossing dominates every other term on a simple cycle.
* An internal two-cycle cancels its skew exactly and the signs of its two base terms agree.
* In a longer internal simple cycle each unordered edge occurs once. The smallest power of two in the skew sum occurs only once, so the sum is a nonzero integer. The skew contribution has magnitude at least $L$, greater than the total possible magnitude $NA$ of the base terms.

The same exponent may have opposite orientations in different groups. Suppose two groups share a set of point labels and have complementary good pairs there, with opposite skews. Pairing each label with itself across the groups gives a set of two-letter words. Between any two distinct such words, the total directed cost is $2-d$ in each direction. This exact cancellation is possible even though every simple cycle sign is stable. At $d=1$ one filter can serve the entire set. At $d=A$ no two of its members can still share a filter.

* [AnchorOrderSigns](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AnchorOrderSigns.lean), [AnchorOrderFrame](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AnchorOrderFrame.lean), [AnchorOrderCompare](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AnchorOrderCompare.lean) and [AnchorOrderInternal](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AnchorOrderInternal.lean) prove the sign invariance and verify the penalty hypothesis for $A=2t^3$.
* [AnchorOrderLayout](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AnchorOrderLayout.lean) and [AnchorOrderPaired](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AnchorOrderPaired.lean) allow a common key for point pairs, arbitrary symmetric sign choices within each group and the cancellation above.

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.AnchorOrderPaired
lake env python3 -B ../../tools/witness-rigidity/replay.py AnchorOrderPairedAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/orders/signs.py
~~~

[Declaration audit](../../../../AnchorOrderPairedAudit.lean) · [Independent check](signs.py)

The control checks all 125,673 directed simple cycles up to rotation, including loops, on three groups of three points. It also checks a failure when the powers are reused within a group. Skew terms $L,L,-2L$ can cancel on a triangle, exposing a sign change in $4-d$.

## Two pentagons separate the rates

**Simple cycle signs determine whether the rates are extremal. They do not determine their values.** The following example changes both rates and preserves even the sign of each individual price. All replacements are feasible.

Use the preceding construction with $X_i,Y_i$ indexed modulo five. Good nonloop pairs in $X$ have difference $\pm1$ and those in $Y$ have difference $\pm2$. On $i<j$ use $w(X_i,X_j)=2^{5i+j}$ and the opposite value on $Y$. Set $t=600$ and $A=2t^3$. For the two tables we have

| Price parameter | Filter rate | Packing capacity |
| --- | --- | --- |
| $1$ | $\rho_1^2\le 49/2$ | $\gamma_1^2\ge 5$ |
| $A$ | $\rho_A^2>49/2$ | $\gamma_A^2<200/49$ |

For the first packing bound take the five diagonal pairs $(X_i,Y_i)$. For the large penalty, every good column lies on one of ten edges. The tuple bound gives $\gamma_A^t\le 200\cdot 2^t$. The strict square estimate uses the integer inequality $40000\cdot 49^{600}<50^{600}$. The product bound $\rho_A\gamma_A\ge10$ now gives the second filter estimate.

**How to cover the first table.** On $X\times X$ and $Y\times Y$ use all $25$ products of edges on the corresponding pentagon. Each letter pair belongs to four such products. For $X\times Y$ take four copies of the following partition into six sets.

* The five diagonal pairs $(X_i,Y_i)$ form one set.
* For each $i$ take $\{X_i,X_{i+1}\}\times\{Y_{i+2},Y_{i+4}\}$. The four differences in this rectangle occur once each.

Reverse the two coordinates for $Y\times X$. This gives $50+2\cdot4\cdot6=98$ sets. On an edge from $x$ to $y$ assign potentials $0,c_1(x,y)-2$. The round-trip cost is four, so both directions have slack two. Potentials add on rectangles. The diagonal needs only a constant potential. The fractional cover on pairs gives $4\rho_1^2\le98$.

A non-simple closed walk detects exactly the information lost by recording only cycle signs. The walk $X_0,X_1,X_0,X_2,X_0$ costs $4-2d$. Also, translating the second index in the diagonal construction can destroy skew cancellation. The partition uses the unshifted diagonal only.

* [AnchorOrderPentagons](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AnchorOrderPentagons.lean) proves the edge and cycle comparison, diagonal code and walk calculation. [AnchorOrderBoxes](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AnchorOrderBoxes.lean) checks the four memberships for every letter pair. [AnchorOrderRectangle](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AnchorOrderRectangle.lean) proves the potential inequalities symbolically.
* [AnchorOrderEdges](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AnchorOrderEdges.lean) supplies the two rate certificates. [AnchorOrderSeparation](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AnchorOrderSeparation.lean) proves the simultaneous strict inequalities and `Pentagon.separation`.

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.AnchorOrderSeparation
lake env python3 -B ../../tools/witness-rigidity/replay.py AnchorOrderSeparationAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/orders/pentagons.py
~~~

[Declaration audit](../../../../AnchorOrderSeparationAudit.lean) · [Independent check](pentagons.py)

The control checks 100 directed entries and every directed simple cycle up to rotation. There are 84 positive, 1,111,989 negative and ten zero cycles in both tables. It checks all four memberships for each word, the strict potential inequalities in all 98 sets, the numerical bound and the failure of a shifted diagonal.

## Exact packing at the small penalty

For the preceding ten-letter example,
$$
\gamma_1=\sqrt5,\qquad A_{2n}=5^n
$$
where $A_{2n}$ refers to the small-penalty table. The diagonal pairs give the lower bound. For the upper bound project $X_i$ to $i$ and $Y_i$ to $2i$ modulo five. Any pair with positive round-trip cost projects to distinct neighbors on a pentagon.

Put $r=(\sqrt5-1)/2$ and $h=\sqrt5/5$. Give the point zero the vector
$$
(\sqrt r,1-h,-h,r-h,r-h,-h).
$$
Keep the first coordinate and rotate the remaining five to obtain the other vectors. Their squared norm is $r\sqrt5$ and neighboring vectors are orthogonal. Distinct words sharing a filter must have some coordinate of positive round-trip cost. Thus their tensor vectors are orthogonal. The squared length of their sum is the number of words times $(r\sqrt5)^n$ at length $n$. The square of the common first coordinate of the sum is the number of words squared times $r^n$. Comparing the two gives $A_n\le(\sqrt5)^n$.

This uses the [Lovász pentagon bound](https://ieeexplore.ieee.org/abstract/document/1055985/), here through a projection and a real tensor certificate for additive costs. The two tables share the projection. At the large penalty the tuple estimate is strictly stronger.

* [AnchorOrderGram](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AnchorOrderGram.lean) proves `Gram.bound` for arbitrary real vectors with constant squared norm and a common coordinate, orthogonal on positive round trips. [AnchorOrderVectors](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AnchorOrderVectors.lean) constructs the representation. [AnchorOrderOptimum](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AnchorOrderOptimum.lean) proves `Pentagon.exact_packing` and `Pentagon.even`.

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.AnchorOrderOptimum
lake env python3 -B ../../tools/witness-rigidity/replay.py AnchorOrderOptimumAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/orders/vectors.py
~~~

[Declaration audit](../../../../AnchorOrderOptimumAudit.lean) · [Independent check](vectors.py)

The independent check uses $r^2=1-r$ to do all dot-product arithmetic with pairs of integers after scaling. A direct search finds packing numbers $1,5$ at lengths one and two for the small penalty and $1,2$ for the large one.
