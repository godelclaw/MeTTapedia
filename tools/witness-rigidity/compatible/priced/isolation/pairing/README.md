# Pairing coordinates to cover every word

A local cost table $c$ is normalized by $c(x,x)=0$. Two words may share a filter when each feasible directed change between them has **strictly positive total cost**. Write $\chi_n$ for the least number of filters needed at length $n$ and $\rho$ for the limit of their $n$th roots. The [price and cycle results](../orders/README.md) give precise definitions, the proof that this limit exists, and the connection with information extraction in [Vora and Kulkarni](https://arxiv.org/pdf/2006.10641#page=11).

## A cover from a local check on two letters

Let the alphabet be $H\times P$, with $h>0$ groups and $m$ points per group. A pair consists of $(i,p),(j,p)$ with $i\ne j$. Assign each pair a bin in a set of size $k$. Require that for any two **different** pairs in the same bin,
$$
c((i,p),(u,q))+c((j,p),(v,q))>0.
$$
This is an ordered test, applied in both directions. It suffices for arbitrary coordinatewise feasibility restrictions.

For any nonnegative real $a,d$ with $ad\ge mk$,
$$
\chi_n\le (nhm+1)h^m(m+a+d)^n,\qquad
\rho\le m+a+d.
$$
In particular $\rho\le m+2\sqrt{mk}$, and $\rho\le3m$ when $k\le m$. The group of each letter can vary freely across the word. The bound covers all words including highly unbalanced ones.

1. For each point separately, place whole groups on two sides, making the absolute difference $D$ of the two totals as small as possible. If $D>0$, any group on the heavy side of positive size $s$ has $s\ge D$, since $0<s<D$ would give $|D-2s|<D$. Set aside $D$ occurrences of one such group. Record the group once per point, using a default when unnecessary. This costs $h^m$.
2. Report the roles of the positions, left, right or set aside. Each side now has $M$ slots. Every point occurs equally often on both sides, and **any** bijection matching equal points pairs distinct groups. We need the same bijection whenever two words have the same report. Sending an unrestricted permutation could cost $M!$.
3. For each fixed role string and lookup, a list of at most $(nhm+1)m^M$ bijections suffices. For a fixed word the point labeling on the right has at most $m^M$ rearrangements. Every attainable labeling has the same number of preimages, by composition with a permutation. A random bijection therefore works with probability at least $m^{-M}$. Each batch of $m^M$ independent tries misses with probability at most $1/2$. Counting lists that miss any of the at most $(hm)^n<2^{nhm+1}$ words proves existence. No efficiency of finding the list is assumed.
4. Send a successful list index, the $M$ bins in left-slot order and the points of the $L$ positions set aside. Equal reports imply identical letters on the latter positions. Each matched pair either agrees or contributes strictly positive cost. Thus different words with equal reports are separated in both directions.
5. The variable factor per role string is $m^L(mk)^M\le m^La^Md^M$. Summing the product of role weights over all strings costs $(m+a+d)^n$. The factor outside this power disappears in the limit with the alphabet fixed.

The argument differs from applying a two-letter packing independently at a predetermined partition of the positions. Most words need not arrive in pairs. A short common list permits a word-dependent partition with a uniform worst-case bound. This is a covering argument, with no bound on the complexity of computing the color of a given word.

## Proof map and checks

* [AnchorOrderGreedy](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AnchorOrderGreedy.lean) and [AnchorOrderRoles](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AnchorOrderRoles.lean) prove the balancing step and the equality of the point fibers.
* [AnchorOrderOrbit](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AnchorOrderOrbit.lean) proves `simultaneous` for arbitrary pairs of attainable labelings. [AnchorOrderCharge](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AnchorOrderCharge.lean) and [AnchorOrderTogether](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AnchorOrderTogether.lean) prove `Safe.same` for shared reports.
* [AnchorOrderPalette](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AnchorOrderPalette.lean) and [AnchorOrderFiber](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AnchorOrderFiber.lean) count colors on each fiber. [AnchorOrderCovering](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AnchorOrderCovering.lean) proves `Pairing.Safe.covering`, `rates` and `triple`.

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.AnchorOrderCovering
lake env python3 -B ../../tools/witness-rigidity/replay.py AnchorOrderCoveringAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/pairing/control.py
~~~

[Declaration audit](../../../../AnchorOrderCoveringAudit.lean) · [Independent check](control.py)

The check enumerates all words of lengths zero through six over three groups and two points. At length six it checks 73,536 admissible matchings of 46,656 words and 78,120 ordered pairs of different words sharing reports, counting each report separately. Erasing any one of the group lookup, the bijection, the bins or the leftover points gives a conflict already at length four. These are failures of those deletions in this encoding.

## The exact number of bins for a field construction

A bin may initially omit the two group labels. Write $b_{ij}$ for the number of bins attained with first group $i$, second group $j$. Assume within a group that among the two costs of changing between any two different points, **at least one is nonpositive**.

Fix $p\ne q$. Color group $i$ by whether the directed change from $p$ to $q$ is positive there. If the bin for $i,j$ is the same at $p$ and $q$, the colors must differ. Two nonpositive changes would violate the test in the forward direction. Two positive ones would violate it in reverse. Thus the collision graph on groups must be bipartite.

In particular, on any directed triangle the three bin labels together recover the point. With $h\ge3$ this gives
$$
m \le b_{ij}b_{ju}b_{ui},\qquad
\sum_{i\ne j} b_{ij} \ge h(h-1)m^{1/3}.
$$
Apply the arithmetic–geometric mean inequality to each triangle and sum over ordered distinct triples. Every directed edge contributes equally. If a bin determines the ordered group pair, this is a lower bound on $k$ itself.

Use the [cost construction with opposite skews](../orders/README.md#two-pentagons-separate-the-rates), with small penalty one and scale parameter $A\ge2$. The skew enforces the nonpositive direction within each group. A change of group costs at most the negative of the greatest possible internal gain. The two-letter test therefore forces the bin to determine both groups, even if the coding rule was free to mix them.

### Attainment

Take a finite field $F$ of size $h$ and $P=F^3$. For $p=(a,b,c)$ report
$$
(i,j,f_{ij}(p)),\qquad f_{ij}(p)=a+(i+j)b+ijc.
$$
Only $i\ne j$ are required. The report uses $h(h-1)h$ bins, exactly the lower bound for $h\ge3$. The count concerns the local two-letter test. It gives the upper bound $\rho\le3h^3$ for the global filter rate.

To construct the cost table, fix $p\ne q$ and let $(a,b,c)=p-q$. Put an edge $ij$ where $f_{ij}(p)=f_{ij}(q)$. If $i$ has two different neighbors, then $b+ic=a+ib=0$. Such a center is unique. In fact $c\ne0$ and $f_{uv}(p-q)=c(u-i)(v-i)$, so the graph is a star. In the absence of a center it is a matching. This works also in characteristic two.

Choose a side of the bipartition at each group, consistently for the unordered pair of points. Use opposite skews on the two sides. Choose one bit per point pair, shared across all groups, to decide which side gets symmetric contribution $2$ and which gets $-1$. A change inside a bin has two costs summing to one, since the skews cancel. **Every bit table works** for this bound, leaving the choice of bits available for a second constraint.

In interpolation language, the points $(i+j,ij)$ are intersections of the lines $y=ix-i^2$. No three lines are concurrent. Evaluation at the three vertices of a triangle recovers an affine function, an instance of the elementary interpolation geometry described in [Gasca and Sauer, p. 7](https://pcmap.unizar.es/~gasca/investig/GSSurvey.pdf#page=7). For the cost construction the additional property needed is bipartiteness of every collision graph. Excluding triangles alone would leave longer odd cycles.

* [AnchorOrderTriangle](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AnchorOrderTriangle.lean) proves `Safe.opposite`, `triangle` and `three`. [AnchorOrderAverage](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AnchorOrderAverage.lean) and [AnchorOrderBudget](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AnchorOrderBudget.lean) prove the averaged lower bound for any real $r\ge0$ with $r^3\le m$ in place of $m^{1/3}$. [AnchorOrderForced](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AnchorOrderForced.lean) verifies both assumptions for the skew construction.
* [AnchorOrderBilinear](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AnchorOrderBilinear.lean) gives the field identities and a choice of sides. [AnchorOrderPointBins](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AnchorOrderPointBins.lean) proves safety. [AnchorOrderOptimalBins](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AnchorOrderOptimalBins.lean) proves `Plane.optimal` and `Plane.rate_bound`.

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.AnchorOrderOptimalBins
lake env python3 -B ../../tools/witness-rigidity/replay.py AnchorOrderOptimalBinsAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/pairing/field.py
~~~

[Declaration audit](../../../../AnchorOrderOptimalBinsAudit.lean) · [Independent check](field.py)

The check recovers the two sides by graph traversal, using fields of sizes 2, 3, 4, 5 and 7. It checks fiber sizes, triangle injectivity and both choices of sign in both orders. At size seven the 58,653 point pairs give 7,203 stars and 51,450 matchings, including empty matchings.

## Unbounded loss from keeping only the signs of simple cycles

For **every** $d>0$ integral and $g\ge0$ real with
$$
6g(6d+1)<2^d,
$$
there are two normalized cost tables on $N=2^{4d}$ letters, with full feasibility, such that

* every directed entry has the same sign in both tables,
* every simple directed cycle has the same sign of its total in both tables,
* $\rho_{\rm large}>g\rho_{\rm small}$ and $\gamma_{\rm small}>g\gamma_{\rm large}$.

Here $\gamma$ is the exponential rate of the maximum number of words that can share one filter. Both ratios therefore grow at least on the scale $N^{1/4}/\log N$ along this family. The two tables can depend on $d$ and $g$. Take the word-length limits at fixed alphabet. The result concerns the combinatorial cost of preserving an answer under repetition. It does not imply a lower bound for general circuits.

### Which systems of bins work?

For any fixed bins, and any $A\ge 2$, a cost layout of the specified form with small penalty one exists **if and only if**

1. a bin determines the ordered group pair for pairs of distinct groups, and
2. for each two different points the graph on groups joining $i,j$ whenever those points have equal bins for $i,j$ in either order is bipartite.

The necessity was proved above. For sufficiency, choose the same sides for each unordered point pair in either order. The opposite-skew construction works directly, with one free bit shared across the groups for each unordered point pair. The field construction is one source of such reports.

### Choosing the bits

Fix an admissible system with $k_{\rm bins}\le m$. Suppose
$$
h\binom{m}{l+1}<2^{\binom{l+1}{2}},\qquad l\ge1.
$$
For each group and each choice of $l+1$ points, a clique of good edges prescribes all $\binom{l+1}{2}$ bits on its internal unordered pairs. The fraction of tables ruled out by each such prescription is exactly $2^{-\binom{l+1}{2}}$. The union bound leaves a table with all cliques of size at most $l$. A clique cannot mix groups. This is the [Erdős counting argument](https://yufeizhao.com/pm/fa20/probmethod_notes.pdf#page=9) applied to shared bits with prescribed values that vary across groups. No independence across groups is used.

Keep that bit table, the skews and the crossing costs fixed. Set $t=2N+1$, $A=2t^3$ and compare symmetric bad-edge contributions $-1$ and $-A$. The [cycle proof and tuple bound](../orders/README.md) give the sign agreements and $\gamma_{\rm large}\le2l$. The pairing cover gives $\rho_{\rm small}\le3m$. Since $\rho\gamma\ge N=hm$ for either table, both strict inequalities follow whenever $6gl<h$.

Finally take $h=2^d$, $m=h^3$ and $l=6d+1$ over the field of size $h$. The exponent $\binom{l+1}2$ exceeds $d(1+3(l+1))$ by $2d+1$. This proves the claimed bound with room to spare. The argument proves existence of a suitable sign table. It supplies no efficient deterministic way to find one. The optimality theorem for the two-letter test leaves open other ways of partitioning words.

* [AnchorOrderColorable](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AnchorOrderColorable.lean) proves `Pairing.realizable`. [AnchorOrderPrescribed](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AnchorOrderPrescribed.lean) and [AnchorOrderRamsey](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AnchorOrderRamsey.lean) prove the avoidance bound.
* [AnchorOrderSimultaneous](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AnchorOrderSimultaneous.lean) proves `Bipartite.gap` for arbitrary admissible systems of bins. [AnchorOrderFieldGap](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AnchorOrderFieldGap.lean) and [AnchorOrderUnbounded](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AnchorOrderUnbounded.lean) prove `Pairing.fourth_power` and `unbounded`, including both limit assertions and the order of quantifiers.

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.AnchorOrderUnbounded
lake env python3 -B ../../tools/witness-rigidity/replay.py AnchorOrderUnboundedAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/pairing/coins.py
~~~

[Declaration audit](../../../../AnchorOrderUnboundedAudit.lean) · [Independent check](coins.py)

Among all 1,024 graphs on five groups, 388 avoid triangles and 376 admit the side assignment. The twelve extra cases are five-cycles. A correlated three-group test excludes 194 of 1,024 bit tables against a union bound of 240. The exact counting inequality is checked for 35 field sizes.
