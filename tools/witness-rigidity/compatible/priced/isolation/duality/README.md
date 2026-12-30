# Testing balanced transitions with two cycles

For a finite alphabet $X$, a directed relation $R$ and costs $c(x,x)=0$, consider two words $x,y$ of the same length with the same letter counts. The transition is **balanced**. It competes if every coordinate is an $R$-edge and $\sum_i c(x_i,y_i)\le0$.

Write $(R,c)\preceq(T,p)$ when every competing balanced transition at any length also competes under $(T,p)$. By [the type bounds](../orders/README.md#contextual-prices-and-balanced-transitions) this implies
$$
\rho(R,c)\le\rho(T,p),\qquad \gamma(R,c)\ge\gamma(T,p)
$$
for the filter and packing rates. Preserving the balanced tests is a sufficient condition for these inequalities. Two scalar rates can forget distinctions between individual transitions.

## A finite criterion

Fix the relation $R$ and normalized real costs $c,p$. Write $v_C=c(C)$ and $w_C=p(C)$ for sums on a nontrivial simple directed cycle. All of the following are equivalent.

1. $(R,c)\preceq(R,p)$.
2. The implication from nonpositive $c$-cost to nonpositive $p$-cost holds on any nonnegative integer combination of **at most two** simple cycles. Their supports may be disjoint.
3. For each $C$ with $v_C\le0$ one has $w_C\le0$. For every pair with $v_C>0>v_D$ one also has
   $$
   (-v_D)w_C+v_Cw_D\le0.
   $$
4. There is a multiplier $t\ge0$ and a potential $f:X\to\mathbb R$ such that
   $$
   p(i,j)\le t c(i,j)+f(j)-f(i)\qquad (R(i,j)).
   $$

Thus the certificate can be checked with one inequality per edge in addition to the sign of the multiplier. It uses $|X|+1$ real values. The test on the pair in (3) is the missing comparison in the [unbounded separation](../pairing/README.md#unbounded-loss-from-keeping-only-the-signs-of-simple-cycles). Recording all individual cycle signs leaves out the exchange rate between gains and losses.

**Proof.** Write out each directed arc once per copy of the cycle. The lists of tails and heads have equal counts, proving (1) implies (2). The single-cycle test follows immediately. If the second test in (3) fails, then $w_C>0$. Choose a positive rational $m/n$ in
$$
\left(\frac{-w_D}{w_C},\ \frac{-v_D}{v_C}\right].
$$
Then $mC+nD$ violates (2). This also works for irrational costs.

For (3) implies (4), choose $t$ as the maximum of zero and the ratios $w_C/v_C$ for positive $v_C$. The pair tests give $t\le w_D/v_D$ for negative $v_D$. Consequently every cycle has nonnegative cost for $tc-p$. Apply the classical [nonnegative reduced cost criterion](https://courses.grainger.illinois.edu/cs473/fa2024/notes/G-mincostflow.pdf#page=8). In Lean this uses the existing [path minimum theorem](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/CostDualMinimum.lean) for permutations after removing their fixed points. Finally sum (4) along any balanced transition. The two potential sums cancel.

## Changes of relation and rigidity

If the target relation $T$ contains the diagonal, let $q(i,j)$ be zero on $T$ and one outside. Then $(R,c)\preceq(T,p)$ holds exactly when (4) has certificates for **both** $p$ and $q$, with separate multipliers and potentials allowed. The sum of $q$ is a count of forbidden changes.

For the same $R$, suppose $c$ has both a positive and a negative cycle. The balanced tests agree in both directions exactly when there are $t>0$ and $f$ for which
$$
p(i,j)=t c(i,j)+f(j)-f(i)
$$
on every edge lying on a nontrivial simple directed cycle. Indeed let $t,u$ be the two multipliers. Each cycle satisfies $v_C\le u w_C\le utv_C$, forcing $ut=1$ by the two signs. Hence each cycle has zero total slack, forcing equality on every edge it uses. Conversely the displayed identity rescales all cycle sums, and gives both implications by the criterion. Edges between strongly connected components cannot occur in a balanced transition.

The mixed-sign assumption matters. If all off-diagonal entries are positive then every changed balanced word has positive cost, independently of the relative sizes of the entries. On three letters doubling just one directed cost in the all-ones off-diagonal table changes some round trips while leaving others fixed, precluding a common scale.

## Proof map and checks

* [AnchorOrderSlopes](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AnchorOrderSlopes.lean) and [AnchorOrderMixture](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AnchorOrderMixture.lean) establish the scalar inequalities and realize the two cycles at the exact word length.
* [AnchorOrderReduced](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AnchorOrderReduced.lean) and [AnchorOrderDual](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AnchorOrderDual.lean) prove `Dual.criterion`, `duality` and `two_cycles`.
* [AnchorOrderTight](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AnchorOrderTight.lean) and [AnchorOrderRigidity](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AnchorOrderRigidity.lean) prove `Dual.rigidity`. [AnchorOrderFeasibility](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AnchorOrderFeasibility.lean) proves `Dual.complete` for two relations.

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.AnchorOrderFeasibility
lake env python3 -B ../../tools/witness-rigidity/replay.py AnchorOrderFeasibilityAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/duality/check.py
~~~

[Declaration audit](../../../../AnchorOrderFeasibilityAudit.lean) · [Independent check](check.py)

The control tests all 531,441 ordered pairs of normalized three-letter tables with entries in $\{-1,0,1\}$ and all edges available. It compares edge potentials computed by relaxation with explicit enumeration of balanced arc multiplicities through length eight. There are 171,227 successful refinements and 1,068 pairs whose first failure is at length eight.

## A quadratic test length

Suppose $X$ has $n$ letters. On the allowed edges the source costs $c$ are integers of absolute value at most $H$, where $H$ is a positive integer. The target costs $p$ may be arbitrary reals. Both tables are normalized, and $T$ contains the diagonal. Then
$$
(R,c)\preceq(T,p)\quad\Longleftrightarrow\quad
\text{the implication holds through length }\left\lfloor\frac{(n+1)^2}{2}\right\rfloor H.
$$
For $H=0$, length $n$ suffices. This bounds the length of a counterexample. Enumerating all words up to this length can still take exponential time.

### Sharing edges

Apply the previous criterion separately to the price and the indicator of a forbidden edge. A single bad cycle costs at most $n$. Otherwise there is a violating pair of cycles with opposing $c$-signs. To control length, simply bounding each cycle by $n$ and each magnitude by $nH$ gives $2n^2H$. The improvement comes from finding a pair with **at most one common vertex where the two successors differ**.

For cycles $C,D$ with $v_C>0>v_D$ write $a,b$ for their lengths. Maximize the gain per letter at exact cancellation,
$$
z=\max_{C,D}\frac{-v_Dw_C+v_Cw_D}{-v_Da+v_Cb}>0.
$$
Subtract $z$ per non-loop edge from $p$. All pair tests now hold and the single-cycle tests still hold. Thus for some multiplier $t$ and potential $f$,
$$
p(i,j)-z \le t c(i,j)+f(j)-f(i)
$$
on non-loop edges. At a maximizing pair each of its cycles has equality in the sum, so every edge used is tight. Conversely, every cycle using only tight edges satisfies $w_C=tv_C+z|C|$. It cannot have $v_C=0$ since that would violate the single-cycle test.

Among opposite-sign tight pairs minimize the size of the edge union. Suppose there are two different common vertices $x,y$ with different successors. Choose one outgoing edge at every vertex of the union, forcing $D$ at $x$ and $C$ at $y$. This finite successor map has a simple cycle $E$. The cycle is tight and misses a private edge of each of $C,D$. Replacing the cycle of its sign gives an opposite tight pair with smaller union, a contradiction.

### Counting letters

Let $l$ be the number of common edges and let $x,y$ be the private edge counts. The lengths are $a=l+x,b=l+y$. Since at most $l+1$ vertices are shared, $l+x+y\le n+1$. Divide the two absolute cycle totals by their greatest common divisor to give coprime $u,w$ in the same order. Cancel with $w$ copies of the first cycle and $u$ copies of the second. This still has strictly positive target price. Common edges cancel in the difference of the original totals, yielding
$$
u\le aH,\qquad w\le bH,\qquad u+w\le(x+y)H.
$$
Exchange names if needed so $x\ge y$. The length is
$$
aw+bu=b(u+w)+(x-y)w\le2xbH\le
\left\lfloor\frac{(n+1)^2}{2}\right\rfloor H.
$$
The last step uses $x+b\le n+1$ and integrality of $2xb$.

The supporting inequality is an instance of the Lagrangian approach to [network optimization with side constraints](https://web.mit.edu/dimitrib/www/netbook_Full_Book_NEW.pdf#page=373). The extra issue here is controlling the length of an integral balanced transition, including the contribution of shared edges.

* [AnchorOrderFace](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AnchorOrderFace.lean) proves existence of a supporting line by finite maximization. [AnchorOrderExposed](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AnchorOrderExposed.lean) transfers equality to edges. [AnchorOrderBranch](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AnchorOrderBranch.lean) and [AnchorOrderSparse](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AnchorOrderSparse.lean) prove the successor argument.
* [AnchorOrderUnion](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AnchorOrderUnion.lean), [AnchorOrderShape](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AnchorOrderShape.lean) and [AnchorOrderObstruction](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AnchorOrderObstruction.lean) give the primitive cancellation and the bound on its length. [AnchorOrderHorizon](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AnchorOrderHorizon.lean) proves `Dual.horizon`, `adequate` and `zero`.

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.AnchorOrderHorizon
lake env python3 -B ../../tools/witness-rigidity/replay.py AnchorOrderHorizonAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/duality/horizon.py
~~~

[Declaration audit](../../../../AnchorOrderHorizonAudit.lean) · [Independent check](horizon.py)

The finite control tests all 4,442 ordered pairs of simple cycles with at least two departures on five sites. On four sites it uses all directed supports and four cost assignments each. Among 16,384 instances it finds 2,151 single-cycle failures and 2,551 further failures by mixing, with 2,588 maximizing pairs of minimum support. Every one satisfies the departure and length bounds.

## When every shorter test succeeds

The previous bound is exact for every $n\ge3$ at $H=1$, even with a common reflexive relation and both price tables integral of height one.

### Forcing the first failure

Take two cycles with a common path of length $l$ and internally disjoint private paths of lengths $x\ge2$ and $y\ge1$. Write $a=l+x,b=l+y\ge2$. The graph has $x+b-1$ vertices. Add loops of cost zero. At the one branching vertex a walk chooses a cycle and then returns deterministically, apart from waiting. Let $u,w$ be coprime positive integers satisfying
$$
u\le aH,\qquad w\le bH,\qquad u+w\le(x+y)H.
$$
The first failure can be made to occur **exactly** at length $aw+bu$.

* Assign the cycles source totals $-u,w$. The common cost can be any integer in the intersection of $[-lH,lH]$, $[-u-xH,-u+xH]$ and $[w-yH,w+yH]$. The three inequalities ensure a common point. Distribute each total along its path, with edge costs in $[-H,H]$.
* Choose $0\le V<u$ and $1\le Z\le w$ with $uZ-wV=1$ by Bézout. Assign target totals $-V,Z$ in the same way. All three size bounds still hold.
* In a balanced transition, let $m,k$ be the counts of the two departures. Each price sum equals the corresponding linear combination of cycle totals. Length is at least $am+bk$. For instance assign every nonroot vertex its distance back to the root. The sum of the distance differences over the transition is zero. Every non-loop contributes one to this sum after adding $a,b$ at the departures, respectively.
* Failure means $d=um-wk\ge0$ and $e=Zk-Vm\ge1$. Hence $m=Zd+we\ge w$ and $k=Vd+ue\ge u$. The pair $(m,k)=(w,u)$ works.

The Lean lower certificate proves failure by another route. A potential would give $-V\le-tu$ and $Z\le tw$ by following the return paths, contradicting $uZ-wV=1$. The counting argument excludes all shorter lengths. Together with a matching upper bound this forces failure right at the bound.

### Unit costs and real costs

Let $t=\lfloor(n+1)/2\rfloor$ and $s=\lceil(n+1)/2\rceil$. Use $l=t-1,x=t,b=s,u=1,w=s$. Then $V=0,Z=1$ work, and the length is $(2t-1)s+s=2ts$. For $n=3,4,5,6$ this gives $8,12,18,24$.

An absolute bound alone on real prices permits arbitrarily long delays on three letters. Use $l=0,x=y=2,u=2H-1,w=2H$. The delay is $8H-2$. Divide both tables by $H$ to put every allowed price in $[-1,1]$ without changing any test.

### Proof map

* [AnchorOrderRamp](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AnchorOrderRamp.lean) and [AnchorOrderFork](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AnchorOrderFork.lean) construct the graph and bounded integral edge costs. [AnchorOrderReturns](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AnchorOrderReturns.lean) proves the length and price identities and [AnchorOrderForce](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AnchorOrderForce.lean) the dual obstruction.
* [AnchorOrderPricePair](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AnchorOrderPricePair.lean) and [AnchorOrderDelay](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AnchorOrderDelay.lean) prove `Fork.delay` and `minimal`. `Necessary` uses a common reflexive relation with both tables bounded. `Sufficient` permits a change of relation and real target costs. `Optimal` combines these two claims.
* [AnchorOrderUnitHeight](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AnchorOrderUnitHeight.lean) proves `unit_height`. [AnchorOrderBoundedReal](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AnchorOrderBoundedReal.lean) proves `consecutive` and `bounded_real`.

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.AnchorOrderBoundedReal
lake env python3 -B ../../tools/witness-rigidity/replay.py AnchorOrderBoundedRealAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/duality/delay.py
~~~

[Declaration audit](../../../../AnchorOrderBoundedRealAudit.lean) · [Independent check](delay.py)

The control tests 88,080 tuples of path lengths, heights and cycle totals by enumerating the possible common cost. For all 33,852 primitive feasible cases it spreads prices evenly along the paths and tests every pair of multiplicities up to the predicted length. It also checks the unit construction for every alphabet size from 3 to 50.

## Completing the relation

Can the delay above survive when every transition is allowed? **Yes, at the same height and alphabet size.** In particular the sharp unit bound applies to complete tables. The key is to reserve one unit of total price gain at the first failing length.

### A rounding lemma

Suppose on the original relation $R$ we have integral $c,p$ with $|c|\le H$, $H\ge1$. Suppose $t\ge0$, $\delta>0$, $tH+\delta\le H$ and
$$
0\le p(i,j)-t c(i,j)-f(j)+f(i)\le\delta.
$$
Write $f=h+r$ with $h=\lfloor f\rfloor$ pointwise. On existing edges keep $c$ and use $p'(i,j)=p(i,j)-h(j)+h(i)$. All balanced sums on $R$ are unchanged. Since $|r(j)-r(i)|<1$, the displayed inequalities put $p'$ strictly between $-H-1$ and $H+1$. Integrality gives $|p'|\le H$ even if the original target charges had no such bound.

Complete all missing edges with $(c',p')=(0,-1)$, or any two integers $e,d$ within the height with $d\le te-1$. The upper inequality still holds with $r$ in place of $f$. Every failing balanced transition of length $k$ therefore satisfies
$$
1\le \sum p'\le t\sum c'+k\delta\le k\delta.
$$
This uses the integrality of the new target prices. Thus any original failure remains, and none is possible before $1/\delta$.

### Obtaining the supporting line

Use the graph and totals of [the two return paths](#forcing-the-first-failure). Put
$$
L=aw+bu,\quad \delta=1/L,\quad t=(aZ+bV)/L.
$$
Then $-V=-tu+a\delta$, $Z=tw+b\delta$, and $\delta\le t\le1-\delta$. For a vertex $i$ let $\pi_i,\rho_i,d_i$ be the original source sum, target sum and length from $i$ back to the root, all zero at the root. Take $f(i)=t\pi_i+\delta d_i-\rho_i$. Every non-loop has exact increment $\delta$ above the line, including the two departures by the displayed equalities. Loops have increment zero. The rounding lemma applies with the original height $H$. This yields the same delay $L$ on the complete alphabet.

* [AnchorOrderRounding](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AnchorOrderRounding.lean), [AnchorOrderFill](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AnchorOrderFill.lean) and [AnchorOrderBarrier](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AnchorOrderBarrier.lean) prove the general construction, `Instance.extend`, with a choice of prices for missing entries.
* [AnchorOrderUnitGain](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AnchorOrderUnitGain.lean) and [AnchorOrderOffset](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AnchorOrderOffset.lean) give the supporting line. [AnchorOrderReversal](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AnchorOrderReversal.lean) and [AnchorOrderOrient](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AnchorOrderOrient.lean) also treat the alternative pair $(-c,p-c)$ used to control signs.
* [AnchorOrderModel](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AnchorOrderModel.lean) proves `Completion.full` for arbitrary admissible coprime totals. [AnchorOrderComplete](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AnchorOrderComplete.lean) proves `full_unit` and extracts an actual failure at the prescribed length from a matching upper bound by `Full.first`.

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.AnchorOrderComplete
lake env python3 -B ../../tools/witness-rigidity/replay.py AnchorOrderCompleteAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/duality/complete.py
~~~

[Declaration audit](../../../../AnchorOrderCompleteAudit.lean) · [Independent check](complete.py)

The control constructs complete price tables using exact fractions. It enumerates all simple cycles and computes the largest attainable target sum for each length and source sum by combining them. Every balanced multiset of non-loop edges splits into simple cycles, so this also tests combinations that use newly added edges. It checks the unit extremizers for $3\le n\le7$ and another 356 complete tables.

## Identical strict entry signs and the even case

For $n=2m\ge4$ and every $H\ge1$ the exact bound is $2m(m+1)H$. For $H\ge2$ it is attained on complete integral tables with $c(i,j)p(i,j)>0$ at every off-diagonal entry. For $H=1$ that extra condition would make the two tables equal.

Use $l=1$, $x=y=m$. Put $s=1$ if $mH$ is even and $s=2$ otherwise. Assign $s$ to the shared edge and opposite charges of magnitude $H$ along the two arms. The absolute cycle totals $u=mH-s,w=mH+s$ are odd and differ by two or four, hence are coprime. The resulting length $(m+1)(u+w)$ is the upper bound.

### Keeping the signs

The following argument works for any of the earlier two-path examples with $L>2a$, where all non-loop source prices have magnitude $H$ apart from at most one edge of magnitude between $1$ and $H$.

1. Choose the orientation with multiplier above one half. If $t<1/2$, use $(-c,p-c)$ in place of $(c,p)$. At exact cancellation the same pair of multiplicities still has target sum one. The increment above the supporting line stays $\delta$, now with multiplier $1-t$. The case $t=1/2$ would give $u-2V=2a/L$ strictly between zero and one. Since $Lt$ is integral, after the choice we have $2t-\delta\ge1$.
2. On each original non-loop the shifted target is $t c(i,j)+\delta+r(j)-r(i)$. For $|c|\ge2$ this already has the desired strict sign. Adding a constant to the potential before taking fractional parts permits any one vertex to have residual zero. For an exceptional positive edge choose its tail, for a negative edge its head.
3. Add missing non-loops at $(-1,-2)$. These prices have the same strict sign and satisfy the completion inequality.

For example, on five vertices with $(l,x,y,H,u,w)=(1,2,3,2,3,7)$, $t=23/33$. Normalizing the potential at the root before rounding gives a zero on the positive common edge. Moving the origin to its tail repairs the sign. The delay remains 33.

* [AnchorOrderDirected](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AnchorOrderDirected.lean), [AnchorOrderOrigin](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AnchorOrderOrigin.lean) and [AnchorOrderStrict](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AnchorOrderStrict.lean) prove `Ready.protect`, `Example.strict` and `impossible_unit`. This compares **entry** signs. A cycle total can involve cancellation.
* [AnchorOrderClipped](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AnchorOrderClipped.lean), [AnchorOrderTrace](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AnchorOrderTrace.lean), [AnchorOrderException](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AnchorOrderException.lean) and [AnchorOrderSaturation](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AnchorOrderSaturation.lean) give the hypotheses on individual entries from three path totals.
* [AnchorOrderEven](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AnchorOrderEven.lean) proves `Arithmetic.even` and `even_strict`.

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.AnchorOrderEven
lake env python3 -B ../../tools/witness-rigidity/replay.py AnchorOrderEvenAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/duality/strict.py
~~~

[Declaration audit](../../../../AnchorOrderEvenAudit.lean) · [Independent check](strict.py)

The exact rational control checks 552 even examples through 48 letters and height 25, including 486 where the orientation is reversed. It also recomputes the first failure by enumerating cycle combinations on eight of those examples and on the five-vertex control.

## Odd alphabets have a correction

Let $n=2t-1\ge3$, $H\ge2$. The exact worst first failure is
$$
L=2t^2H-d(t,H),\qquad
d(t,H)=\min\left(\{t\}\cup
\{lz:1\le l<t,\ 1\le z<H,\ \gcd((t-l)H+z,tH-z)=1\}\right).
$$
The minimum is positive. For example $L=14$ on three letters at height two. The quadratic bound gives 16. At seven letters and height 16 the exact value is 509, a loss of three. Both the common complete relation and strict agreement of the signs of individual entries are possible in the extremizers.

### Why the search suffices

First $d\le\min(t,H)$. At $H=2$, use $l=2,z=1$ when $t>2$. At $H\ge3$ in fact $2d<H$. Take $l=1$. For odd $H$ use $z=(H-1)/2$, giving consecutive numbers. For even $H$ choose the largest odd $z<H/2$. The two odd numbers differ by two or four.

Consider a shape from the upper bound with $x\ge y$ and $b=l+y$. Since $x+b\le2t$, either $x=b=t$ or $xb\le t^2-1$. The latter costs at least $2H$ in length. In the former case the exact loss for the primitive pair is
$$
2t^2H-[(l+t)w+tu]=t[(t+y)H-u-w]+l[tH-w].
$$
The brackets are nonnegative integers. For a loss below $t$ the first must vanish. Writing $z=tH-w$ gives $u=yH+z$. If $z=0$, both totals would have a factor $H$. If $l=0$, the bound on $u$ forces $z=0$. Thus $l,z>0$. When $l\ge t$ or $z\ge H$ we have already lost at least $d$. Otherwise the term $lz$ is in the search. This proves the upper bound, including changes in the relation and arbitrary normalized real target prices.

Conversely, for the candidate $t$ use $l=0,x=y=t$ and magnitudes $tH-1,tH$. For a minimizing product $lz$, use $x=t,y=t-l$ and shared contribution $lH-z$. The private paths have charges $-H,+H$ respectively. In either construction every original edge has magnitude $H$ apart from at most one with strictly positive magnitude. The sign-preserving completion applies since $L>4t$.

* [AnchorOrderCorrection](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AnchorOrderCorrection.lean) defines `Arithmetic.defect` and proves the two bounds on the correction.
* [AnchorOrderBalancedCase](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AnchorOrderBalancedCase.lean) and [AnchorOrderOddUpper](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AnchorOrderOddUpper.lean) give `odd_sufficient` and `odd_gap`. [AnchorOrderOddLower](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AnchorOrderOddLower.lean) proves `odd_strict` and `odd`.
* [AnchorOrderSearch](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AnchorOrderSearch.lean) proves the explicit finite minimum `compute` agrees with `defect` and gives `Arithmetic.exact`.

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.AnchorOrderSearch
lake env python3 -B ../../tools/witness-rigidity/replay.py AnchorOrderSearchAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/duality/odd.py
~~~

[Declaration audit](../../../../AnchorOrderSearchAudit.lean) · [Independent check](odd.py)

For $2\le t\le17$ and $2\le H\le30$ the checker compares the formula with a separate maximum over triples of path lengths and feasible coprime totals. It prunes only by the product bound and by taking the largest admissible $w$ at fixed $u$. All 464 values agree. It constructs each complete pair of tables with strict entry signs and checks ten of them directly by cycle combinations.

## Every positive correction occurs

The arithmetic loss has no absolute upper bound. In fact, for every positive $k$ there are arbitrarily large odd alphabet sizes $2t-1$ such that **arbitrarily large heights** have correction exactly $k$.

For $z=1$ the coprimality test reduces to
$$
\gcd(2t-l,tH-1)=1.
$$
This follows by adding the two arguments and canceling $H$, which is coprime to $tH-1$. For any $z>1$ dividing $H$, both arguments of the original test have a common factor $z$.

Choose $s>k$ divisible by all the integers $1,\ldots,k$ and set $t=s^2$. For $1\le l<k$ let $m_l=2t/l-1$. This integer divides $2t-l$, exceeds one and is congruent to $-1$ modulo $s$. It is coprime to $2t-k$, since any common factor divides $k-l$ and therefore $s$.

Put $M=\prod_{l<k}m_l$ over these positive indices and $B=s(2t-k)$. As $\gcd(tB,M)=1$, choose arbitrarily large $a$ with $tBa\equiv1\pmod M$, and set $H=Ba$.

* For $l<k$, the choice $z=1$ fails because $m_l$ divides both $2t-l$ and $tH-1$.
* For $z>1$ with $lz<k$, we have $z\mid s$ and hence $z\mid H$.
* At $l=k,z=1$ the test succeeds because $2t-k$ divides $H$.

This construction does not require the factors $m_l$ to be pairwise coprime. The case $k=1$ uses the empty product.

[AnchorOrderResidue](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AnchorOrderResidue.lean) proves the two exclusion tests. [AnchorOrderFactors](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AnchorOrderFactors.lean) proves the coprimality conditions on the product. [AnchorOrderSpectrum](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AnchorOrderSpectrum.lean) proves `Arithmetic.Spectrum.unbounded` with the two successive unbounded quantifiers.

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.AnchorOrderSpectrum
lake env python3 -B ../../tools/witness-rigidity/replay.py AnchorOrderSpectrumAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/duality/spectrum.py
~~~

[Declaration audit](../../../../AnchorOrderSpectrumAudit.lean) · [Independent check](spectrum.py)

The control uses multiples of the least common multiple instead of the factorial in the proof. It checks every factorization of products up to the requested value, for 480 examples covering $1\le k\le40$.

## Smaller examples with a prescribed correction

For every $k\ge128$ there exist $t>k$ and $H\ge2$ with
$$
d(t,H)=k,\qquad 2tH\le k^{8k}.
$$
Thus the combined bit length needed in this construction is $O(k\log k)$.

Use $k-1$ distinct prime labels $p_l\in(k,k^2]$, one per $1\le l<k$. The count follows from the elementary Chebyshev estimate $2^n\le(n+1)\operatorname{lcm}(1,\ldots,n)$. Indeed for $n\le2^m$ the right side is at most $2^{m+1+m\pi(n)}$, since each prime power in the least common multiple is at most $n$. With $n=k^2$ and $m=2\lfloor k/8\rfloor$ this gives more than $2k+1$ primes up to $k^2$.

Let $M$ be the product of the labels. By the Chinese remainder theorem choose $k<t\le2M$ with $2t\equiv l\pmod{p_l}$. No label divides $t$ or $2t-k$, since $0<l<k<p_l$. Thus $tB$ is coprime to $M$ for $B=k!(2t-k)$. Choose $1\le a\le M$ with $tBa\equiv1\pmod M$ and set $H=Ba$. As before, labels exclude all $l<k$ at $z=1$, the factorial excludes $1<z<k$, and $l=k,z=1$ succeeds. Use $M\le k^{2k}$ and $k!\le k^k$ for the size bound.

[AnchorOrderLabels](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AnchorOrderLabels.lean) and [AnchorOrderMarked](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AnchorOrderMarked.lean) give the congruence construction. [AnchorOrderPrimes](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AnchorOrderPrimes.lean) and [AnchorOrderSmallExample](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AnchorOrderSmallExample.lean) prove `Arithmetic.Spectrum.Bound.small_example` using Mathlib's `Chebyshev.two_pow_le_mul_lcmUpto`.

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.AnchorOrderSmallExample
lake env python3 -B ../../tools/witness-rigidity/replay.py AnchorOrderSmallExampleAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/duality/size.py
~~~

[Declaration audit](../../../../AnchorOrderSmallExampleAudit.lean) · [Independent check](size.py)

The control solves the congruences successively, then tests all products through $k$ for $3\le k\le256$. At $k=256$ its $2tH$ has 9,273 bits. The cases below 128 are additional finite checks.

## A short rectangle gives an upper bound

Take $t,H\ge2$ and integers $D,m$ with $2t,H\le2^D$, $m>0$ and $8m(D+1)\le2^m$. Define
$$
Y=2^m,\qquad r=16m,\qquad W=2r^3\,2^{\pi(r)}.
$$
Here $\pi$ counts primes up to its argument. Then $d(t,H)\le WY$.

Restricting the odd search to $z=1$ gives a one-dimensional coprime interval problem of the sort measured by [Jacobsthal's function](https://hagedorn.pages.tcnj.edu/files/2022/08/Jacobsthal.pdf#page=1). We use both dimensions. There are many possible columns, and **each large prime eliminates at most one column per row**.

### Proof

If $t\le W$ or $H\le Y$ use $d\le\min(t,H)$. Otherwise take row labels $i=2t-l$ for $1\le l\le W$ and column labels $j=tH-z$ for primes $z\le Y$ avoiding the divisors of $H$. A coprime pair suffices because $j$ is already coprime to $H$ and the two arguments of the defect test sum to $iH$. At most $D$ primes divide $H$, so the set $T$ of columns has at least $\pi(Y)-D$ members.

In any integer interval $(A-W,A]$ retain only rows with no divisor among primes up to $r$. Set
$$
b=\prod_{p\le r}(1-1/p),\qquad E=2^{\pi(r)}.
$$
The survivor count $U$ differs from $bW$ by at most $E-1$. Indeed, to exclude the next prime $p$, subtract the preceding count on the interval with both endpoints divided by $p$ and rounded down. The main terms incur error at most one, giving the induction. We have $b\ge1/r$ by comparison with the telescoping product over all integers from two through $r$. Hence $U>0$, $bW\le2U$ and $Er^2\le U$.

For $r<p\le Y$, the **same divided interval** bounds the number of retained multiples of $p$ by $bW/p+E$. At most $2Y/p$ columns are multiples. Summing the resulting rectangles of forbidden pairs gives at most
$$
2Y\left(\frac{bW}{r}+E(m+1)\right)\le6YU/r.
$$
Here $\sum_{i>r}i^{-2}\le1/r$ by telescoping, and grouping the reciprocal sum through $Y$ by powers of two gives at most $m+1$.

For $p>Y$ each row has at most $D$ such prime factors, each excluding at most one column. Thus any subset of the column interval with more than $D+6Y/r$ elements suffices. For the stated $T$ this follows from $Y\le m+1+m\pi(Y)$ and $8m(D+1)\le Y$. A surviving pair has $lz\le WY$.

### Proof map and controls

* [AnchorOrderDivision](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AnchorOrderDivision.lean), [AnchorOrderFrequency](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AnchorOrderFrequency.lean) and [AnchorOrderDiscrepancy](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AnchorOrderDiscrepancy.lean) establish the interval estimates. [AnchorOrderDecay](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AnchorOrderDecay.lean) bounds the two reciprocal sums.
* [AnchorOrderColumns](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AnchorOrderColumns.lean), [AnchorOrderLargePrimes](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AnchorOrderLargePrimes.lean) and [AnchorOrderIntervals](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AnchorOrderIntervals.lean) cover the forbidden pairs. [AnchorOrderWidth](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AnchorOrderWidth.lean) and [AnchorOrderAvoidance](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AnchorOrderAvoidance.lean) give `Sieve.avoid` for arbitrary column subsets.
* [AnchorOrderWindow](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AnchorOrderWindow.lean) and [AnchorOrderDyadic](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AnchorOrderDyadic.lean) give `Arithmetic.Spectrum.Bound.Sieve.dyadic_bound`.

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.AnchorOrderDyadic
lake env python3 -B ../../tools/witness-rigidity/replay.py AnchorOrderDyadicAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/duality/sieve.py
~~~

[Declaration audit](../../../../AnchorOrderDyadicAudit.lean) · [Independent check](sieve.py)

The control tests discrepancy on 102,400 intervals, then compares direct gcd tests with the two sets of forbidden pairs on 1,500 small rectangles. Of 27,352 excluded pairs, some belong to both sets. In 629 rectangles each type of exclusion covers a pair missed by the other. The small rectangles test the counting lemmas independently of the large sufficient width.

## The worst correction has logarithmic exponent one

For integers $t,H\ge2$ write
$$
D(M)=\max\{d(t,H):2tH\le M\},
$$
using zero on the empty set. Then
$$
\lim_{M\to\infty}\frac{\log D(M)}{\log\log M}=1.
$$
This concerns the **maximum** over the indicated region. For individual parameters the correction can stay at one. The result allows unbounded factors of order $(\log M)^{o(1)}$ on either side of $\log M$.

At $M=2^{2^m}$ take $a=\lceil\log_2 m\rceil+6$, $u=m+a$ and $l=m-a$. For $l\ge7$ the two finite estimates give
$$
2^l\le D(M)\le 2^u W(16u),\qquad W(r)=2r^3\,2^{\pi(r)}.
$$
Indeed $2^a\ge64m$ gives both $8l\,2^l\le2^m$ for the constructed example and $8u(2^m+1)\le2^u$ for the rectangle bound. Chebyshev's upper estimate gives $\pi(r)=o(r)$, so $\log W(16u)=o(m)$. Both $\log D(M)$ and $\log\log M$ divided by $m$ therefore tend to $\log 2$. For arbitrary large $M$, bracket it between consecutive samples with the lower index $\lfloor\log_2\lfloor\log_2 M\rfloor\rfloor$. Monotonicity transfers both limits, since adding one to that index changes its ratio by a factor tending to one.

### Proof map and controls

* [AnchorOrderPeak](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AnchorOrderPeak.lean) defines `Growth.peak`. [AnchorOrderLogCost](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AnchorOrderLogCost.lean) supplies the finite bracket.
* [AnchorOrderLogWidth](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AnchorOrderLogWidth.lean) uses `Chebyshev.eventually_primeCounting_le` from mathlib. [AnchorOrderLogScale](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AnchorOrderLogScale.lean) and [AnchorOrderLogPeak](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AnchorOrderLogPeak.lean) give the sampled limits.
* [AnchorOrderScales](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AnchorOrderScales.lean) proves interpolation for any eventually nondecreasing function. [AnchorOrderAsymptotic](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AnchorOrderAsymptotic.lean) proves `Arithmetic.Spectrum.Bound.Growth.sharp`.

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.AnchorOrderAsymptotic
lake env python3 -B ../../tools/witness-rigidity/replay.py AnchorOrderAsymptoticAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/duality/limit.py
~~~

[Declaration audit](../../../../AnchorOrderAsymptoticAudit.lean) · [Independent check](limit.py)

The control tests 2,786,919 pairs with $2tH\le2^{19}$ and checks 4,083 sample brackets by integer arithmetic on their exponents. The sufficient bounds converge slowly. Even at $m=65{,}536$ they give lower and rounded upper exponents 65,514 and 147,673.

| First $M$ attaining this record | $t$ | $H$ | $D(M)$ |
| ---: | ---: | ---: | ---: |
| 8 | 2 | 2 | 2 |
| 128 | 4 | 16 | 3 |
| 1,872 | 78 | 12 | 4 |
| 17,712 | 12 | 738 | 5 |
| 197,192 | 314 | 314 | 6 |

## Even all simple-cycle signs can miss the longest delay

For $n\ge3$, $H\ge8n$ the sharp horizon above is attained on complete integral tables of height $H$ with all of these properties simultaneously.

* The entries on each directed nonloop edge have the same strict sign.
* The two totals on **every simple directed cycle** have the same strict sign.
* More generally, this holds for every nonempty balanced set of $d$ distinct nonloop edges with $8d\le H$ and $2d<L$, where $L$ is the sharp horizon. Balance means that each letter has equal indegree and outdegree in the set.

Thus recording all these comparisons can still leave the first failing balanced word at length $L$. Repeated edges in that word matter. The theorem concerns refinement of balanced prices. An asymptotic separation in coloring or packing requires further arguments such as those in the [paired example](../pairing/README.md).

### Construction

Keep the oriented paths and the potential origin giving strict entry signs on the original relation. Write $t$ for the multiplier, $\delta=1/L$ and $f$ for the fractional part of the potential. We have $2t-\delta\ge1$ and $t+\delta\le1$. On each original nonloop edge,
$$
p_{ij}=t c_{ij}+\delta+f_j-f_i.
$$
All original nonloop source charges are multiples of $H$ except possibly one. Let $r$ be the exceptional charge reduced into $[-H/2,H/2)$, taking zero if there is none. For every added edge use
$$
c_{ij}=u=\begin{cases}4&r\ge0,\\-2&r<0,\end{cases}
\qquad p_{ij}=\lfloor t u+\delta+f_j-f_i\rfloor.
$$
When $u=4$ the expression inside the floor exceeds one. When $u=-2$ it is strictly negative. These charges stay within the height and satisfy the same upper price inequality as before. Thus the original obstruction persists and no shorter one appears.

Take a balanced set as above. Write $C,P$ for its totals, $j$ for the number of added edges. Summing and cancelling the potential gives
$$
t C+d/L-j\le P\le t C+d/L.
$$
For $j>0$, the residue of $C$ modulo $H$ is that of $ju+r'$ with $r'\in\{0,r\}$ because the exceptional edge appears at most once. For $u=4$, $4j\le4j+r'<H$. For $u=-2$, $-H<-2j+r'<0$ and $H-2j+r'\ge2j$. Consequently either $C<0$ or $C\ge2j$. This argument uses $8j\le H$ alone. The negative case gives $P<0$ by integrality of $C$ and $d/L<1/2$. In the positive case $t>1/2$ gives $P>0$. For $j=0$ we have equality $P=tC+d/L$, and $C=0$ is impossible since $P$ is integral. Simple cycles satisfy the size conditions because $L>2n$.

### Proof map and controls

* [AnchorOrderHalfInterval](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AnchorOrderHalfInterval.lean) and [AnchorOrderSubsetSums](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AnchorOrderSubsetSums.lean) handle the single exceptional residue. [AnchorOrderRoundDown](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AnchorOrderRoundDown.lean) and [AnchorOrderRoundTable](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AnchorOrderRoundTable.lean) give the complete pair.
* [AnchorOrderBalancedEdges](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AnchorOrderBalancedEdges.lean) and [AnchorOrderSignMargin](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AnchorOrderSignMargin.lean) give the two inequalities. [AnchorOrderEdgeSigns](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AnchorOrderEdgeSigns.lean) proves `Concordance.preserve` with the sharper condition $8j\le H$.
* [AnchorOrderCycleSigns](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AnchorOrderCycleSigns.lean) proves `Dual.Fork.Completion.Concordance.exact_delay` with separate formulas for even and odd alphabets.

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.AnchorOrderCycleSigns
lake env python3 -B ../../tools/witness-rigidity/replay.py AnchorOrderCycleSignsAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/duality/cycles.py
~~~

[Declaration audit](../../../../AnchorOrderCycleSignsAudit.lean) · [Independent check](cycles.py)

The control tests 378,940 simple cycles over 120 tables and 1,412 balanced subsets in small instances. Both orientations occur. At $n=3,H=7$ this particular rule admits a three-cycle with totals $1,-1$. That shows why a height condition enters this construction. The optimal threshold for simultaneous sign agreement remains open here.
