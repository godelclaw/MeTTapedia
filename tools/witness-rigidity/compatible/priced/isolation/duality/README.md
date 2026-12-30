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
