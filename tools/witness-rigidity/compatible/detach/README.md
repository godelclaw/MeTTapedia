# Exact deletion of a ternary site

A quadratic separator can have some simple sites and some strongly interacting ones. Each simple site below can be removed at a known cost, **even when all its output coordinates are shared with the rest of the map**. Neither an output dimension bound nor a derivative rank bound is needed.

For the [ternary separation question](https://opengoat.com/c/pnp/t/504d4db14d4f3e3b9124c840b586deb91dd7569ff83447469f3768150f9851d2), write $(t_i,y_i)=(a_i+b_i,a_i)$ at site $i$. A word is legal when $t_i=0$ implies $y_i=0$ everywhere. Assume $P=d+Lx+B(x,x)$ takes disjoint values on legal and illegal words. Let $N$ be the number of legal values. Write $J_c=L+B(c,-)+B(-,c)$.

At a centre $c$ with every $t_i\ne0$, let $u_i$ retain only the centre letter at site $i$ and let $v_i$ increase $y_i$ by one at fixed $t_i$. Write $A_i=J_cu_i$, $D_i=J_cv_i$. Call a site quiet if
$$
\text{for every such } c,\qquad A_i=0\quad\text{or}\quad D_i=0.
$$
The choice can vary with the centre. Set $C_i=B(v_i,v_i)$.

**Theorem.** Take any set $S$ of quiet sites. Let $h$ count the sites of $S$ with $C_i=0$. Fix all letters of $S$ to zero and let $R$ be the number of remaining legal values. Then
$$
N=2^{|S|+h}R.
$$

Deleting a site with nonzero square accounts for two values and deleting one with zero square accounts for four. If all sites are quiet, this computes $N$ exactly. In particular it upgrades the [diagonal result](../turn) at minimum derivative rank from a lower bound to an exact count.

## Proof

The [one-letter derivative test](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/CrossColumns.lean) only needs quietness at the site under study. At a fixed background with other sums nonzero, its local expression after removing the constant is
$$
ut+vy+At^2+Dty+Cy^2.
$$
If $C\ne0$ the two linear coefficients vanish. If $C=0$ separation gives $v\ne0$ and the derivative test gives $(A,D)=\pm(u,v)$. Moving the background one step along another letter cannot reverse these coefficients. A sign reversal would give $v=0$ at the third background, where legality suffices to rule that out. This is the [background argument](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/CrossVanish.lean) applied to a single site. It eliminates every mixed term touching it. The normalized contribution is therefore independent of the other letters.

The contribution is an additive image of one of [two models](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/DetachLocal.lean).

| Square | Model | Positive values | Negative values |
|---|---|---|---|
| Nonzero | $(y-st)^2-t^2$ for some trit $s$ | $0,-1$ | $1$ |
| Zero | $(1+st)(t,y)$ for $s=\pm1$ | $(0,0)$ and $(-s,z)$ for all $z$ | $(0,\pm1)$ |

In the first row the additive map multiplies by $C$. In the second it takes $(a,b)$ to $au+bv$. Both rows are **covered** in the [additive observation theorem](../factors). Every difference of two distinct positives occurs up to sign between a positive and a negative. In the second row, differences within the line are vertical, while for a difference from the origin one can translate the point on the line and subtract a negative. Hence a separating additive recoding cannot merge two positives. Adding the remaining legal outputs also preserves all pairs of values. This proves [the single-site product and its iteration](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/DetachCount.lean).

## What remains after deletion

The [shortened map](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/DetachShort.lean) is a quadratic separator on $n=m-|S|$ letters in the same output space. If $S$ contains all quiet sites, **each remaining site has a centre with both columns nonzero**. Indeed the absence of cross terms makes the derivative on the remaining letters independent of the removed letters. Any original centre witnessing two nonzero columns restricts to such a centre. See [derivative restriction](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/DetachDerivative.lean).

The [unconditional bound](../kernels) on this shorter separator now gives
$$
N\ge 2^{|S|+h}3^{(2-\sqrt{2})n}.
$$
In particular **$N\ge 2^m$ whenever $n\le13h$**. For the [integer proof](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/DetachBound.lean), use $R^{70}\ge3^{41n}$ and $2^{12\cdot70}\le3^{13\cdot41}$. A counterexample would require $2^hR<2^n$ and $n>13h$. The unrestricted problem remains open. See [the reduction and ternary statements](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/DetachPairs.lean).

## Controls

The two-site map $(t,y),(s,z)\mapsto(t^2+s^2,y^2+z^2,ty+sz)$ from the [rank boundary example](../curved) is additive across sites and separates. Each one-letter summand has four legal values, yet the sum has ten. Both sites fail the quietness condition.

Adjoin one letter of each model in the table and mix all six output trits by adding their total to each. This is invertible in characteristic three. The four-letter separator has 80 legal outputs. Fixing the first model to zero leaves 40, fixing the second leaves 20, and fixing both leaves 10. [The direct test](checks.py) checks every word and both sides of separation. Run `python3 -B checks.py` here. The [Lean audit](../../DetachAudit.lean) covers the general results. Use `python3 -B ../kernels/export.py detach` for the standalone Mathlib proof.
