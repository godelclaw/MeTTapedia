# How much does a pairwise observer lose?

Three states lie in a line. Each neighbour pair has dissimilarity zero. The endpoints have dissimilarity $3/5$, and all three together have dissimilarity one. An observer that stores only pair values assigns each group the largest distance between any two members.

| Requirement | Least worst error | Distances on the two short edges and the long edge |
|---|---:|---|
| Fit every group with arbitrary pair values | $1/5$ | $0,0,4/5$ |
| Fit just the pairs with a metric | $1/5$ | $1/5,1/5,2/5$ |
| Fit every group with a single metric | $1/3$ | $1/3,1/3,2/3$ |

For the last row, error $d$ forces each short edge to be at most $d$. The triangle inequality bounds the long edge by $2d$. Fitting the triple requires $1-d\le 2d$. This example attains the largest possible ratio **$5/3$** between joint error and the larger individual error.

The application to strategy choice is literal under the [reading semantics below](#what-the-grade-buys). Pairwise indistinguishability can conceal a distinction that first matters after several actions.

## Exact worst joint error

Use a rational dissimilarity $g(S)\in[0,1]$ for every finite group of inputs, increasing under inclusion and zero on sets of size at most one. A pair observer is a [tolerance in the distinction calculus](../../../../lean/mettapedia/Mettapedia/Cybernetics/DistinctionCalculus/Basic.lean), with dissimilarity given by one minus similarity. We use “metric” in the same sense as that development. Distinct states may have distance zero. A group's predicted value is its diameter.

Suppose that, for groups of at most $b$ points,

- some pair observer fits all groups within additive error $r$, and
- some metric fits all original pair values within error $m$.

For $b\ge 3$, $0\le r\le 1/2$ and $m\ge 0$, the [exact uniform guarantee](../../../../lean/mettapedia/Mettapedia/Cybernetics/DistinctionCalculus/MetricSharp.lean) for fitting all groups with one metric is

$$\boxed{\max\{r,\min\{1/3,m+2r/3\}\}}.$$

The [upper bound](../../../../lean/mettapedia/Mettapedia/Cybernetics/DistinctionCalculus/JointError.lean) holds on arbitrary carriers. For the uncapped branch take a metric $t$ fitting the pairs. At proposed joint error $d\ge r$ with $3d\ge 3m+2r$, set $u=d-m$. On distinct points take the least of $1$, $g(\{x,y\})+d$ and $t(x,y)+2u$. Each leg of a detour through a third point still pays at least $t(x,y)+u$ unless clipped at one. The two legs cover the two margins on the direct edge. This [interpolation](../../../../lean/mettapedia/Mettapedia/Cybernetics/DistinctionCalculus/MetricInterpolation.lean) satisfies the triangle inequality. If $d\ge 1/3$, starting with the zero metric and margin $d$ suffices instead.

For sharpness let $p=\min(3m,1-2r)$. Give the endpoints distance $p$, both other pairs zero, and the triple value $p+2r$. [The three-point calculation](../../../../lean/mettapedia/Mettapedia/Cybernetics/DistinctionCalculus/ThreePoints.lean) gives individual errors $r$ and $p/3\le m$. The required joint error is $\max(r,(p+2r)/3)$. This proves optimality for every pair of upper bounds. The bound also covers the full range of possible first errors since the constant off-diagonal value $1/2$ always fits within $1/2$.

## What the grade buys

The [strategy comparison theorem](../contingent) concerns visible verification, $q$ actions, deadline $n$ and arbitrary choices among all compatible readings. For a threshold $a\ge0$, let a sensor report **any finite group containing the actual input with value at most $a$**. A finite set $S$ can receive a common report exactly when $g(S)\le a$.

[The operational theorem](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/SensorGrade.lean) equates these two statements for $d\ge0$.

1. For all $S$ of size at most $q^n$, $h(S)\le g(S)+d$.
2. At every threshold $a\ge0$ and on every such task, success with the sensor for $h$ at $a+d$ implies success with the sensor for $g$ at $a$.

The shift is paid once for the whole run even if a reading is taken before every action. The theorem compares **existence** of strategies. It does not bound the time needed to compute one. When both observers are diameters and $q^n\ge2$, [this criterion is exactly](../../../../lean/mettapedia/Mettapedia/Cybernetics/DistinctionCalculus/GroupTransfer.lean) the earlier [one-sided preservation grade](../../../../lean/mettapedia/Mettapedia/Cybernetics/DistinctionCalculus/PreservationGrade.lean) on a map of tolerances. The two-sided version compares absolute errors. The result uses the specified group readings. A tolerance by itself does not prescribe a physical reporting device.

## Which groups have to be stored?

In a dictionary of allowed groups, represent any set by the maximum stored value of a subset, with zero available for free. Under this representation [the least exact dictionary](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/SensorGradeEssential.lean) up to size $b$ contains exactly the groups of size 2 through $b$ whose value exceeds that of every proper subset. Retuning other entries cannot eliminate one of them.

For a prescribed dictionary $H$ and upward and downward tolerances $d,e\ge0$, an [exact feasibility test](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/SensorGradeOptimal.lean) is available. For every $S$ of size at most $b$ with $g(S)>e$, there must be a stored subset $T\subseteq S$ of size at least two with $g(S)\le g(T)+d+e$. Raising every eligible entry by $d$ and clipping at one attains the largest possible prediction. If $H$ includes all pairs and $g_H$ is the unadjusted maximum over the dictionary, the [least two-sided error on finite inputs](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/SensorGradeGap.lean) is

$$\tfrac12\max_{|S|\le b}\big(g(S)-g_H(S)\big).$$

This applies at every retained order $k\ge 2$. At order two the unadjusted maximum is the diameter of the original pairs. If these pairs already satisfy the triangle inequality, [requiring a metric costs nothing extra](../../../../lean/mettapedia/Mettapedia/Cybernetics/DistinctionCalculus/MetricApproximation.lean). For groups valued zero below size $m>2$ and one thereafter, the optimal pairwise error jumps from zero to $1/2$ when the deadline permits $m$ inputs to matter. [More general profiles](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/SensorGradeProfile.lean) allow multiple jumps.

## Exact error on a particular finite observer

Let $N$ be the number of inputs and $b\ge2$. For distinct $x,y$, let $L_\ell(x,y)$ be the minimum cost of a walk of exactly $\ell$ edges, charged the original pair values. Compute the following expression using zero for an empty outer maximum.

$$\max_{2\le |S|\le b}\ \min_{x\ne y\in S}\ \max_{1\le\ell<N}
\frac{g(S)-L_\ell(x,y)}{\ell+1}.$$

[This is the optimal joint error](../../../../lean/mettapedia/Mettapedia/Cybernetics/DistinctionCalculus/MetricRadius.lean). The one-edge term is nonnegative. At error $d$ each edge can increase by $d$ and the group can be underestimated by $d$, giving the denominator $\ell+1$. Every relevant group needs one pair for which **all** paths allow this much distance. Walks may pass through inputs outside the group. [Cycles can be deleted](../../../../lean/mettapedia/Mettapedia/Cybernetics/DistinctionCalculus/GroupWalk.lean) without increasing length or cost. A direct [Floyd–Warshall construction](../../../../lean/mettapedia/Mettapedia/Cybernetics/DistinctionCalculus/MetricClosure.lean) gives the greatest metric below the raised pair bounds. A positive optimum is [attained and witnessed by a single group](../../../../lean/mettapedia/Mettapedia/Cybernetics/DistinctionCalculus/MetricOptimum.lean) with a short obstructing path for every pair.

The length tables are reusable across groups. The group count itself can be exponential. These action and representation bounds give no separation of P and NP.

## Context and checks

The comparison starts with the existing formalization of Ben Goertzel's distinction calculus. It combines the [common-report complex](https://arxiv.org/abs/1608.05432) with ideas related to [higher-order network dissimilarities](https://arxiv.org/abs/1507.01994) and [diameter diversities](https://www.maths.otago.ac.nz/~dbryant/Papers/14Hypergraph.pdf). Here an arbitrary monotone group dissimilarity is allowed, without the additional axioms of a diversity. The pair-repair component is related to [metric nearness](https://doi.org/10.1137/060653391). The results above address the simultaneous group and metric constraint and its meaning for action deadlines. No claim of historical priority is needed.

[The independent checks](checks.py) compare 225 input triples with 15,625 candidate tolerances and 7,825 candidate metrics on exact integer grids, test the sharp example separately and check 1,400 group cutoffs by both path enumeration and closure. The grid comparisons are finite controls. [The general proofs](../../SensorGradeAudit.lean) and [the distinction calculus bridge](Bridge.lean) supply the universal statements.

From the repository root run `python3 -B tools/witness-rigidity/compatible/graded/checks.py`. From `lean/mettapedia` run

```sh
lake build Mettapedia.Combinatorics.WitnessRigidity.SensorGradeProfile \
  Mettapedia.Cybernetics.DistinctionCalculus.MetricOptimum \
  Mettapedia.Cybernetics.DistinctionCalculus.MetricSharp
lake env python3 -B ../../tools/witness-rigidity/replay.py SensorGradeAudit
lake env lean ../../tools/witness-rigidity/compatible/graded/Bridge.lean
```
