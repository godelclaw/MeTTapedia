# Point sets that see every line

An ingredient for [capped binary arrays](../spread/README.md#a-quadratic-lower-bound-in-the-transition-region) is a family of many different small supports. Each must meet a prescribed collection of lines. This gives many ways to encode a column while ensuring it intersects every column represented by a line.

Fix $d\ge1$. On the plane $(\mathbb Z/s)^2$ take the $ds$ lines
$$
y=ix+j,\qquad 0\le i<d,\quad j\in\mathbb Z/s.
$$
Assume that differences between distinct slopes are units modulo $s$. This is automatic for $s\equiv1\bmod d!$, so orders with this property are available with bounded additive gaps.

## Many small supports

For every $\varepsilon>0$ and all sufficiently large such $s$, there is an integer $K\le(1+\varepsilon)s$ such that at least
$$
\exp((1-\varepsilon)s\log s)
$$
different $K$-point sets meet every line. The scale of $K$ is forced by the $s$ disjoint horizontal lines.

**Proof.** View the lines as vertices and the $d$ lines through each point as an indexed edge. This hypergraph is $d$-uniform, $s$-regular and has pair degree at most one. For fixed $0<\eta<1$ put $\ell=\lfloor(1-\eta)s\rfloor$. The [matching count](../nibble/README.md#counting-almost-perfect-matchings) gives at least $(s(\eta/8)^d)^\ell/2$ matchings of this size once $s$ is sufficiently large.

Each matching misses $d(s-\ell)$ lines. Add one point on each missed line, then pad with unused points to reach exactly $K=\ell+d(s-\ell)$. A completed set contains at most $2^K$ original matchings. Consequently the logarithm of the number of completed sets is at least
$$
\ell\log(s(\eta/8)^d)-(K+1)\log 2\ \ge\ (1-\eta)s\log s-O_{d,\eta}(s).
$$
Choose $\eta<\min(1,\varepsilon,\varepsilon/d)$ and take $s$ large. This suffices for both inequalities.

The matching input here is weaker than recent results on [matching statistics](https://arxiv.org/abs/2611.17197) and [near-spanning matchings in Latin squares](https://arxiv.org/abs/2609.11006) in their respective settings. The desired objects allow repeated coverage, require every line to be hit and have a common prescribed weight. The completion estimate also holds for arbitrary regular uniform multihypergraphs with a feasible padding budget.

### Verification

* [ArrayPlaneCovers](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayPlaneCovers.lean) gives `complete` and `cover_bound`.
* [ArrayPlaneSlopes](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayPlaneSlopes.lean), [ArrayPlaneLines](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayPlaneLines.lean) and [ArrayPlaneRegular](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayPlaneRegular.lean) give `factorial_good`, `Good.meet`, `Good.unique` and `Good.regular`.
* [ArrayPlaneBudget](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayPlaneBudget.lean), [ArrayPlaneReservoir](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayPlaneReservoir.lean), [ArrayPlaneEntropy](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayPlaneEntropy.lean) and [ArrayPlaneLimit](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayPlaneLimit.lean) give `budget_le`, `Good.count`, `Good.entropy` and `large_palettes`.

From `lean/mettapedia` run

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.ArrayPlaneLimit
lake env python3 -B ../../tools/witness-rigidity/replay.py ArrayPlaneLimitAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/plane/torsion.py
~~~

[Declaration audit](../../../../ArrayPlaneLimitAudit.lean) · [Independent check](torsion.py)

The control tests 115 grids, including nonunit slope differences that destroy the intersection rule. It exhausts the matching and coverage problems on four small grids. For $s=5,d=3,\ell=4$ it finds 75 matchings and 9,600 covering sets of size seven, and checks that every point has the same frequency.
