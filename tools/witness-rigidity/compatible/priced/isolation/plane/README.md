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

## Balancing every coordinate at once

Suppose there are $P$ subsets of size $K$ meeting all the lines. For any number of coordinates $r$ and any $n\le P^r$ there are $n$ distinct tuples of such covers with
$$
s^2\cdot\#\{\text{tuples containing } x\text{ at coordinate }j\}\le (n+s^2)K
$$
for every point $x$ and every coordinate $j$. For any two different tuples, there is a point in one and absent from the other at some coordinate, in each direction.

Act on tuples by the **same translation** at each coordinate. Covers are preserved because translation sends each line to a line in the same direction. Among translation invariant families of at least $n$ tuples, take one of minimum size. Removing any one orbit would leave fewer than $n$ tuples, so the family has at most $n+s^2$ members. This argument also works for orbits smaller than $s^2$. Point transitivity implies all point loads in a given coordinate are equal in the enlarged family. Double counting and restricting to any $n$ tuples gives the claim. Equal weights give the directed differences.

For the line columns there is a separate elementary balance rule. When $n\le dsw$, give each of the $ds$ lines at most $w$ copies. Every point appears in at most $dw$ columns and each direction accounts for at most $sw$ columns. The latter bound controls the number of columns needing separate treatment because parallel lines can miss each other.

### Verification of balance

* [ArrayPlaneOrbit](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayPlaneOrbit.lean) and [ArrayPlaneFrequency](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayPlaneFrequency.lean) give `portion`, `Stable.total` and `Stable.load` for finite group actions presented by their laws.
* [ArrayPlaneTranslate](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayPlaneTranslate.lean), [ArrayPlaneTuples](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayPlaneTuples.lean) and [ArrayPlaneAssignment](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayPlaneAssignment.lean) give `shift_add`, `tuples`, `directed` and `assign`.

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.ArrayPlaneAssignment
lake env python3 -B ../../tools/witness-rigidity/replay.py ArrayPlaneAssignmentAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/plane/orbits.py
~~~

[Declaration audit](../../../../ArrayPlaneAssignmentAudit.lean) · [Independent check](orbits.py)

The control checks point and direction loads for 5,976 prefix lengths. On the order-four grid it encounters orbits of sizes four, eight and sixteen, so assuming every orbit has full size would fail.
