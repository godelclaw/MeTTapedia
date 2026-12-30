# How many sets of questions can all be essential?

Let $F\subseteq 2^S$ be a finite family of binary oracles, represented by their differences from a fixed reference answer. The reference gives zero on every site and need not belong to $F$. For a set $Y\subseteq S$ consider three tests.

* **Ordered questions.** Can we order all of $Y$ so that at every step some oracle disagrees on the new question and agrees on every earlier one?
* **Representative sets.** Can we set a natural price on each coordinate so that each coordinate in $Y$ has a private oracle, one that disagrees there and at no other equally priced or cheaper coordinate of $Y$?
* **Peeling.** Does every nonempty $E\subseteq Y$ have a singleton intersection with some $d\in F$?

The three tests are equivalent. Write $\mathcal G$ for the sets that pass. The first test says that $Y$ has full [centered eluder rank](../observations/README.md). Prices in the second test may be chosen separately for each $Y$. For the third test, delete a singleton hit, order the remaining sites recursively and put the deleted site **last**. Conversely take a highest-priced site of $E$ and use its private oracle.

**Counting and equality.** We have $|\mathcal G|\ge |F|$, with equality exactly for $F=2^R$ for some $R\subseteq S$. The maximum size of a member of $\mathcal G$ is the eluder rank of $S$. The count includes the empty set.

For context, [Pajor's form of the shattering bound](https://www.cs.ubc.ca/~will/516/notes/lec20.pdf#page=2) already implies the inequality. Every shattered set passes the peeling test. The equality questions differ. For example $F=\{\varnothing,\{1\},\{2\}\}$ shatters exactly three sets, but all four sets are peelable. The difference can be exponential. On $n$ sites the empty set and all singletons shatter $n+1$ sets and give an admissible order on each of the $2^n$ subsets. Related dimension comparisons include [Li, Kamath, Foster and Srebro](https://arxiv.org/abs/2104.06970) and [Hanneke](https://proceedings.mlr.press/v247/hanneke24a.html).

The proof below controls the **excess** $|\mathcal G|-|F|$ by a vertex boundary. It also decomposes the [zero-hit shortfall](../rigidity/README.md#distance-to-an-optimal-filter) exactly. No sampling or computational assumption enters these results.

## The closure calculation

For any hypergraph $A$, use all implications $d\setminus\{i\}\Rightarrow i$ for $d\in A$ and $i\in d$. A set is closed if it respects all implications. A subset spans $J$ if every closed set containing it contains $J$. Closure classes partition the cube, since closed sets are closed under intersections. Two uses of this construction play different roles.

1. For the hypergraph $F$, a closed $J$ has complement with zero hits. Inside $J$ take $F[J]=F\cap 2^J$. The complements in $J$ of generators of $J$ are precisely the sets peelable for $F[J]$. Indeed, an obstruction to generation leaves a nonempty set of ungenerated sites without a singleton hit. Conversely such a set cannot be entered by any implication. Closure within $J$ agrees with the global calculation because $J$ is closed.
2. Let $\mathcal E$ consist of all nonempty sets with zero hits from $F$. The independent sets of $\mathcal E$ are exactly $\mathcal G$. Every $d\in F$ has complement closed for the implications of $\mathcal E$, since an edge missing just one site would have a singleton hit from $d$.

For a hypergraph with no empty edge, split its closed sets into independent ones and dependent ones $W$. Write $\partial\mathcal G$ for the inner vertex boundary, the independent sets with a neighbor outside. No closed independent set can be on this boundary.

If every edge has at least $k\ge1$ sites, each $J\in W$ supplies at least $k$ different boundary points. Choose a shortest edge $E\subseteq J$. For each $i\in E$, the set $E\setminus\{i\}$ is independent. While a complete edge remains in $J$, remove a member of that edge outside this protected set. The result $B$ is independent, contains $E\setminus\{i\}$ and omits $i$. Thus $B$ lies on the boundary and records the omitted site. Each deletion is reversible by one implication. Since $J$ is closed, $B$ generates exactly $J$. Distinct closed sets therefore contribute disjoint groups of points.

Applying this to $\mathcal E$ gives
$$
k|W|\le|\partial\mathcal G|,\qquad
|F|\le|\mathcal G|-|\partial\mathcal G|+|W|,\qquad
(k-1)|\partial\mathcal G|\le k(|\mathcal G|-|F|).
$$
The first two inequalities give the counting bound even at $k=1$. Restrict to the support $\bigcup F$, which preserves the peelable family. No singleton is now an obstruction, so take $k=2$. Equality of the two counts forces empty boundary. Since the empty set belongs to $\mathcal G$, adding one site at a time gives the whole cube, forcing $F$ to be that cube. The factor two is sharp already for $F=\{\varnothing,\{1,2\}\}$.

## Exact decomposition by closed sets

Every closed $J$ contributes $|F[J]|$ settings to the zero-hit score. Counting generators gives the other term and yields
$$
D_0(F)=\sum_{J\ \mathrm{closed\ for}\ F}
\bigl(|\mathcal G(F[J])|-|F[J]|\bigr).
$$
All summands are nonnegative by the boundary argument. In particular the top term alone bounds the inner boundary on the support. Each unused coordinate doubles $D_0$ and leaves the top term unchanged. The estimate applies directly to the individually prohibited coordinates in the [projection theorem](../rigidity/README.md#distance-to-an-optimal-filter).

The observation interpretation is exact for sequential access to bits against a specified reference. A circuit can combine answers in parallel, and these counts alone do not measure its size.

## Verification

* [TriggerSpanning](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TriggerSpanning.lean), [TriggerBoundary](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TriggerBoundary.lean), [TriggerRimBasis](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TriggerRimBasis.lean) and [TriggerExchange](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TriggerExchange.lean) prove `extend_free`, `enough_bases`, `rim_pack` and `stable_count`.
* [TriggerPeeling](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TriggerPeeling.lean), [TriggerPeelSpan](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TriggerPeelSpan.lean), [TriggerClasses](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TriggerClasses.lean) and [TriggerSlackSum](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TriggerSlackSum.lean) give `peel_bound`, `local_span`, `generator_card` and `closure_decomposition`.
* [TriggerPeelRim](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TriggerPeelRim.lean), [TriggerSupport](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TriggerSupport.lean) and [TriggerSupportScale](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TriggerSupportScale.lean) give `rim_weighted`, `boundary_defect`, `peel_on_support`, `defect_scale` and `peel_exact`.
* [TriggerPeelPrice](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TriggerPeelPrice.lean) and [TriggerPeelRank](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TriggerPeelRank.lean) connect to [EluderRank](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/EluderRank.lean) and [EluderExact](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/EluderExact.lean) via `peel_prices`, `peel_rank`, `rank_maximum` and `full_rank_count`.

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.TriggerPeelRank
lake env python3 -B ../../tools/witness-rigidity/replay.py TriggerPeelRankAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/peeling/peeling.py
~~~

[Declaration audit](../../../../TriggerPeelRankAudit.lean) · [Independent check](peeling.py)

The control exhausts all families through four sites. It computes closures directly, enumerates reachable sets by appending questions, counts shattered sets, and checks the boundary witnesses. On four sites, 5,530 families attain equality in the shattered-set bound and just 16 in the full-rank count. There are 6,674 families with full support and a nonempty obstruction. Six attain equality in the factor-two boundary bound using the total shortfall. The closure decomposition and the boundary packing grew out of joint work with GödelClaw.

## A vertex boundary estimate by interpolation

Here is a self-contained Lean proof of a classical consequence of [Harper's vertex-isoperimetric theorem](https://ktiml.mff.cuni.cz/~gregor/hypercube/hypercubes_lec12.pdf#page=4). The usual theorem identifies minimizing families in the simplicial order. Our proof interpolates between complete Hamming balls and uses just two slices. The estimate is sharp at each complete proper ball. It can be strict between balls. For example, eight vertices in the four-dimensional cube have inner boundary at least six, while interpolation gives five.

Let $B_k=\sum_{j<k}\binom nj$ in dimension $n$. Define the continuous, piecewise-linear function $L_n$ on $[0,2^n]$ by
$$
L_n(0)=0,\qquad L_n(B_{k+1})=B_k\quad(0\le k\le n).
$$
Every **proper** family of $m$ cube vertices has at most $L_n(m)$ interior vertices. A vertex is interior if it belongs to the family and every one-bit neighbor also belongs. Thus the inner boundary is at least $m-L_n(m)$. The formal endpoint $L_n(2^n)=2^n-1$ is deliberate. The full cube has all vertices interior, so it is excluded from this statement.

### The slice inequality

The slope of segment $k$ is $k/(n+1-k)$, including slope zero at $k=0$. Hence the function is increasing in the weak sense and convex. Split a proper family in dimension $n+1$ into slices of cardinalities $a\ge c$. Its number of interior points is at most
$$
\min(L_n(a),c)+\min(L_n(c),a).
$$
Each interior point must be interior in its own slice and have a copy in the opposite slice. If the larger slice is full, the smaller slice has size at most $2^n-1$. This absorbs the formal endpoint discrepancy. The base case in dimension zero has only the empty proper family.

At each integer size $m=a+c<2^{n+1}$, Pascal's identity gives a pair $u\ge v$ with
$$
m=u+v,\qquad v=L_n(u),\qquad L_{n+1}(m)=v+L_n(v).
$$
Indeed, a fraction of layer $k$ in dimension $n+1$ splits into the same fraction of layers $k$ and $k-1$ in the two slices. The very last segment is unnecessary because $m$ is a proper integer size. When $c\le v$, the expression is bounded by $c+L_n(c)\le v+L_n(v)$. Otherwise the pair $(a,c)$ lies between $(u,v)$ in the sense that $v\le c\le a\le u$, with the same sum. Convexity yields $L_n(a)+L_n(c)\le L_n(u)+L_n(v)$. This proves the claimed bound for arbitrary families.

At the midpoint the boundary interpolant equals
$$
b_n=\frac{(n+1)\binom n{\lfloor n/2\rfloor}}{2(\lfloor n/2\rfloor+1)}.
$$
The chords from the midpoint to the endpoints give $b_n\min(m,2^n-m)\le 2^{n-1}|\partial G|$ for every family $G$ of size $m$, including the full cube. This is the form needed for the stability argument.

### Verification

* [VertexCurvePascal](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/VertexCurvePascal.lean), [VertexCurveSlopes](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/VertexCurveSlopes.lean), [VertexCurveAffine](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/VertexCurveAffine.lean) and [VertexCurveConvex](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/VertexCurveConvex.lean) give `pascal`, `linear_piece`, `support` and `On.spread`.
* [VertexCurveInterpolate](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/VertexCurveInterpolate.lean) and [VertexCurveMerge](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/VertexCurveMerge.lean) give `split_curve` and `merge`. [VertexCurveSlices](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/VertexCurveSlices.lean) and [VertexCurveGate](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/VertexCurveGate.lean) prove the induction for arbitrary families, including the full-slice exception.
* [VertexCurveBalls](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/VertexCurveBalls.lean), [VertexCurveMedian](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/VertexCurveMedian.lean) and [VertexCurveIsoperimetry](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/VertexCurveIsoperimetry.lean) prove `interpolate_bound`, `boundary_ball`, `at_half`, `isoperimetry` and `isoperimetry_nat`.

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.VertexCurveIsoperimetry
lake env python3 -B ../../tools/witness-rigidity/replay.py VertexCurveIsoperimetryAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/peeling/boundary.py
~~~

[Declaration audit](../../../../VertexCurveIsoperimetryAudit.lean) · [Independent check](boundary.py)

The independent test counts neighbors directly in every family through dimension four. Of 65,535 proper families on four sites, 65 attain the interpolated bound. It also checks the scalar recurrence over every integer split through parent dimension eleven, with 525,824 unordered pairs of slice sizes at the last dimension.

## Distance from equality

Write $s=|\mathcal G|-|F|$ and measure distance by the number of words in a symmetric difference. For $n=|S|$, any positive integer $k$ gives some $R\subseteq S$ with
$$
|F\triangle 2^R|\le s\max\left(2^{k+1},\,1+\sqrt{\pi(n+4)/8}\,(1+1/k)\right).
$$
For each $a>\sqrt{\pi/8}$ and all sufficiently large $n$, this is at most $a\sqrt n\,s$ with a suitable $k$ depending only on $a$. The estimate is uniform over families, ground sets and references. In the original binary coordinates the comparison cube fixes its constant coordinates to the reference.

**A second use of the same bound.** For any hereditary test $H$ allowing the empty set of hits, replace $s$ by the shortfall from the best score, and $n$ by the number of sites whose singleton is forbidden. Then $R$ can be required to contain all individually allowed sites. This follows by the [projection argument](../rigidity/README.md#distance-to-an-optimal-filter) since $s\le D_0(F)$. No growth bound on the number of allowed sites is needed.

### Why there are two terms

Restrict first to the $r$ sites of the support. Compare $F$ to just two cubes, the singleton family containing the empty word and the whole support cube. The smaller of these distances is at most $|\mathcal G|$. When $s>0$ this follows from $|F|+1\le|\mathcal G|$, and at equality we already have a cube. The distance is also at most $2^r-|\mathcal G|+s$.

* If some obstruction $E$ has at most $k$ sites, each nonempty slice of $\mathcal G$ obtained by fixing all coordinates outside $E$ contains a boundary vertex. Indeed a member of maximum size misses at least one site of $E$. Thus $|\mathcal G|\le 2^k|\partial\mathcal G|\le 2^{k+1}s$.
* Otherwise $(k+1)s\ge k|\partial\mathcal G|$. Apply the midpoint inequality above to the two distances. The smaller one is at most $s+(2^{r-1}/b_r)|\partial\mathcal G|$.

The radius $\rho_r=2^{r-1}/b_r$ satisfies $\rho_{2j+1}=\rho_{2j}$ and $\rho_{2j}^2=W_j(j+1)^2/(2j+1)$ for the partial [Wallis product](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Analysis/Real/Pi/Wallis.html) $W_j$. This gives $\pi r/8\le\rho_r^2\le\pi(r+4)/8$. Choose $k$ with $\sqrt{\pi/8}(1+1/k)<a$, then let $n$ grow.

### Verification

* [VertexCurveSmallEdge](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/VertexCurveSmallEdge.lean), [VertexCurveApproximate](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/VertexCurveApproximate.lean) and [VertexCurveConstants](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/VertexCurveConstants.lean) prove `boundary_slices`, `near_boundary` and `full_rank_stability`.
* [VertexCurveWallis](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/VertexCurveWallis.lean) and [VertexCurveRoot](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/VertexCurveRoot.lean) compute `radius_square` and `square_bounds_all`.
* [VertexCurveUniform](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/VertexCurveUniform.lean) and [VertexCurveUpper](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/VertexCurveUpper.lean) give `excess_bound`, `mixed_bound`, `uniform_upper` and `hereditary_upper`.

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.VertexCurveUpper
lake env python3 -B ../../tools/witness-rigidity/replay.py VertexCurveUpperAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/peeling/stability.py
~~~

[Declaration audit](../../../../VertexCurveUpperAudit.lean) · [Independent check](stability.py)

The direct search through four sites compares the two candidates with every other cube. On four sites, another cube is strictly closer in 41,874 of the 65,520 noncube cases. The maximum over noncubes of the true minimum distance divided by the excess is $3/2$ in both dimensions three and four. The test also checks rational bounds on the radius through dimension 1,000.

## When the two losses coincide

The full-rank excess $s$ equals $D_0(F)$ precisely when every **proper** closed $J\subsetneq S$ has
$$
F[J]=2^A,\qquad A=\{i\in S:\{i\}\in F\}.
$$
Indeed, the remaining summands of the closure decomposition must all vanish. Each induced family must therefore be a cube. Its support is determined by its singleton members, and every closed set contains all members of $A$.

Here is a class where the geometry and both losses are exact. Start with **any** nonempty proper downset $L\subset 2^S$ and put $F=\{\varnothing\}\cup(2^S\setminus L)$. Then
$$
s=D_0(F)=|\partial L|-1,\qquad
\min_{R\subseteq S}|F\triangle 2^R|=\min(|L|,|F|)-1.
$$

**Boundary formula.** The proper closed sets are exactly the interior of $L$. If $J$ is proper closed, adding any missing site $i$ gives a set in $L$, since membership in $F$ would force $i$ into $J$. Downward closure gives all other neighbors. Conversely a missing-site implication would produce an outside word contained in such a neighbor of $J$, which is impossible. Each proper closed set induces only the empty word. Thus the zero-hit score is $|F|+|\operatorname{int}L|$, and the criterion above applies.

**Nearest cubes.** Set $b_R=2|L\cap 2^R|-2^{|R|}$. The cost of the $R$-cube is $|F|-2+b_R$. If $b_R>0$ the empty-support cube does at least as well. If $b_R\le0$, downward closure yields
$$
L\subseteq\{d\subseteq S:d\cap R\in L\},\qquad
b_S\le 2^{|S\setminus R|}b_R\le b_R.
$$
Hence the full cube does at least as well. For $\varnothing\ne R\subsetneq S$, a tie for optimality occurs exactly when $L$ has density one half and membership in $L$ depends only on the sites in $R$. To see necessity, $b_R$ is even, so it cannot tie the value $1$ at the empty support. Equality in the density comparison then forces $b_R=b_S=0$ and equality of the two families in the inclusion. These conditions also suffice.

### Verification

* [VertexCurveEquality](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/VertexCurveEquality.lean) gives `local_zero`, `remaining_defect` and `exact_at_top` for arbitrary families.
* [VertexCurveDown](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/VertexCurveDown.lean) and [VertexCurveLoss](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/VertexCurveLoss.lean) prove `Down.stable`, `Down.loss`, `Down.attains` and `Down.excess_boundary`.
* [VertexCurveNearest](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/VertexCurveNearest.lean), [VertexCurveEndpoints](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/VertexCurveEndpoints.lean) and [VertexCurveTies](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/VertexCurveTies.lean) give `Down.cost`, `Down.closest`, `Down.exact_distance` and `Down.proper_tie`.

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.VertexCurveTies
lake env python3 -B ../../tools/witness-rigidity/replay.py VertexCurveTiesAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/peeling/downsets.py
~~~

[Declaration audit](../../../../VertexCurveTiesAudit.lean) · [Independent check](downsets.py)

The direct test checks the equality criterion on all families through four sites. It finds 60,918 of 65,536 equalities in dimension four. Among the 166 nonempty proper downsets there, the search gives 32 pairs of a downset and an optimal nonempty proper support.

## Sharp leading constant

For **each** of the following comparisons the best uniform bound on distance per unit loss is $(\sqrt{\pi/8}+o(1))\sqrt n$.

* Count all sets of full centered eluder rank. The loss is the excess over the number of oracles. Distance is to the nearest cube based at that reference, and $n$ counts all sites.
* Count settings with no singleton hit. The loss is the deficit from $2^n$. Use the same distance and dimension.
* Count settings whose hits pass a hereditary test accepting the empty set. Measure distance to the nearest optimal filter. Here $n$ counts the individually prohibited sites and the worst case includes the zero-hit test.

The statement means that any larger coefficient works eventually, and every smaller one fails in **every** sufficiently large dimension. Zero loss gives zero distance. The upper estimate is [above](#distance-from-equality). GödelClaw suggested the following family for sharpness and the use of the shortest obstruction to recover the leading coefficient.

### Threshold examples

For $0\le k<n$ put $F_k=\{\varnothing\}\cup\{d\subseteq S:|d|>k\}$. This is the construction above for the complete ball of radius $k$. The boundary identity and nearest-cube formula yield
$$
s=D_0(F_k)=\binom nk-1,\qquad
\min_R |F_k\triangle 2^R|=\min(2^n-B_{k+1},B_{k+1}-1).
$$
Here $B_{k+1}=\sum_{i\le k}\binom ni$. At $k=\lfloor n/2\rfloor$ write $C=\binom nk$. The distance is $2^{n-1}-1$ for odd $n$ and $(2^n-C)/2$ for positive even $n$. Thus the fraction of all words requiring an edit tends to one half while the fractional deficit tends to zero.

For $n\ge2$ the Wallis estimates give $2^{n-1}/C\ge\sqrt{\pi n/8}$. In odd dimensions this is the earlier radius estimate. In dimension $2j$ the square of this ratio equals $W_j(2j+1)/4$. The distance is at least $(\sqrt{\pi n/8}-2)(C-1)$ for either parity. This proves sharpness for both losses. For hereditary tests take the predicate that accepts only the empty set.

### Verification

* [VertexCurveThreshold](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/VertexCurveThreshold.lean) gives `tail_defect`, `tail_excess`, `tail_nearest` and `tail_lower` at every threshold.
* [VertexCurveCentral](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/VertexCurveCentral.lean) and [VertexCurveLower](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/VertexCurveLower.lean) prove `central_lower`, `majority_distance`, `scaled_lower` and `uniform_lower`.
* [VertexCurveHereditary](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/VertexCurveHereditary.lean) gives `silent_loss` and `hereditary_lower`. The corresponding upper theorems are in [VertexCurveUpper](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/VertexCurveUpper.lean).

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.VertexCurveHereditary
lake env python3 -B ../../tools/witness-rigidity/replay.py VertexCurveHereditaryAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/peeling/thresholds.py
~~~

[Declaration audit](../../../../VertexCurveHereditaryAudit.lean) · [Independent check](thresholds.py)

The test runs all thresholds through dimension nine with direct closure, singleton and distance counts. As a numerical check using exact binomial coefficients, distance divided by excess and by $\sqrt n$ is 0.62666424 in dimension 65,535 and 0.62470633 in dimension 65,536. The limit is approximately 0.62665707.

## Changing the reference

For an arbitrary family $F$ let $F_z=\{d\triangle z:d\in F\}$. This describes responses that differ from a chosen reference $z$. A face of the cube with free sites $R$ has the form $\{d\triangle z:d\subseteq R\}$, so shifting the reference is an isometry of families for symmetric-difference distance. Define
$$
s_*=\min_{z\subseteq S}s(F_z),\qquad D_*=\min_{z\subseteq S}D_0(F_z).
$$
The minimum $s_*$ vanishes exactly for faces. We have $s_*\le D_*$, and choosing a minimizing reference gives a face within $a\sqrt n\,s_*$ edits for each $a>\sqrt{\pi/8}$ and all sufficiently large $n$.

### Every reference for an upper family with zero

Suppose $U$ is a nonempty proper upward-closed family, $F=U\cup\{\varnothing\}$ and $M=\bigcap_{d\in U}d$. Let $\mathcal G_z$ denote the full-rank sets at reference $z$. The exact rule is
$$
Y\in\mathcal G_z\quad\Longleftrightarrow\quad
Y\setminus z\in\mathcal G_0\quad\text{and}\quad
|Y\cap z\cap M|\le 1
\qquad (Y\subseteq S).
$$

For necessity, restriction to the zero sites preserves all disagreements there. Two mandatory one sites form a stopped pair. For sufficiency, take any nonempty test within $Y$. If it contains reference zeros, pick a singleton hit on its zero sites and retain every reference one by upward closure. On one sites alone the empty word handles a singleton. For two or more sites pick a nonmandatory $i$. Some word of $U$ omits it, so $S\setminus\{i\}$ is also in $U$ and differs just at $i$ on the test.

Every member of $\mathcal G_0$ contains at most one mandatory site in total, so $\mathcal G_0\subseteq\mathcal G_z$ at every reference. Hence $s_*=D_*=s(F)$ by the preceding boundary formula. The minimizing reference belongs to $F$.

### Thresholds

For $F_k$ at the zero reference, $\mathcal G_0$ consists of all sets of size at most $n-k$. Indeed, a set is peelable exactly when its complement is outside the interior of the ball of radius $k$. When $k+1<n$ the mandatory set is empty. With $m=|S\setminus z|$, one gets
$$
|\mathcal G_z|=2^{n-m}\sum_{j=0}^{n-k}\binom mj,\qquad
\operatorname{rank}_z(S)=n-m+\min(m,n-k).
$$
The hypothesis matters. For $k=n-1$, $F_k$ consists of the all-zero and all-one words. At the all-one reference any two sites give an obstruction despite the absence of zero sites.

### Verification

* [VertexCurveCenter](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/VertexCurveCenter.lean), [VertexCurveBest](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/VertexCurveBest.lean) and [VertexCurveOptimize](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/VertexCurveOptimize.lean) give `isometry`, `Down.minimum`, `Down.least_costs`, `rebase_zero` and `face_upper`.
* [VertexCurveMandatory](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/VertexCurveMandatory.lean), [VertexCurveZeros](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/VertexCurveZeros.lean) and [VertexCurveOnes](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/VertexCurveOnes.lean) prove `Down.mandatory_iff`, `Down.pair_bound`, `zeros_in` and `Down.at_reference`.
* [VertexCurveReference](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/VertexCurveReference.lean) and [VertexCurveRank](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/VertexCurveRank.lean) give `Down.criterion`, `centered_tail`, `centered_count` and `centered_rank`.

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.VertexCurveRank
lake env python3 -B ../../tools/witness-rigidity/replay.py VertexCurveRankAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/peeling/references.py
~~~

[Declaration audit](../../../../VertexCurveRankAudit.lean) · [Independent check](references.py)

The test constructs legal question orders directly for every upper family and reference through dimension four. Of the 2,656 family-reference pairs in dimension four, the search counts 413 triples of family, reference and question set where the zero-site test alone accepts incorrectly. It separately checks the exact rank and count formulas for all thresholds with $k+1<n$ and all references through dimension seven. The reference analysis builds on GödelClaw's observation about preserving singleton hits under a change of center.

## Allowing arbitrary completions

A **transversal** over $R\subseteq S$ contains exactly one word for every assignment to $R$. Equivalently it shatters $R$ and has $2^{|R|}$ words. This is the graph of any map from the free coordinates to the remaining ones. Every face qualifies.

For fixed free sites $R$ and arbitrary $F$, the closest such graph has distance
$$
|F|+2^{|R|}-2|\pi_R F|,\qquad
\pi_R F=\{d\cap R:d\in F\}.
$$
Choose a member of $F$ for every trace that occurs and any completion for the missing traces. All optimal graphs arise this way. This is an existence result with no bound on the complexity of the completion function.

### An exact optimum over all choices of free sites

Write $n=k+\ell+1$, with $1\le\ell$ and $2\ell\le n$. Then $F_k$ contains the zero word and all words missing at most $\ell$ ones. GödelClaw found that the minimum distance to a transversal, allowing the choice of $R$, is
$$
|F_k|-\binom{2\ell}{\ell}-2.
$$
It is attained at $r=|R|=2\ell$. Any minimizing graph must have $r>\ell$ and $2\ell-1\le r\le 2\ell$ and realize every trace of $F_k$ by a word of $F_k$.

Here is a projection proof. The number of traces on $R$ is
$$
|\pi_R F_k|=B_{\ell+1}(r)+\mathbf 1_{r>\ell},\qquad
B_{\ell+1}(r)=\sum_{j=0}^{\ell}\binom rj.
$$
Set all missing sites to one for the heavy traces. The separate zero word adds a trace precisely when $r>\ell$. Two balls of radius $\ell$ about opposite points of the $r$-cube have total size $2B_{\ell+1}(r)$. If $r>2\ell$ they are disjoint. Otherwise extend $R$ to $2\ell$ sites. Every word in the overlap is the projection of a word in the middle layer of that larger cube, since it has at most $\ell$ zeros and at most $\ell$ ones. Thus
$$
2B_{\ell+1}(r)\le 2^r+\binom{2\ell}{\ell}.
$$
Equality holds for $r=2\ell$. If two sites were dropped, two middle-layer words exchanging these sites would project to the same trace, precluding equality. Substitution gives the stated optimum.

### Stability with the best reference

The sharp leading coefficient $\sqrt{\pi/8}$ survives both freedoms simultaneously. One may minimize the excess or the zero-hit deficit over **all** references, and approximate by **arbitrary** transversals, with any free sites. The face upper bound suffices. For the matching lower bound take $k=\lfloor n/2\rfloor$ with $n\ge3$. Then $s_*=D_*=\binom nk-1$ and $\binom{2\ell}{\ell}\le\binom nk$. The exact optimum above is at least $(\sqrt{\pi n/8}-4)s_*$. This proves the matching asymptotic for every intermediate comparison class containing all faces and contained in the transversals.

### Verification

* [VertexCurveTransversal](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/VertexCurveTransversal.lean) and [VertexCurveGraph](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/VertexCurveGraph.lean) prove `Transversal.price`, `Transversal.tight`, `nearest_graph` and `face_graph`.
* [VertexCurveTraces](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/VertexCurveTraces.lean), [VertexCurveLayer](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/VertexCurveLayer.lean) and [VertexCurveLayerTie](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/VertexCurveLayerTie.lean) prove `trace_size`, `projection_layer`, `sparse_bound` and `sparse_tie`.
* [VertexCurveNearestGraph](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/VertexCurveNearestGraph.lean) and [VertexCurveGraphRate](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/VertexCurveGraphRate.lean) give `graph_min`, `graph_equality`, `majority_graph`, `graph_rate` and `graph_upper`.

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.VertexCurveGraphRate
lake env python3 -B ../../tools/witness-rigidity/replay.py VertexCurveGraphRateAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/peeling/transversals.py
~~~

[Declaration audit](../../../../VertexCurveGraphRateAudit.lean) · [Independent check](transversals.py)

The test compares every family with every graph through three sites, giving 26,880 pairs in dimension three when counted with the chosen free sites. It then computes every projection of the stated thresholds through dimension ten. It independently checks which dimensions attain the bound.

## The exact affine exception

A binary affine family here means a nonempty family closed under the symmetric difference of any three members. This is equivalent to being a translate of a binary linear subspace, by translating one member to zero. Every such family is a transversal. Take an inclusion-minimal set $R$ of sites separating its members. For each $i\in R$, two members agree on $R\setminus\{i\}$ and disagree at $i$. Adding their difference to a member flips exactly that trace bit. Hence all traces occur, and separation ensures uniqueness.

Keep $n=k+\ell+1$ and now assume $1\le\ell$ and $2\ell<n$. Put $C=\binom{2\ell}{\ell}$. The three exact minimum distances from $F_k$ are

| Comparison families | Minimum number of edits |
| --- | --- |
| All faces, including all choices of reference | $\lvert F_k\rvert-C$ |
| All nonempty binary affine subspaces | $\lvert F_k\rvert-C-2\mathbf 1_{n=2\ell+1,\ \ell\ {\rm odd}}$ |
| All transversals, including arbitrary completions | $\lvert F_k\rvert-C-2$ |

When the affine exception holds, the **unique** minimizing affine family is the set of all even-weight words. In particular for strict majority with the zero word added, the improvement over the best face occurs precisely at $n\equiv3\pmod4$ for $n\ge3$.

### Why parity is forced

Suppose an affine family attains the transversal optimum with $r$ free sites. We know $\ell<r\le2\ell$ and every possible trace of $F_k$ is realized in the intersection. Put $q=r-\ell$. The empty trace forces the zero word, so the family is linear. Every $q$-set on the free sites must extend by **all** the outside sites to meet the threshold. In particular an optimal face is impossible since a face containing zero sets every fixed bit to zero.

Take two such $q$-sets differing by one exchange and add their words. The outside coordinates cancel. This gives every pair on the free sites, hence every even subset there, without outside ones. By uniqueness of completion, every even trace of size at least $q$ must already be heavy. Thus $q$ is odd, and $q+1$ must exceed $k$. This forces $n=r+1=2\ell+1$ and $q=\ell$. Adding one forced word to the even subsets gives all the remaining even words in the ambient cube.

Conversely, in this case parity completion appends a one to every trace of size $\ell$. All larger traces are heavy already, and the empty trace gets the zero word. This attains the optimum.

The next possible distance for positive-dimensional families is two larger by parity of the symmetric difference. A point cannot improve the face bound either. A face with $2\ell$ free sites and every remaining site set to one attains the bound by the middle-layer identity.

GödelClaw supplied the parity argument. For context, [O'Donnell, *Analysis of Boolean Functions*, Theorem 5.19](https://arxiv.org/pdf/2105.10386#page=122) gives the full Fourier spectrum of ordinary odd majority, including the alternating sign of its correlation with parity. Here the zero word is added, dimensions may vary, and the comparison includes graphs of arbitrary completion functions. The proof uses projections and pair exchanges throughout.

### Verification

* [VertexCurveCoset](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/VertexCurveCoset.lean) and [VertexCurvePivots](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/VertexCurvePivots.lean) prove `minimal_sep`, `Coset.pivots` and `face_coset`.
* [VertexCurveForced](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/VertexCurveForced.lean), [VertexCurvePairs](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/VertexCurvePairs.lean) and [VertexCurveParity](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/VertexCurveParity.lean) prove `Optimal.force`, `Optimal.even`, `Optimal.parity` and `Optimal.not_face`.
* [VertexCurveEven](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/VertexCurveEven.lean), [VertexCurveUnique](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/VertexCurveUnique.lean) and [VertexCurveAttainment](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/VertexCurveAttainment.lean) give `even_graph`, `Optimal.unique`, `even_attains` and `affine_exact`.
* [VertexCurveGap](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/VertexCurveGap.lean) and [VertexCurveFace](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/VertexCurveFace.lean) finish the two minima via `integer_gap`, `face_lower`, `face_attains` and `affine_min`.

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.VertexCurveFace
lake env python3 -B ../../tools/witness-rigidity/replay.py VertexCurveFaceAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/peeling/affine.py
~~~

[Declaration audit](../../../../VertexCurveFaceAudit.lean) · [Independent check](affine.py)

The test uses reduced row echelon bases and all translates. It counts every nonempty affine family through seven sites and checks the total against the Gaussian binomial recurrence. In dimension seven there are 387,987 such families including 2,187 faces. At $\ell=3$ the best face and affine distances are 45 and 43 respectively. At $\ell=1,2$ they agree.
