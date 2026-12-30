# Asymptotic costs of bounded binary tests

Write $q=n/u$ for $n$ columns and row cap $u\ge2$. The [finite construction](../assembly/README.md) applies to both pair covers and binary arrays of strength two. The scale of the answer depends on the number of columns as well as $q$.

## Pair coverage uniformly in the cap

Let $C(n,u)$ require only the pattern $11$. As $q\to\infty$,
$$
\frac{C(n,u)}{q^2}-\frac{u}{u-1}\longrightarrow 0.
$$
This holds for arbitrary sequences of integer caps, including oscillating ones. Padding small rows to size $u$ gives the usual covering number for pairs when $u\le n$. For fixed block size the result is the pair case of the classical covering asymptotic. See [Gordon, Kuperberg, Patashnik and Spencer](https://arxiv.org/abs/math/9511224) for constructions for fixed block size and fixed strength. The proof here uses a fixed-size design followed by variable-size groups. Uniformity also follows from the fixed-size asymptotic by grouping and rounding, so the role of this result is to give a checked foundation for the four-pattern problem.

**Lower bound.** Count ordered pairs. Every row covers at most $u(u-1)$ of them. Thus $C(n,u)/q^2\ge u/(u-1)-1/q$.

**Upper bound.** Fix $b\ge2$ and $X>0$ with $u\le X\lfloor u/b\rfloor$. Use a [clique decomposition](../design/README.md#exact-balanced-graph-decompositions) on $P=b(b-1)L+1$ groups. There are $PL$ blocks with $b$ core groups each and no outer groups. Use $T=\lceil n/P\rceil$ columns per group. Take
$$
s=b!\left\lceil\frac{Xq}{P b!}\right\rceil+1,\qquad
t=\left\lceil\frac{3q}P\right\rceil+1.
$$
The integer inequalities $T\le s\lfloor u/b\rfloor$ and $T\le t\lfloor u/2\rfloor$ follow from the assumption on $X$ and $3\lfloor u/2\rfloor\ge u$. The finite bound gives $PLs^2+P\binom t2$ rows. Even replacing the binomial coefficient by $t^2$ and adding one row, the limiting coefficient is
$$
\frac{LX^2+9}{P}.
$$
By fixing $L$ sufficiently large before taking $q$ large, this falls below any prescribed constant above $X^2/(b(b-1))$.

For a fixed $u$ use $b=X=u$. For uniformity, first choose a large $b$ and set $X=b+1$. This handles **all** $u\ge b^2$ with limiting coefficient arbitrarily close to one. The remaining finitely many caps have a common threshold by taking a maximum.

### Verification

* [ArrayScaleRound](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayScaleRound.lean), [ArrayScaleGroups](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayScaleGroups.lean) and [ArrayScalePrice](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayScalePrice.lean) prove `side_rate`, `slots` and `affordable`.
* [ArrayScaleSupply](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayScaleSupply.lean) and [ArrayScaleReplication](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayScaleReplication.lean) transfer strict margins to finite schedules.
* [ArrayScaleClique](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayScaleClique.lean), [ArrayScaleFactor](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayScaleFactor.lean), [ArrayScaleUniform](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayScaleUniform.lean) and [ArrayScalePairs](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayScalePairs.lean) give `pair_bound`, `fixed`, `pair_upper`, `pair_count` and `pair_limit`.

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.ArrayScalePairs
lake env python3 -B ../../tools/witness-rigidity/replay.py ArrayScalePairsAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/scale/pairs.py
~~~

[Declaration audit](../../../../ArrayScalePairsAudit.lean) · [Independent check](pairs.py)

The control builds grids from clique decompositions on 3, 7 and 13 groups and checks 93,288 pairs. It also checks 182,528 rounding and counting inequalities with rational arithmetic. The cap $u=3$ shows why replacing the factor three in the choice of $t$ by two can leave too few slots.

## The exact crossover for four patterns

Let $M(n,u)$ require all four binary patterns on every pair. Put
$$
A=\frac{\log n}{q\log q},\qquad f(\alpha)=\frac{1+\sqrt{1+4\alpha^2}}2.
$$

**Theorem.** If $q\to\infty$ and $A\to\alpha$ with $0<\alpha<\infty$, then
$$
\frac{M(n,u)}{q^2}\longrightarrow f(\alpha).
$$
In particular $\log n\sim q\log q$ gives the golden ratio. The same coefficient holds for the **least number of terms** of a monotone DNF agreeing on inputs with at most two zeros in the [core and padding encoding](../families/README.md) at width $n+u(k+1)+k$, using $k+2$ padding variables per column.

The [spread lower bound](../spread/README.md#a-quadratic-lower-bound-in-the-transition-region) applies even to different intersecting column supports with no antichain requirement. The construction below attains it with both directed differences as well. This also identifies the cost for distinct intersecting supports in this regime. The classical [uncapped extremum](https://arxiv.org/abs/1111.0587) and the [regular uniform setting](https://arxiv.org/abs/1709.10462) have different hypotheses.

### Choosing the roles

Fix $C>c=f(\alpha)$. At the desired fraction $y=\alpha/c$ of outer roles one has
$$
0<y<1,\qquad c(1-y^2)=1,\qquad \alpha(1-y^2)=y.
$$
Take a large integer $v$, $r=\lceil yv\rceil$ outer roles, $b=v-r$ core roles, and put $D=b(b-1)+2br=v^2-r^2-b$. Then
$$
(1-y^2)v^2-4v\le D<(1-y^2)v^2.
$$
Consequently $v^2<CD$ and $\alpha D<rv$ for large $v$. The rounding direction guarantees the second inequality. One can choose $X>v$ and $0<\varepsilon<1$ so that
$$
b+r(1+\varepsilon)<X,\qquad X^2<CD,\qquad \alpha D<r(1-\varepsilon)X.
$$

Choose a [schedule](../design/README.md#a-schedule-of-two-roles) on $P=DL+1$ groups. Take $L$ large enough that
$$
\frac{LX^2+9}{P}<C,\qquad \frac{rL(1-\varepsilon)X}{P}>\alpha.
$$
All these parameters are now fixed.

### Realizing the bounds

Use $T,s,t$ as in the pair proof. In particular $s/q\to X/P$. The [grid count](../plane/README.md#many-small-supports) gives a weight $m\le(1+\varepsilon)s$ with at least $\exp((1-\varepsilon)s\log s)$ point covers. The log of the available tuple count divided by $q\log q$ has lower limit at least $rL(1-\varepsilon)X/P$. This exceeds $\alpha$, giving enough tuples even for $n$ columns in one group.

The literal row-cap proof takes $w=\lceil T/s\rceil$. It suffices to have
$$
\bigl(b+r(1+\varepsilon)\bigr)(T+s^2)\le su.
$$
Indeed $sw\le T+s$ and the remaining load comes from the outer groups. Positive limiting intensity implies $n\ge q^3$ eventually, so $T+s^2\le n/P+1+O(q^2)$ while $su\ge Xn/P$. The strict margin absorbs both rounding and partial translation orbits.

The [finite bound](../assembly/README.md#a-finite-bound) now gives fewer than $Cq^2$ rows for all large $q$. The proof actually supplies a common threshold throughout an interval $[\alpha/2,\beta]$ for some $\beta>\alpha$. The weighted rewriting assertion follows from an exact equality of integer minima at each size.

### Verification of the crossover

* [ArrayScaleFraction](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayScaleFraction.lean) and [ArrayScaleRoles](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayScaleRoles.lean) give `root_eq`, `rounded_fraction`, `roles` and `margins`.
* [ArrayScaleLoad](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayScaleLoad.lean), [ArrayScaleRoom](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayScaleRoom.lean) and [ArrayScaleGain](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayScaleGain.lean) give `sufficient`, `eventual_room`, `gain_rate` and `sufficient_count`.
* [ArrayScaleRealize](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayScaleRealize.lean) and [ArrayScaleCrossover](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayScaleCrossover.lean) give `enough`, `neighborhood`, `crossover`, `golden_ratio` and `exact_rewrite`.

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.ArrayScaleCrossover
lake env python3 -B ../../tools/witness-rigidity/replay.py ArrayScaleCrossoverAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/scale/joint.py
~~~

[Declaration audit](../../../../ArrayScaleCrossoverAudit.lean) · [Independent check](joint.py)

The arithmetic control brackets the root and realizes strict upper margins at 640 choices of intensity and mesh size. It uses integer square roots and rational arithmetic, checking also the exact finite deficit $b v^2/D^2$ in the relation between $v^2/D$ and $rv/D$. The trial replications test inequalities only. Their orders need not be prime.

## A single law over the entire range

Set
$$
q=n/u,\qquad z=\frac{u}{u-1},\qquad A=\frac{\log n}{q\log q}.
$$
For **all** integer caps $u\ge2$ and $q\to\infty$ the minimum number of rows realizing all four patterns on every pair is
$$
\boxed{M(n,u)=(1+o(1))q^2\,\frac{z+\sqrt{z^2+4A^2}}2.}
$$

The relative error is uniform. Given any positive tolerance, one threshold on $q$ works for all $n,u\ge2$. The same threshold works for the equivalent term minima above, uniformly in the padding parameter and the initial covering array. The assertion concerns the leading asymptotic term. For small $q$ use the finite bounds.

Here are the three limiting regimes, where $q$ always tends to infinity.

| Intensity | Asymptotic conclusion |
|---|---|
| $A\to0$ | $M/q^2-u/(u-1)\to0$, including caps that oscillate |
| $A\to\alpha$ with $0<\alpha<\infty$ | $M/q^2\to f(\alpha)$ |
| $A\to\infty$ | $M\sim q\log n/\log q$ |

### Proof at the two ends

Write $Y=M/q^2$ and $Z=C(n,u)/q^2$ for the pair-cover price. For $q>1$,
$$
Z\le Y\le Z+(1+2/q)(A+1/q)+1/q^2,\qquad
A\le Y(1+1/\log q).
$$
For the upper estimate append a completely separating system to a pair cover, and then one empty row. With $k=\lceil\log n/\log q\rceil$ and $h=\lceil q\rceil$, there are at least $h^k$ supports of size $k$ on $(h+1)k$ points. The [balanced uniform construction](../families/README.md) chooses $n$ such supports with point loads at most $u$. This is a finite application of the dual antichain method for [completely separating systems](https://ris.cdu.edu.au/ws/portalfiles/portal/27237104/Thesis_CDU_22697788_Phanalasy_O.pdf#page=18).

For the lower estimate the antichain bound gives some $k\le M/q$ with $n\le\binom Mk$. The single $k$-term of $(1+1/q)^M$ implies $\log n\le k\log q+M/q$. This also explains why the intensity uses $\log q$.

The pair theorem and these estimates settle both ends. In the middle $u\to\infty$ and the crossover theorem applies. Given any subsequence, either its intensity tends to infinity or it visits a bounded interval infinitely often. In the latter case pass to a subsequence with a finite intensity limit. Every such case gives relative limit one. If a single threshold failed for some tolerance, taking counterexamples with $q>i$ for successive $i$ would contradict this sequence result.

### Verification of the uniform law

* [ArrayScaleInformation](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayScaleInformation.lean), [ArrayScaleDigits](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayScaleDigits.lean) and [ArrayScaleSandwich](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayScaleSandwich.lean) prove `information`, `separator`, `entropy` and `split`.
* [ArrayScaleForecast](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayScaleForecast.lean), [ArrayScaleSparse](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayScaleSparse.lean), [ArrayScaleMiddle](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayScaleMiddle.lean) and [ArrayScaleDense](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayScaleDense.lean) give the common expression and the limits `sparse`, `middle_relative` and `dense`.
* [ArrayScaleAll](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayScaleAll.lean) and [ArrayScaleThreshold](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayScaleThreshold.lean) prove `uniform`, `array_uniform` and `terms_uniform`.

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.ArrayScaleThreshold
lake env python3 -B ../../tools/witness-rigidity/replay.py ArrayScaleThresholdAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/scale/envelope.py
~~~

[Declaration audit](../../../../ArrayScaleThresholdAudit.lean) · [Independent check](envelope.py)

The control checks six exact minima on three to five columns and 252 integer separation budgets. At $u=2$ and $n\ge4$ every pair must appear as a row, and all pair rows suffice. Here $M/q^2=2-1/q$, exposing the error from replacing $z$ by one throughout.
