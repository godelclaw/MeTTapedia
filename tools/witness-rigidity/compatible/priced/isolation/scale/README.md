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
