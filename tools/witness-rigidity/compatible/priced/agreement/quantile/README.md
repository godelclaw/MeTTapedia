# Which local laws can share a single ordered sample?

Three requests have two, three and two possible answers. Write four equally weighted slots in increasing order for each request.

| Request | Slot 1 | Slot 2 | Slot 3 | Slot 4 |
|---|---:|---:|---:|---:|
| A | 0 | 0 | 1 | 1 |
| B | 0 | 1 | 1 | 2 |
| C | 0 | 0 | 0 | 1 |

Every column satisfies $C\le A\le B$. The same four columns work for **every** additional constraint that admits the prescribed single-request counts and is closed under coordinatewise minimum and maximum. The constraint may involve several requests at once. A previously observed correlation may change.

## Statement

Take finite requests $i$ with possibly different finite ordered answer sets $A_i$. For each request fix nonnegative masses $\mu_i(a)$ with the same total $m\ge0$. The masses can lie in any linearly ordered abelian group. Each constraint $e$ has finitely many positions, each reading a specified request. Its legal tuples form a set $R_e$ closed under coordinatewise minimum and maximum. Repeated positions, arbitrary overlaps and infinitely many constraints are allowed.

[QuantileGluing](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/QuantileGluing.lean) proves that the following are equivalent.

1. For each constraint separately there is a law on legal tuples with the specified one-position marginals.
2. There is one law on global assignments satisfying every constraint with the specified one-request marginals.
3. Such a law exists with its positive support totally ordered by the coordinatewise order.

Here a law is a finite family of weights of total $m$. In particular integral input counts give integral weights. The sorted law is unique, including its positive support, and depends **only on the rows**. Unrestricted laws need not be unique.

[QuantileTwo](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/QuantileTwo.lean) proves the converse for a fixed choice of orders. A relation permits sorted realization of all feasible marginals if and only if it has both closure properties. It suffices to test integral laws of total two. Indeed, the two samples $x,y$ sort to $x\wedge y,x\vee y$. This characterizes the ordered construction. A relation failing this test could still admit another way of gluing local data.

## Two forms of negative evidence

**A cut.** For a nonempty stable relation $R$ and positive total, feasibility is equivalent to all implications
$$
(\forall y\in R,\ y_j\le b\ \Rightarrow\ y_i<a)
\quad\Longrightarrow\quad
\sum_{c\le b}\mu_j(c)\le\sum_{c<a}\mu_i(c).
$$
For a proposed tuple $x$, suppose for every $i,j$ there is $y^{ij}\in R$ with $x_i\le y^{ij}_i$ and $y^{ij}_j\le x_j$. Then $x=\bigvee_i\bigwedge_j y^{ij}$. Thus a forbidden tuple violates one such implication. At a positive atom of the sorted law the cumulative height $r$ satisfies
$$
\sum_{c<x_i}\mu_i(c)<r\le\sum_{c\le x_i}\mu_i(c)
$$
in every row. The violated implication would put $r$ strictly below itself. See [the separation lemma](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/QuantileImplication.lean) and [the height convention](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/QuantileWindow.lean).

**A cover.** Charge a request and answer pair its marginal mass. Every set of such pairs hitting every legal tuple must cost at least $m$. [QuantileExistence](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/QuantileExistence.lean) proves sufficiency as well, including zero total. It applies the [ordered packing theorem](../) and uses the fact that a cover of a full product contains a complete row. This avoids an assumption of rational masses or a common denominator.

## How many outcomes survive?

For at least one request, [QuantileBreaks](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/QuantileBreaks.lean) gives the exact cardinality of the sorted support
$$
\left|\bigcup_i\left\{\sum_{b\le a}\mu_i(b) : \mu_i(a)>0\right\}\right|
\le 1 + \sum_i \max(0, |\mathrm{supp}(\mu_i)|-1).
$$
Ties among cumulative heights count once. In the example the heights are $1,2,3,4$. [QuantileCuts](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/QuantileCuts.lean) proves that the sorted law simultaneously maximizes every lower orthant mass. Each orthant on the chain is cut out by a single coordinate. The proof uses [finite inversion](../) to recover individual weights.

## Context and checks

The ordered law is the classical [comonotone coupling at the upper Fréchet bound](https://wwwdocs.fce.unsw.edu.au/actuarial/research/papers/2005/Valdez_Dhaene-2005.pdf#page=17). Compare [Rival's representation and Siggers's preorder description](https://arxiv.org/abs/1412.0011) for the lattice structure, and [Kolmogorov, Thapper and Živný](https://arxiv.org/abs/1311.4219) for the broader theory of basic LP exactness. Here the focus is on preserving given marginals in a common order, with necessary tests, dual certificates and exact support in the same formalization. No bound on finding a good order or on unrestricted computation follows. There is no separation of P and NP.

From the Lean project directory run

```sh
lake build Mettapedia.Combinatorics.WitnessRigidity.QuantileTwo
lake env python3 -B ../../tools/witness-rigidity/replay.py QuantileAudit
```

From this directory run `python3 -B check.py`. The control checks the two-sample criterion for every one of the 4,096 relations on $3\times2\times2$. For the 320 closed relations it compares enumeration of all three-sample laws, the shared order, all cuts and all covers. There are 51,200 comparisons and 8,836 feasible cases. A second check compares local and global laws on three overlapping scopes with a repeated request. It finds the same 105 feasible profiles among 625.
