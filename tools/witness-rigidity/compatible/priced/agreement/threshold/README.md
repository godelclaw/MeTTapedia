# When three atoms decide whether a budget survives sorting

Two binary readings have loss $+1$ at $00$ and $-1$ everywhere else. A law passes when its total loss is nonpositive. Sorting couples the two marginals in increasing order.

* Every passing law on at most two outcomes still passes after sorting. The only incomparable pair is $01,10$. Replacing equal weights on that pair by $00,11$ gives zero on the paired part and leaves a nonpositive remainder.
* Put a unit of mass on each of $01,10,00$. Sorting gives two units at $00$ and one at $11$. The loss goes from $-1$ to $+1$.

[The example](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ThreePointSharp.lean) attains a sharp general bound. **Three distinct input atoms always suffice to witness failure**, in any finite product of chains and for arbitrary finite real losses. The third atom can need more than one unit of mass.

## The local criterion

On a finite lattice $X$, put $u=x\wedge y$, $v=x\vee y$. Call $z$ aligned if it is comparable with each of $u,v$. A loss $f$ passes the test when for every such triple and every $t\ge0$,

$$
 f(x)+f(y)+t f(z)\le0
 \quad\Longrightarrow\quad
 f(u)+f(v)+t f(z)\le0.
$$

There is a [finite test](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ThreePointSign.lean). Inspect only pairs whose total loss strictly rises. Their input sum must be strictly positive with every aligned value nonnegative, or strictly negative with every aligned value nonpositive. In particular a zero sum can never rise. This takes at most cubic many tests in $|X|$ given the order, meet, join and arithmetic. A product presented by its factors can have exponentially many outcomes.

The signed example with rows $(-1,-1,-1)$ and $(1,-1,0)$ passes. Sorting the upper-right and lower-middle entries increases total loss from $-2$ to $-1$. Thus ordinary submodularity is strictly stronger. The zero threshold here is fixed. Other thresholds are handled by centering the loss, and requiring all thresholds recovers the [numerical comparison](../quantile).

## Why it works

Write $\langle p,g\rangle=\sum_x p(x)g(x)$ for any nonnegative finite weights $p$. A statistic is modular when $g(x)+g(y)=g(u)+g(v)$. A law is sorted when its positive support is a chain.

[Existence](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ThreePointSort.lean) holds on **every finite lattice**. For a passing input and a loss satisfying the test there is a sorted passing law with the same expectations of every modular statistic.

1. Among passing laws with those expectations, maximize the expected size of the principal lower set. This compact set has fixed total mass. Replacing equal positive weights on incomparable atoms by their meet and join strictly increases the objective. Hence every incomparable support pair must strictly raise the loss on replacement.
2. If the support has no positive loss, pairing the smaller weight leaves a passing law by the test at $t=0$. Otherwise there must be both signs.
3. In the mixed case every positive support atom is comparable with every negative one. Suppose $x,y$ are incomparable in the support. Their sum is nonzero. Take $x$ nonzero and $z$ of opposite sign. Then $x,z$ are comparable. If $z$ were comparable with $y$ as well, it would be aligned for the first pair and violate the sign condition.
4. Thus $z,y$ also raise the loss. The two rising pairs require opposite signs. Each output of either pair is aligned for the other pair, by monotonicity of meet and join and the shared $y$. The positive pair must have a positive output. The negative pair forbids it.

This last [obstruction](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ThreePointObstruction.lean) is the reason a fourth atom is unnecessary. The argument does not assume every single replacement in an arbitrary input is safe.

## Exactly which observers work?

An observer records $\langle p,A_i\rangle$ for each of its fixed statistics. It is **exact** when for every loss the local criterion is equivalent to transfer from every passing input to every sorted output with the same readings.

[Characterization](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ThreePointRepresentation.lean). Exactness holds precisely when the lattice is distributive and equality of readings is equivalent to equality of all modular expectations. For finitely many readings their [linear span](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ThreePointSpan.lean) must therefore equal the space of modular statistics. The decoder need not be linear. Total mass is [automatically observable](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ThreePointAutomatic.lean).

To see why, a loss forbidding every point except one rules out any two distinct observation columns being nonnegative multiples. Consequently a linear combination can give opposite signs on any distinct pair. Both signs of any readable loss pass the local criterion, so on this pair the combination must be modular. Perturbing it by any row proves modularity of that row. Sorting one of two observationally equal inputs now preserves the readings. Testing centered modular losses in both directions forces equality of normalized modular expectations. A nonzero law cannot have all readings zero, as one sees by sorting it and comparing with the zero input. Some common nonzero reading therefore fixes the scale. Finally two elements with the same meet and join with a third would have equal columns. The resulting cancellation law forces distributivity.

Conversely, on a distributive lattice modular upper-set indicators separate order failures. The expectation of each such indicator is a tail mass on a chain. They determine every sorted law. Existence above and uniqueness give sufficiency. Necessity follows by the three weights $1,1,t$ and their already sorted replacement. For an [arbitrary family of passing tests](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ThreePointUnique.lean), separate attainability at common readings implies simultaneous attainability in the unique sorted law.

The [minimum number of real readings](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ThreePointBasis.lean) is the number of $j$ with $j\le x\vee y$ implying $j\le x$ or $j\le y$, including the minimum when present. Their indicators $1_{j\le x}$ attain the bound. On a [product of nonempty finite chains](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ThreePointProduct.lean) it is $1+\sum_i(|X_i|-1)$, attained by mass and one tail probability per nonminimum level. This counts linear measurements on unnormalized real weights. It is neither a bit bound nor a lower bound against arbitrary input encodings.

## Other supports and conditional tests

Given a restricted output support $T$ in a rectangle, preserving the zero threshold from every plan to every plan on $T$ with the same marginals is [equivalent](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/LinearBudgetPair.lean) to row and column prices and some $\lambda\ge0$ satisfying

$$
 a_x+b_y\le\lambda f(x,y)\quad\text{everywhere},
 \qquad f(x,y)\le a_x+b_y\quad\text{on }T.
$$

This follows by [finite linear elimination](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/LinearBudgetTransfer.lean) for arbitrary observations and possibly different input and output domains. On a [mixed-sign support](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/LinearBudgetContact.lean) one necessarily has $\lambda=1$ and the plan minimizes loss. If all entries there are nonpositive the constraint is automatic. For a nonnegative support with some positive entry one needs an additive lower bound on $f$, nonnegative on the support and strictly positive on its positive entries. For all chain supports together the [three-atom theorem](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ThreePointPair.lean) replaces a possibly exponential family of certificates.

A zero violation probability transfers exactly when the allowed set is closed under meet and join. For $f(x,y)=a(x)1_V(y)$, ask that **both** upper and lower threshold tests transfer, allowing different initial plans. The [exact criterion](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/SortedBudgetFair.lean) is that $V$ be constant, or that $a$ have one weak sign and no pair in $\{a\ne0\}\times V$ be comparable with a pair in $\{a=0\}\times V^c$. In particular nonconstant conditioning and two active signs defeat every order.

## Context and checks

[Puccetti and Wang](https://sas.uwaterloo.ca/~wang/papers/2015Puccetti-Wang-STS.pdf) survey extremal dependence and [Bach](https://arxiv.org/abs/1511.00394) connects submodularity on products with transport. [Birkhoff's lattice representation](https://math.chapman.edu/~jipsen/summerschool/Birkhoff%201948%20Lattice%20Theory%20Revised%20Edition.pdf) supplies the classical background for the prime cuts. Linear elimination and additive dual prices are standard. The question pursued here is exact preservation of one half-space, including the converse restrictions it places on observers. No priority claim or unrestricted circuit lower bound follows.

Run `python3 -B atoms.py` here. It sorts full marginal samples of sizes two through four, independently of the local test. For losses in $\{-1,0,1\}$ the third weight needed to expose any local failure can be taken from $\{0,1,2\}$. Every result agrees.

| Shape | Losses | Submodular | Further passing losses | Smallest failing sample of size 2 / 3 / 4 |
|---|---:|---:|---:|---:|
| $2\times2$ | 81 | 50 | 7 | 18 / 6 / 0 |
| $2\times3$ | 729 | 222 | 70 | 345 / 90 / 2 |
| $2\times2\times2$ | 6,561 | 635 | 356 | 4,609 / 955 / 6 |
| $3\times3$ | 19,683 | 1,180 | 1,066 | 15,581 / 1,784 / 72 |

On the last grid an independent difference-constraints check on maximal chains agrees in every case. Both directions transfer on 88 of 216 conditional gates. From the Lean project directory run

```sh
lake build Mettapedia.Combinatorics.WitnessRigidity.ThreePointSharp Mettapedia.Combinatorics.WitnessRigidity.SortedBudgetLive Mettapedia.Combinatorics.WitnessRigidity.LinearBudgetContact
lake env python3 -B ../../tools/witness-rigidity/replay.py LinearBudgetAudit SortedBudgetAudit ThreePointAudit
```

## A conditional event has at most one interior breakpoint

Fix an event $S$ and a conditioning event $C$. Require $\Pr(S\mid C)\le b$, vacuously on null conditions. Let $E=1_{S\cap C}$, $G=1_C$. The loss is $E-bG$. Changing $b$ changes which inputs pass. A separate question is **whether sorting preserves passing**. In the open range $0<b<1$ this second answer can change only at $1/2$.

Let $\Delta$ be the sum at meet and join minus the sum on the input pair. [The spectrum theorem](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ConditionalGridSpectrum.lean) gives exactly three checks.

* The three-atom test passes at $1/2$.
* If some pair has $(\Delta E,\Delta G)=(1,2)$, require $b\ge1/2$.
* If some pair has $(\Delta E,\Delta G)=(-1,-2)$, require $b\le1/2$.

Indeed every point keeps its sign in this open interval. The local test depends only on the point signs and which exchanges rise. A rise satisfies $\Delta E>b\Delta G$. Both changes are integers between $-2$ and $2$. Only the two listed cases can change status in the interior. Any additional rise in the first case starts with two zeros. One in the second case starts with opposite signs. Either contradicts the local test. For a general affine family, the [interpolation lemma](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ConditionalGridSign.lean) shows the passing parameters form an interval within each fixed sign pattern.

On two ordered sets there is no two-unit change in $G$ precisely when the [rows of the conditioning relation are nested by inclusion](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ConditionalGridRows.lean). This condition is independent of the orders. In particular every rectangle has a single answer throughout the open range. At zero use the forbidden-pair test. At one the upper comparison is automatic.

For equality, one can ask whether every plan satisfying the exact target survives sorting. [This is equivalent](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ConditionalGridEquality.lean) to the two separate one-sided transfer properties. If a nonpositive plan could sort to a positive one, mix them in proportions making the loss zero. The same positive sorted law would witness failure of equality. Reverse signs for the other direction. The result holds for arbitrary recorded statistics and sorted outputs, including without uniqueness.

[All five cases](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ConditionalGridSharp.lean) occur on a $3\times3$ grid. Here $+$ means inside both events, $-$ means conditioned but outside $S$, and a dot means unconditioned. Rows run from low to high.

| Safe interior budgets | Rows | Number of tables |
|---|---|---:|
| None | `... ... ..+` | 17,437 |
| Only $1/2$ | `..- +.. .--` | 88 |
| $b\ge1/2$ | `... +.. .--` | 162 |
| $b\le1/2$ | `... ..- +..` | 384 |
| All | `+++ --- ---` | 1,612 |

The counts come from `python3 -B spectrum.py` in this directory. The script tests five interior rationals on each table by the independent path price criterion and compares them with the switch conditions. Exactly 10,395 tables have nested conditioning rows. Lean proves the classification over real budgets and the five examples. The enumeration is external. To check the extension from the Lean project directory run

```sh
lake build Mettapedia.Combinatorics.WitnessRigidity.ConditionalGridEquality
lake env python3 -B ../../tools/witness-rigidity/replay.py ConditionalGridAudit
```
