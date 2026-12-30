# Local observations in the Rödl nibble

A multihypergraph has indexed edges. Distinct indices may have the same endpoints. Suppose every edge has $k\ge1$ vertices, every vertex lies in $D>0$ edges and any two different vertices lie together in at most $\delta D$ edges. A random set $L$ records the vertices that are still live. The law of $L$ may be arbitrary on a finite sample space.

Independently mark each edge with probability $1-\exp(-\varepsilon/D)$, where $\varepsilon\ge0$. An edge is live if all its vertices are live. Delete every vertex of every marked live edge, including those involved in collisions. Call the resulting live set $L'$.

## A closed system of small survival tests

Let $r=\max(1,2k-2)$. Suppose $0\le h\le1$ and
$$
\left|\Pr[S\subseteq L]-h^{|S|}\right|\le\rho
\qquad (|S|\le r).
$$
Then the **same tests** on $L'$ satisfy the same inequalities with parameters
$$
h'=h\exp(-\varepsilon h^{k-1}),\qquad
\rho'=\rho+\varepsilon\left(r\sqrt{3\rho+k\delta}+r^2\delta\right).
$$
These are absolute errors. The test size stays fixed over arbitrary iteration. For a fixed number of rounds starting with all vertices live, the error bound tends to zero with $\delta$. No estimate uniform in an unbounded number of rounds follows from this recurrence.

### The two links

For a fixed vertex $v$, count edges through $v$ whose **other** endpoints are all live. Write $Z_v$ for the result. It agrees with the live degree when $v$ is live. It is defined even when $v$ is absent. This distinction saves one vertex in every test.

For $e\ni v$, set $B_e=e\setminus\{v\}$ and $X_e=\mathbf{1}_{B_e\subseteq L}-h^{k-1}$. When $B_e$ and $B_f$ are disjoint, the three tests on $B_e,B_f,B_e\cup B_f$ give $\mathbb E[X_e X_f]\le 3\rho$. Each $e$ has at most $k\delta D$ exceptional partners through $v$ by adding the codegrees with the other endpoints of $e$. Use $X_e X_f\le 1$ on these pairs. Therefore
$$
\mathbb E (Z_v-Dh^{k-1})^2 \le D^2(3\rho+k\delta).
$$

On $S\subseteq L$, let $Y$ count distinct live edges touching $S$. The sum of the $Z_v$ for $v\in S$ overcounts $Y$ by at most $|S|^2\delta D$. The exact conditional survival probability is $\exp(-\varepsilon Y/D)$. The map $x\mapsto\exp(-x)$ is 1-Lipschitz on the nonnegative axis. Use the triangle inequality and Cauchy–Schwarz to compare this probability, weighted by $\mathbf{1}_{S\subseteq L}$, with $\exp(-\varepsilon |S|h^{k-1})$ weighted by the same indicator. This gives the stated error.

### Relation to matching theory

The [Rödl nibble and Pippenger matching theorem](https://people.maths.ox.ac.uk/keevash/papers/designsI.pdf#page=10) are classical. See also [counting nearly perfect matchings](https://www.sciencedirect.com/science/article/pii/S0012365X99001272) and work on [quantitative bounds using higher codegrees](https://arxiv.org/abs/2511.11375). Here the question is what a bounded collection of observations of an arbitrary intermediate law can certify about the next round. The calculation uses exact regularity, allows parallel edges and tests the distribution without conditioning on a good history.

### Verification

* [NibbleMeans](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/NibbleMeans.lean), [NibbleRegular](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/NibbleRegular.lean) and [NibbleSurvival](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/NibbleSurvival.lean) give `mean_abs`, `Regular.extra` and `Accurate.centered`.
* [NibbleStar](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/NibbleStar.lean), [NibbleDeviation](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/NibbleDeviation.lean) and [NibbleExposure](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/NibbleExposure.lean) give `Accurate.star_bound`, `Accurate.deviation_sq` and `Regular.exposure`.
* [NibbleForecast](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/NibbleForecast.lean) and [NibblePropagation](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/NibblePropagation.lean) give `Regular.forecast_bound` and `Accurate.propagate`.
* [NibbleSampling](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/NibbleSampling.lean), [NibbleRound](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/NibbleRound.lean) and [NibbleInvariant](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/NibbleInvariant.lean) prove the product law, `exact_forecast`, `Accurate.advance` and `error_continuous`.

From `lean/mettapedia` run

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.NibbleInvariant
lake env python3 -B ../../tools/witness-rigidity/replay.py NibbleInvariantAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/nibble/survival.py
~~~

[Declaration audit](../../../../NibbleInvariantAudit.lean) · [Independent check](survival.py)

The control exhausts 35,968 histories on four examples including the Fano plane and a triangle with parallel edges. It compares 242 small-set probabilities with direct deletion and checks the degree moment. A separate three-edge star shows how agreement on all triples can fail to predict the next singleton. With marking probability one half, the two center survival probabilities are $343/1024$ and $91/256$.

## The test order is sharp

Fix $k\ge2$ and $c<1/8$. For every sufficiently large integer $D$ there is a $k$-uniform $D$-regular hypergraph of pair degree at most one with two distributions of live sets such that

* both distributions give $\Pr[S\subseteq L]=2^{-|S|}$ whenever $|S|<2k-2$,
* after the **same one round** at $\varepsilon=2^{k-1}\log 4$, the two survival probabilities of a specified vertex differ by more than $c$.

In particular, identical reports through order $2k-3$ cannot determine even the next singleton probabilities up to vanishing error. Together with [the propagation theorem](#a-closed-system-of-small-survival-tests), this gives the exact threshold for predicting a round from approximate product survival tests on arbitrary input laws. There is no claim that both initial distributions arise during a process starting from the fully live set.

### The separating distributions

Fix a center $v$. The $D$ links obtained by deleting $v$ from its incident edges are disjoint blocks of size $k-1$. Under the first law every vertex is independently live with probability $1/2$. For the second law, use one bit per vertex with zero meaning live. Sample uniformly subject to the condition that all block parities are equal to one shared bit.

Any partial assignment on fewer than $2(k-1)$ vertices fixes at most one entire block. Choose the shared bit accordingly, then fill a free position in every remaining block to satisfy the parity equation. The restrictions to the given positions are uniform since any two completions translate their respective fibers bijectively. The union of two links reveals the constraint.

With probability $1/4$ the center is live and the shared bit is one. In that case every incident edge already has an absent vertex, so the center survives **every** marking. Under the independent law the propagation bound puts the center's next survival probability at most $1/8+o(1)$ as $D$ grows, using $\delta=1/D$. The two estimates prove the separation.

To realize all degrees, take vertices to be the coordinate lines of the $k$-dimensional grid of side $D$. Each grid point indexes the edge consisting of its $k$ coordinate lines. Two different lines meet in at most one point. No restriction on the arithmetic of $D$ is needed.

### Verification of sharpness

* [NibbleBlocks](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/NibbleBlocks.lean), [NibbleParity](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/NibbleParity.lean) and [NibbleUniform](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/NibbleUniform.lean) give `Apart.short`, `Apart.flip` and `Apart.marginal`.
* [NibbleProtected](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/NibbleProtected.lean), [NibbleContrast](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/NibbleContrast.lean) and [NibbleSeparation](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/NibbleSeparation.lean) give `Apart.quarter`, `protected_center`, `Regular.contrast` and `Regular.gap`.
* [NibbleGrid](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/NibbleGrid.lean), [NibbleLinear](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/NibbleLinear.lean) and [NibbleSharp](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/NibbleSharp.lean) give `Grid.axes_star`, `Grid.linear`, `Grid.regular` and `sharp`.

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.NibbleSharp
lake env python3 -B ../../tools/witness-rigidity/replay.py NibbleSharpAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/nibble/parity.py
~~~

[Declaration audit](../../../../NibbleSharpAudit.lean) · [Independent check](parity.py)

The control checks 20 grids and exhausts 12,395 short test probabilities in the center neighborhoods. It also checks the first distinguishing test and the exact survival formulas for four rational marking probabilities $p$ per example. Writing $z=p/2^{k-1}$, the two expressions are $(1-z)^D/2$ and $(1+(1-2z)^D)/4$. These expressions follow by conditioning on the common bit and counting independent blocks. The Lean proof uses the propagation bound and the protected event.

## Counting almost perfect matchings

For every integer $k\ge1$ and real $0<\eta<1$, there exists $b>0$ with the following property. Take a nonempty vertex set of size $N$ and a $k$-uniform $D$-regular multihypergraph with $D>0$ and all pair degrees strictly below $bD$. For any integer $\ell\ge0$ with $k\ell\le(1-\eta)N$, there are at least

$$
\frac12\left[D(\eta/8)^k\right]^\ell
$$

matchings of size $\ell$. The count distinguishes parallel copies by index. The dependence of the sufficient codegree threshold on $\eta$ is very poor. The point here is a proof from the small survival tests, with no external matching theorem needed.

### Counting the output of the process

Start with all vertices live. In each round add every **isolated** marked live edge to the matching. Delete all vertices of marked live edges as before. After $t$ rounds the expected fraction of vertices left unmatched is at most
$$
h_t+\rho_t + kt\varepsilon^2,
$$
where $h_0=1$, $\rho_0=0$ and the updates are those of the propagation theorem.

The first two terms bound the expected live fraction by singleton tests. For the third, charge each marked live edge that meets another such edge to an ordered pair of distinct marks through a common vertex. At any vertex the expected number of these pairs is at most $D^2(\varepsilon/D)^2$ even counting marks on edges no longer live. Each discarded edge wastes at most $k$ vertices.

Every fixed set of $\ell$ indices has probability at most $(t\varepsilon/D)^\ell$ of lying in the resulting matching. The induction splits a set of indices between those already accepted and those that must receive marks in the next round. Sum over all splits and use the binomial theorem. No independence of acceptance events is required.

Take $t\varepsilon=(8/\eta)^k$. Then $h_t<\eta/8$. Indeed, $h_j-h_{j+1}\ge\varepsilon h_j^{k-1}h_{j+1}$, so staying above $\eta/8$ throughout would decrease the density by at least one. Take $t$ large enough to have $kt\varepsilon^2\le\eta/8$. At this fixed $t$ choose the codegree threshold using continuity of $\rho_t$ at zero. This makes $\rho_t\le\eta/4$. The unmatched expectation is at most $\eta N/2$, so the probability of at least $\ell$ accepted edges is at least one half. Summing the containment probabilities over all size-$\ell$ matchings proves the count.

### Verification of the matching theorem

* [NibbleMatching](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/NibbleMatching.lean), [NibbleCollisions](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/NibbleCollisions.lean), [NibbleWaste](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/NibbleWaste.lean) and [NibbleContainment](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/NibbleContainment.lean) give `Valid.update`, `discarded`, `Regular.waste` and `Sparse.update`.
* [NibbleProcess](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/NibbleProcess.lean), [NibbleHistory](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/NibbleHistory.lean), [NibbleCounting](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/NibbleCounting.lean) and [NibbleSuccess](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/NibbleSuccess.lean) give `Process.next`, `Regular.run`, `Process.uncovered`, `Process.union_bound` and `Regular.count`.
* [NibbleDecay](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/NibbleDecay.lean), [NibbleDuration](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/NibbleDuration.lean) and [NibbleAbundance](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/NibbleAbundance.lean) prove `target_small`, `schedule`, `parameters`, `many` and `Abundant.exists_matching`.

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.NibbleAbundance
lake env python3 -B ../../tools/witness-rigidity/replay.py NibbleAbundanceAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/nibble/matchings.py
~~~

[Declaration audit](../../../../NibbleAbundanceAudit.lean) · [Independent check](matchings.py)

The control aggregates 5,243,904 weighted histories by live set and accepted edges over three rounds. It checks the collision loss and 1,584 containment probabilities, including on parallel edges. A second check counts matchings in complete $k$-partite $k$-graphs with $n$ vertices per part. The exact count $\binom{n}{\ell}^k(\ell!)^{k-1}$ follows by selecting vertices in each part and matching the first part to each other part by a bijection. The control checks this formula by enumeration on small graphs and verifies the displayed lower bound directly for 16 larger examples. These examples do not require a numerical estimate of the sufficient threshold $b$.
