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
