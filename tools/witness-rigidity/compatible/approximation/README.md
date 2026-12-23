# How much ambiguity survives moment agreement?

Suppose a verifier has either zero, one, two or six valid witness names. Compare the following two populations.

| Count | Left probability | Right probability |
|---:|---:|---:|
| 0 | 0 | 10/25 |
| 1 | 24/25 | 0 |
| 2 | 0 | 15/25 |
| 6 | 1/25 | 0 |

Both counts have mean $6/5$ and second moment $12/5$. Yet the probability of having at least one valid name differs by $2/5$. This is the largest possible difference on these nodes. Given only the first two moments, the least possible worst-case error in estimating the probability is $1/5$. Allowing counts three, four and five increases that error to $1/4$.

## Exact finite formula

Let $S$ be a finite set of distinct real nodes. Write $u$ for a real statistic on $S$, and suppose we see moments through order $k$. For each $T\subseteq S$ of size $k+2$, form the interpolation weights and normalized divided difference

$$c_i = \frac{1}{\prod_{j\in T,\,j\ne i}(i-j)},\qquad
R_T(u)=\frac{\sum_{i\in T}c_i u(i)}{\sum_{i\in T}|c_i|}.$$

Let $E=\max_T |R_T(u)|$, taking zero if $|S|\le k+1$. Then

* The minimum worst-case absolute error in estimating the expectation of $u$ is $E$, over **all** functions of the supplied moments.
* The same error is attained by the expectation of a polynomial of degree at most $k$.
* Any two populations whose moments agree through order $k$ have expectation difference at most $2E\delta$ in absolute value, where $\delta$ is total variation of the node distributions. It suffices that the two distributions differ only on $S$.
* On exactly $k+2$ nodes the last bound is always an equality. When the difference is nonzero, every node has different mass. When it reaches $2E>0$, each node occurs on exactly one side.

For existence, $u(i)=[i>0]$ on nonnegative counts, the absolute value of the numerator reduces to $|c_0|$ for sets containing zero and vanishes on all others. In conjunction with [verification histories](../moments), any difference exceeding $2E$ forces a record of different probability on which at most $k$ successful traces jointly cover every position. The probability laws in the table alone prove sharpness at the level of moments. Realizing laws with a specified inspection protocol is another question.

## Proof

The weights annihilate polynomials through degree $k$. Separating their positive and negative parts and normalizing gives disjoint probability laws with equal moment data and expectation difference $2R_T(u)$. Every estimator returns the same answer on these two inputs.

Conversely, interpolate the adjusted values $u(i)-R_T(u)\operatorname{sign}(c_i)$ on each set of $k+2$ points. The leading coefficient vanishes, giving a degree at most $k$ fit with the claimed error. Each node imposes a convex constraint in a coefficient space of dimension $k+1$. Helly's theorem gives a simultaneous fit. For $k+1$ or fewer nodes ordinary interpolation is exact. The minimax theorem in Lean treats the nontrivial range $|S|\ge k+2$.

To see equality on $k+2$ nodes, subtract the interpolant just constructed. Every expectation difference is then a multiple of the difference for the sign of the interpolation weight. Compare that sign with the indicator of the set where the left distribution has excess mass. The latter is approximated to error $1/2$ by a constant and achieves total variation. Hence the sign itself has absolute difference exactly twice total variation.

This is finite Chebyshev approximation and moment duality. For background see [discrete minimax approximation](https://math.fce.vutbr.cz/vyuka/podpora/Num_Analysis.pdf#page=80) and Sherstov's [approximate inclusion-exclusion for symmetric functions](https://eccc.weizmann.ac.il/eccc-reports/2007/TR07-116/index.html). The formulas use exact data. They give no guarantee on numerical conditioning, sample size or running time.

## Checks

The [independent rational calculation](checks.py) checks 640 choices of Boolean statistic, grid and degree. It verifies both the extremal laws and the error on **all** points of each grid. It also mixes the displayed distributions with a common component and checks all 81 ternary statistics on the four nodes.

The [audit](../../MomentPriceAudit.lean) lists the [Lean results](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity) under `MomentPrice`. See `criterion`, `optimum`, `side_agree`, `minimax`, `threshold`, `atom`, `exact_relative`, `peak` and `existence_gap`. From the Lean project directory run

```sh
lake build Mettapedia.Combinatorics.WitnessRigidity.MomentPriceAcceptance
lake env python3 -B ../../tools/witness-rigidity/replay.py MomentPriceAudit
python3 -B ../../tools/witness-rigidity/compatible/approximation/checks.py
```
