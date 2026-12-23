# Which witness counts can a local verifier realize?

Fix $m$ witness names and $0\le k<m$. Take any two finite probability laws on counts from zero through $m$. The following properties are equivalent.

* Their moments through order $k$ agree.
* After choosing the successful names uniformly at random conditional on the count, every group of at most $k$ names has the same joint outcome law.
* The two counts can be realized by a shared local verifier on two populations of records. All one-position deletions have identical laws and no $k$ or fewer successful histories jointly cover a record of different probability.

There is one construction for every pair of laws. It preserves the original distribution of the count on each side, so it also preserves the value of every statistic and total variation between the two count distributions.

## The exact maximum

Let $S\subseteq\{0,\ldots,m\}$ have at least $k+2$ members, and $u$ be any real statistic. For $T\subseteq S$ of size $k+2$, put

$$c_i(T)=\prod_{j\in T,\,j\ne i}\frac1{i-j}.$$

Among all such local verifiers whose counts belong to $S$ on positive-probability inputs, the largest absolute difference of expectations of $u$ is

$$2\max_T \frac{\left|\sum_{i\in T}c_i(T)u(i)\right|}{\sum_{i\in T}|c_i(T)|}.$$

This follows by combining the [moment bound](../approximation) with the realization theorem. The maximum can always be reached using $\binom{m}{k}$ positions and $\binom{m-1}{k}$ reads per name. For $k+1$ or fewer levels interpolation forces zero difference.

In particular take $S=\{0,1,\ldots,k,m\}$ and measure the probability of any success. **Every maximizer needs at least those two costs**, simultaneously. At the maximum, the count $m$ occurs on one side and all counts on the other side are at most $k$. The [incidence lower bound](../inspections-lift) then applies even to adaptive checks. Each position may be an entire vector of bits.

For $k=2$ and $m>2$, the maximum is $(m-2)/(2(m-1))$.

| Names | Maximum difference | Minimum positions at maximum | Minimum worst successful reads at maximum |
|---:|---:|---:|---:|
| 3 | $1/4$ | 3 | 1 |
| 4 | $1/3$ | 6 | 3 |
| 6 | $2/5$ | 15 | 10 |
| 10 | $4/9$ | 45 | 36 |
| 100 | $49/99$ | 4,950 | 4,851 |

Requiring $kr<n$ for width $r$ on $n$ positions would impose a stronger restriction. For example, the six-name construction has no joint cover by two successful checks, yet twice its width exceeds its length. None of these estimates measures computation between readings.

## Why the lift works

Conditional on count $j$, the probability that a fixed $a$-set of names is contained in the successful set is $\binom ja/\binom ma$. This is a polynomial of degree $a$ in $j$. Matching moments therefore matches all positive intersections on at most $k$ names. Inclusion-exclusion recovers arbitrary binary patterns. Apply the [representation by deletions](../inspections-lift). The [trace formula](../moments) supplies the converse directly, even for nonsymmetric verifiers.

This uses classical symmetrization and approximate inclusion-exclusion. See Sherstov's [treatment of symmetric statistics](https://eccc.weizmann.ac.il/eccc-reports/2007/TR07-116/index.html). The extra conditions here concern the actual overlapping traces, the deletion law and the minimum reading costs to attain the extremal difference.

The [independent check](checks.py) constructs rational laws for all 219 choices of two or more nodes across the grids through six names, then tests all joint projections through the first unequal order.

The [audit](../../MomentLiftAudit.lean) lists the [Lean results](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity) under `MomentLift`. See `moment`, `distribution`, `equivalence`, `symmetrized`, `exact_transfer`, `maximal`, `minimal`, `sharp`, `pair` and `six`. From the Lean project directory run

```sh
lake build Mettapedia.Combinatorics.WitnessRigidity.MomentLiftPair
lake env python3 -B ../../tools/witness-rigidity/replay.py MomentLiftAudit
python3 -B ../../tools/witness-rigidity/compatible/realization/checks.py
```
