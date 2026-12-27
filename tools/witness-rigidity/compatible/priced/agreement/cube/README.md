# Which correlations can two fair vectors retain?

Let $X,Y$ be binary vectors on the same $n$ coordinates. Reveal both vectors except for coordinate $i$ on each. Require each of the two remaining bits to be fair, in every positive-mass case, for every $i$. They need not be independent.

**The law is exactly a mixture of translations.** Draw $X$ uniformly and independently of an arbitrary disagreement vector $D$, then put $Y=X⊕D$. The mixture weights are unique. They are the probabilities of the observed disagreements. These statements also hold within any fixed conditioning event. For example, taking $D$ constant leaves one vector completely determined by the other. Observing only that both vectors are uniform misses the restriction. Swapping the two bits of a uniform input is a counterexample.

For fixed readings of the other bits the four remaining masses form a two-by-two matrix. Equal row sums and equal column sums are equivalent to equality across each diagonal. Thus a simultaneous bit flip on both sides preserves the mass. These flips connect exactly the pairs with the same disagreement vector. Conversely a constant mass on each such class gives both local equalities.

[The event theorem](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/FairCubeBlocks.lean) proves this directly for arbitrary finite sample spaces. The identities also hold for signed real tables without division by the mass of the conditioning event. The binary assumption matters. Reflection on three equally likely labels has equal row and column sums and fails invariance under simultaneous addition of one.

## The exact constant for approximate tests

Keep the disagreement probabilities and replace the law by its uniform mixture within each disagreement class. For each coordinate $i$ and each reading $r$ of the other pairs let $b_i(r)$ be the larger of the two absolute deviations of the conditional bit probabilities from $1/2$. Weight by the actual probability of $r$, omitting zero-mass readings. Then

$$
d_{\rm TV}(P,\bar P) \le \sum_i E[b_i(r)] .
$$

This constant is sharp in every positive dimension. Bias one left bit all the way to one and take all other bits fair and independent. The disagreement vector is uniform, and both sides are $1/2$.

Write the four unnormalized cell masses as $a,b,c,d$ in row order. The larger absolute marginal imbalance is $|a-d|+|b-c|$. It is twice the mass of the cell times its larger conditional bias. Sum each cell's imbalance once. This bounds the full $L^1$ distance. Equivalently, if every cell is counted at each of its four corners, four times the distance is at most the sum, as in [stability](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/FairCubeStability.lean) and [sharp](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/FairCubeSharp.lean). The proof averages a path between a point and a uniformly translated point. Each coordinate is used half the time. This is the sum of absolute directional differences. The Euclidean gradient norms studied in [endpoint cube inequalities](https://arxiv.org/abs/1811.05584) give a different constant problem.

The random shift representation belongs to the theory of random walks on the hypercube. Compare [Collevecchio and Griffiths](https://arxiv.org/abs/2002.09059). Here we derive it from two conditional readings at a time, keep track of the exact loss under symmetrization and apply it to [the v13 coupling catalogue](../coupling). The estimates concern explicitly specified conditional tests. They place no restriction on the time needed by an unrestricted circuit.

## Verification

Run `python3 -B check.py` here. Among 2,401 signed one-coordinate tables, 49 are fair and the other 2,352 attain nonzero equality. Among all 65,536 binary two-coordinate tables, 16 are fair and 1,280 attain nonzero equality. The independent count groups entries by disagreement, tests the conditional imbalances directly and scales the distance to integers. It checks the sharp family through seven coordinates and the two counterexamples.

From the Lean project directory run

```sh
lake build Mettapedia.Combinatorics.WitnessRigidity.FairCubeBlocks
lake env python3 -B ../../tools/witness-rigidity/replay.py FairCubeAudit
lake env python3 -B ../../tools/witness-rigidity/compatible/priced/audit.py
```

## How many windows must an observer buy?

Put $N=2^n$. A window fixes all pairs except one and returns the two signed marginal imbalances of the four unnormalized cell masses. There are $nN^2/4$ windows. A schedule is a list of them, possibly with repetitions. Its score is the sum of the larger absolute imbalance at each request.

| Goal | Sharp count or lower bound |
|---|---|
| Decide exact fairness by windows | $N(N-1)/2$ windows |
| Decide exactly by adaptive linear requests of dimension $r$ | At least $N(N-1)/r$ requests on the uniform law |
| Guarantee a fair table at unhalved $L^1$ distance at most $C$ times the score | $4C\cdot\#\text{windows}\ge nN^2$ |
| As above with $C=1$ | Exactly the full count is needed and sufficient |
| Any minimum complete fixed schedule, $n>0$ | $C\ge (N-1)/n$ |

All lower bounds persist for strictly positive normalized inputs with uniform disagreement. In the robustness model the output may be any fair real table, with no normalization, positivity or disagreement constraint. The upper bound for the full count preserves all three. No bound limits the cost-free computation a protocol may perform on the replies. The adaptive theorem requires linear information about the table and exact deterministic decisions. The robustness bounds are for fixed schedules of windows.

**Exact detection.** In each disagreement class label the cells by their first vector. Choose a parent for each nonzero label by clearing one set bit. For each such edge take all windows with that left edge and the right bit initially zero. Each window tests one edge in each of two classes, so this covers the tree in every class. For the converse follow an arbitrary adaptive protocol on the uniform law, giving it even the disagreement probabilities for free. Append those $N$ readings to the linear requests on this path. A nonzero common kernel vector would keep every reply unchanged after a small perturbation preserving positivity and mass. A fair table with those disagreement probabilities is unique, so this contradicts correctness. This dimension argument uses the invisible perturbation method familiar from [adaptive information bounds](https://arxiv.org/pdf/1604.00261#page=4).

**The price of throwing out redundancy.** At the minimum count the linear map to the disagreement totals and all tested diagonal differences is square and injective. Thus a single edge difference can be varied in isolation. Each class must be connected and its measured edges form a tree. For each edge mark the endpoint in the smaller component after deletion, breaking ties arbitrarily. Some vertex remains unmarked. Its at most $n$ incident branches cover the other $N-1$ vertices, and each has size at most $N/2$. Choose a large one. Perturb the uniform law on this class by a small multiple of the branch indicator minus its mean. Only one measured difference changes. Any constant approximation on that class pays at least the branch size times this change. This is a cut obstruction of the kind used in [$L^1$ Poincaré bounds](https://arxiv.org/pdf/1707.02151#page=25).

A different test applies even with redundant readings. Bias all cells according to the same bit of their first label. Only windows testing that direction see a change. Sum the resulting lower bounds over directions to obtain the count for a given $C$. Thus deleting even a single window from the full schedule sacrifices its sharp constant, although many deletions preserve every exact implication.

Run `python3 -B tests.py` here. Direct rational row reduction and the connectivity test agree on every schedule without repetitions in dimensions one and two. In dimension two, 8 of the 28 six-window schedules work and all eight have loss 2. Among all 384 cube trees in dimension three, 96 have loss 3 and the others have loss 4. In dimension four the script checks all cuts of the full cube and two trees. With the same number of readings, their best unconstrained losses are 8 and 4. Requiring the class mean gives 8 and 6. The cut calculation is exact since a real function is a constant plus a positive sum of nested threshold indicators, with edge variations adding exactly.

```sh
lake build Mettapedia.Combinatorics.WitnessRigidity.BalanceTreeRobust
lake env python3 -B ../../tools/witness-rigidity/replay.py BalanceTreeAudit
```

## Both sharp losses at minimum count

For $n>0$ set $K=\lceil (N-1)/n\rceil$. Among schedules using the minimum number of windows, one schedule attains **both** optima.

| Required fair output | Best possible worst-case ratio of distance to score |
|---|---|
| Any real table | $K$ |
| A table of the same total mass | $2K(N-K)/N$ |
| Preserve every disagreement probability | $2K(N-K)/N$ |

The first repair sets every entry of a class to its value at the zero label. It keeps entries nonnegative if they started nonnegative, but can change the total. The second repair takes the class mean and preserves positivity and every class mass. Both estimates hold for all signed inputs. The matching lower examples are strictly positive probabilities with uniform disagreement. Thus requiring a probability output in the last two rows gives the same answer.

[Balanced trees on cubes](https://doi.org/10.1137/0910038) have been studied for communication schedules. Here the exact quantity needed is the largest branch at a root. Remove zero and assign the remaining labels to the $n$ singleton roots, with one connected part per root, each of size at most $K$. Use the [rooted packing theorem](../packing) and attach the roots directly to zero.

Why does its boundary condition hold? In any nonempty set avoiding the roots choose a point $x$ of least weight. Each set bit gives a distinct outside neighbor by clearing it. For each missing bit $i$, first try adding it to $x$. If this stays inside, minimize weight inside among points with precisely $i$ set outside the support of $x$. Since the singleton is excluded, clear a different bit. This goes outside while retaining the unique tag $i$. These $n$ witnesses are distinct.

Each point of a branch has a parent. Pair up the tests along its parent edge as before. In each disagreement class the measured differences are the coefficients in an expansion of the input minus its value at zero. Each basis vector is the indicator of a subtree of size $m\le K$. Its norm is $m$, or $2m(N-m)/N$ after centering. Both are increasing up to $K\le N/2$. The triangle inequality proves the two upper bounds.

For the converse use the single-edge perturbation above with branch size $m\ge K$. For any mass-preserving repair, distance is at least twice the absolute mass discrepancy on **any** subset. Within the affected class write the error as $d+a$ on the branch and $d$ on its complement in the class, where the score is $a>0$. Distance is at least both $2m(d+a)$ and $-2(N-m)d$. Average these with weights $(N-m)/N$ and $m/N$ to cancel $d$. Moving mass to other classes therefore gives no advantage.

[The simultaneous optimum](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/BalancedCubeOptimum.lean) is stated with a least integer satisfying $nk\ge N-1$. Its lower bounds even allow signed outputs. Run `python3 -B attain.py` for actual marginal readings, extremizers and signed controls. In seven dimensions the 8,128 windows give free loss 19 and normalized loss $2071/64$. The controls use cyclic orbits in prime dimension and an explicit four-dimensional partition. The proof covers all dimensions.

```sh
lake build Mettapedia.Combinatorics.WitnessRigidity.BalancedCubeOptimum
lake env python3 -B ../../tools/witness-rigidity/replay.py BalancedCubeAudit
```
