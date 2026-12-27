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
