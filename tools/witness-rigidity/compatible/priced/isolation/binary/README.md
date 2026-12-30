# One witness bit per directed edge

Let $G$ be a bipartite graph on $v$ vertices of maximum degree 100. Suppose one side contains a set $T$ of degree-100 vertices with $91|T|>45v$. The [hosts used for the residual bound](../residuals/README.md#a-state-with-exponentially-many-continuations) satisfy this density requirement.

Associate one bit to each **directed** edge. For a Boolean vertex marking $x$, let $e(x)$ be the number of undirected edges with both endpoints marked. Fix all bits except those on the $2e(x)$ corresponding arcs. A designated word $d$ determines which values to fix. Our goal is to select $d$ so no preassigned filter containing it isolates it whenever $e(x)>3v/8$.

## Counting the dangerous faces

For a fixed $x$, each filter can isolate at most one word per cell of the partition. The fraction of designated words it excludes from consideration is at most $2^{-2e(x)}$. Bounding each contribution separately by $2^{-3v/4}$ and summing over $2^v$ inputs would not suffice even for one filter. We prove

$$
\sum_{x:\ e(x)>3v/8}2^{-2e(x)}
\le 2^{13v/40-91|T|/100}<2^{-v/8}.
$$

Thus any fixed list with at most $2^{\lfloor v/8\rfloor}$ filters leaves a choice of $d$. No restriction on description size, symmetry or statistical independence of the filters is needed.

### Partition function

Put $z=7/8$. Since $2z^5\ge1$, for a marking in the sum,
$2^{-2e(x)}\le 2^{-27v/40}z^{e(x)}$.
It suffices to show
$$
\sum_x z^{e(x)}\le 2^{v-91|T|/100}.
$$
Drop edges outside the stars at $T$, increasing the sum weakly. Under independent uniform bits, average first over the center bits. A star with $k$ marked neighbors contributes $(1+z^k)/2$. Each remaining bit affects at most 100 factors. By [Finner's inequality](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ReadProductFractional.lean) their mean product is bounded by the product of their hundredth moment norms.

Here $k$ has the binomial law with 100 fair trials. The elementary envelope
$$
(1+z^k)^{100}\le 64+2^{100}16^{-k}
$$
gives expected value at most $64+(17/16)^{100}<2^9$. After dividing by $2^{100}$ the moment norm is at most $2^{-91/100}$. To check the envelope, $(1+z^k)^{25}2^k$ is log-convex so its maximum for $0\le k\le23$ occurs at an endpoint. Both endpoints are at most $2^{25}$. For $k\ge24$ the constant 64 suffices.

This is a two-spin instance of the bipartite partition function method. Compare [Galvin and Tetali](https://arxiv.org/abs/1206.3160) and [Galvin on general spin systems](https://arxiv.org/abs/1206.3200). The estimate here tolerates deficient vertices and supplies an explicit bound for isolation with a conflict threshold.

### Proof and checks

[BinaryLockEnvelope](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/BinaryLockEnvelope.lean) proves the log-convexity argument and [BinaryLockMoment](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/BinaryLockMoment.lean) the single-star estimate. [BinaryLockAverage](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/BinaryLockAverage.lean) eliminates center bits, [BinaryLockProduct](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/BinaryLockProduct.lean) applies the read bound and [BinaryLockGraph](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/BinaryLockGraph.lean) proves the partition function estimate. [BinaryLockTail](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/BinaryLockTail.lean) proves the weighted tail and [BinaryLockBudget](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/BinaryLockBudget.lean) gives the integer counting bound for two symbols per arc.

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.BinaryLockBudget
lake env python3 -B ../../tools/witness-rigidity/replay.py BinaryLockBudgetAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/binary/partition.py
~~~

The independent control enumerates all 512 bipartite graphs with three vertices per side. It computes the direct and conditioned sums, uses the actual maximum degree for the moment comparison, and checks equality on the complete case. With moment order 100 and only 90 neighbors the unnormalized moment exceeds 512. The 100-neighbor moment is in fact below four, leaving slack in the analytic bound.

[Lean declaration audit](../../../../BinaryLockBudgetAudit.lean)
