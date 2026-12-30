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

## Multiple observations and noninjective projections

Filter $j$ can have its own observation map $\pi_j$ and set $F_j$ of accepted observations. It succeeds if it selects between one and $r_j$ **distinct observations** of witnesses. For each value in $F_j$ suppose at most $b_j$ underlying words map to that value. No bound is needed away from $F_j$. The maps and filters are fixed before the choice of $d$. It suffices that

$$
\sum_j b_j r_j\le 2^{\lfloor v/8\rfloor}.
$$

There is then a common $d$ with the following properties.

* On an independent set the only witness is $d$. Every successful index must have $\pi_j(d)\in F_j$.
* On a marking with more than $3v/8$ marked edges every successful index has $\pi_j(d)\notin F_j$.
* At intermediate markings either sign is permitted.

One can choose which filter to try adaptively. To use the conclusion for a hidden choice of list, the final index must still determine the sign. Returning both the list identifier and the column suffices. The sum then includes all available pairs.

The counting principle works for **arbitrary partitions** of the witness set $Y$. Let $p_x:Y\to Z_x$ specify the cell containing the designated word. Suppose a successful filter $j$ meets that cell in between one and $a_j$ underlying words. At most $a_j|Z_x|$ designated words can both belong to the filter and permit this success. For a set $D$ of forbidden markings, a sufficient condition for a common safe choice is
$$
\sum_{x\in D}\sum_j a_j|Z_x| < |Y|.
$$
Take $a_j=b_j r_j$ and let $p_x$ record the locked bits. The preceding partition function estimate supplies the strict inequality. If $\pi_j$ simply erases $t_j$ bits, we may take $b_j=2^{t_j}$. For a single unrestricted partition the strict inequality is necessary in the worst case. One can partition the words into disjoint blocks of the indicated sizes and cover every designated word at equality. This sharpness example does not settle the optimal exponent for graphs.

See [BinaryLockAmbiguity](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/BinaryLockAmbiguity.lean), [BinaryLockQuota](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/BinaryLockQuota.lean), [BinaryLockObserve](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/BinaryLockObserve.lean) and [BinaryLockDecode](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/BinaryLockDecode.lean). Exact isolation with a common view is `isolate`. The theorem `decode` permits both sources of ambiguity and different views in the same list.

Run `python3 -B quota.py` for 38,880 partition checks. Omitting the multiplicity factor gives 1,488 violations. The script also checks 64 examples at equality.

[Lean declaration audit](../../../../BinaryLockDecodeAudit.lean)

## Cost at a state on actual inputs

For all sufficiently large even $v$, [BinaryLockHosts](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/BinaryLockHosts.lean) supplies a simple bipartite graph of maximum degree 100 with the density hypothesis and the [residual lower bound](../residuals/README.md#a-state-with-exponentially-many-continuations). Write $\ell=\lfloor v/B\rfloor$ for the resulting absolute constant $B>0$. Fix any menu satisfying the ambiguity budget. There is a designated word $d$ for which the following results hold for every deterministic selector, even one specialized to $d$.

The input marking is supplied through any wiring of constants, copies and signed literals. The machine returns any successful column on independent sets and on inputs with more than $3v/8$ marked edges. We impose no condition inside the gap. Relabel a terminal with the sign $\pi_j(d)\in F_j$ of its output. The resulting decision program $M$ accepts all independent sets and every acceptance on a represented input is inside the conflict allowance. See `Family.select` and `Family.isolation`. Neither the number of probes nor the order of the queries is bounded.

Let $b$ count source bits with two or more physical addresses.

* If the machine has at most $2^\ell$ states, **one physical state** has more than $2^{2\ell}$ distinct residual questions on represented, accepted inputs. At that very state more than $\ell-b$ distinct nonconstant physical addresses occur both in some such past and in some such future.
* For the full physical input space, even with arbitrary behavior on inconsistent copies, its number $R$ of distinct residual functions satisfies $(R-1)2^b\ge 2^{3\ell+1}$. A globally read-once program therefore needs at least $1+2^{3\ell+1-b}$ states. All counts include terminals.

The first assertion uses only consistent copies. At a cut take a fresh **source** word, restore the source bits already observed at least once, encode the resulting word and ask whether $M$ accepts it. This defines the residual question. All answers are obtained on the represented family. Accepted inputs may include some markings in the gap.

To see why the state belongs to the physical program, the source simulation takes one step for a chain of fixed queries ending in an active query, or stays put upon termination or silent divergence. Every finite source prefix therefore has a physical representative with the **same end state** and the same set of source bits inspected. This is proved for arbitrary starting states in [BinaryLockSilent](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/BinaryLockSilent.lean) and [BinaryLockVisits](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/BinaryLockVisits.lean). It applies again to suffixes. A source bit in the intersection of past and future is seen either through a common physical address or through two different addresses, in which case the source bit is counted among the $b$ aliases. The two histories can come from different inputs.

[BinaryLockPath](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/BinaryLockPath.lean) connects successful returns to acceptance. [BinaryLockImage](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/BinaryLockImage.lean) and [BinaryLockOverlap](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/BinaryLockOverlap.lean) prove the first assertion. [BinaryLockBanks](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/BinaryLockBanks.lean) proves the second by the [projection bound](../residuals/README.md#cost-of-identifying-repeated-input-sites), including variants for arbitrary history labels. The [exact supremum](../walks/README.md#exact-supremum-for-the-two-optima) concerns general Boolean functions. Sharpness of the loss for this particular selector family is open here.

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.BinaryLockHosts
lake env python3 -B ../../tools/witness-rigidity/replay.py BinaryLockHostsAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/binary/consistent.py
~~~

The control checks 497,664 combinations of machines and wirings, including cycles. It finds 8,928 comparisons of state supports where the physically shared sites alone miss at least one source site.

[Lean declaration audit](../../../../BinaryLockHostsAudit.lean)
