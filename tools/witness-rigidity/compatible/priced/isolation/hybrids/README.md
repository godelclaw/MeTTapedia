# Recombining witnesses under an error allowance

The [cut argument](../shared/README.md) for exact computation excludes even a single conflicting edge after exchanging parts of two independent sets. With a linear allowance of conflicts the number created by an exchange matters. We develop a finite probability tool for this purpose.

## The price of depressing a mean

Let $x$ consist of independent uniform coordinates on nonempty finite sets. The real function $f_j$ depends on coordinates $D_j$. Nonnegative weights $w_j$ satisfy $\sum_{j:i\in D_j}w_j\le1$ for every coordinate $i$. With $\Phi(f)=\log\mathbb E e^f$, the finite form of Finner's inequality gives
$$
\Phi\left(\sum_j w_j f_j\right)\le \sum_j w_j\Phi(f_j).
$$
We prove this by eliminating one coordinate at a time. Normalize the affected exponential factors by their means over that coordinate. The mean of their weighted product is at most one by the arithmetic-geometric mean inequality with any slack assigned to the constant one. The other factors remain unchanged. The proof uses the [existing coordinate resampling lemma](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/InterpolationPair.lean).

Take $C$ to be a sum of indicators with each coordinate used by at most $r>0$ of them. Suppose a second law has expectations of nonnegative functions bounded above by $\rho>0$ times their expectations under the original law. Let the original and new means of $C$ be $\mu$ and $\nu$. For any real $t$,
$$
(1-e^{-t})\mu\le t\nu + r\log\rho.
$$
Apply the fractional inequality with weights $1/r$ and functions $-t$ times each indicator. Bound the individual log means by $\log(1+z)\le z$. The new mean enters via Jensen's inequality for the exponential. This is a conditional-mean version of the argument underlying [read-$k$ concentration](https://arxiv.org/abs/1205.1478). For background on the fractional product inequality see the [discussion of Finner's inequality](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v32i3p54/pdf/#page=8).

## A pair sharing a message

If an input receives one of at most $L$ messages, some class $E$ has probability at least $1/L$. Take two independent draws, viewing their aligned coordinate pairs as the independent input coordinates. Restrict both draws to $E$. The cost satisfies $\rho\le L^2$. The indicators and their dependencies can be chosen **after fixing the class**. In particular taking $t=1/50$, with $L\le2^\ell$, gives
$$
\frac{\mu}{51}\le \frac{\nu}{50}+2r\ell.
$$
Here $\nu$ is the expectation under two independent draws from the same fixed class. The coordinates within either conditioned draw can be highly dependent. This argument requires a bound on the mean over the pair, which can hold even if some individual pairs have large cost.

[ReadProductMean](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ReadProductMean.lean) and [ReadProductSlice](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ReadProductSlice.lean) give the one-coordinate inequalities. [ReadProductStep](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ReadProductStep.lean) and [ReadProductFractional](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ReadProductFractional.lean) establish the full finite inequality. [ReadProductCondition](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ReadProductCondition.lean) and [ReadProductLoss](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ReadProductLoss.lean) handle the change of law. [ReadProductPairs](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ReadProductPairs.lean) and [ReadProductRecords](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ReadProductRecords.lean) give the two-copy statement.

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.ReadProductRecords
lake env python3 -B ../../tools/witness-rigidity/replay.py ReadProductRecordsAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/hybrids/means.py
~~~

The control checks 1,200 fractional examples by integer arithmetic, with 1,028 strict inequalities, and 2,457 conditional bounds by high-precision arithmetic. Two copies of the same nonconstant factor with unit weights show why the fractional incidence condition is needed.

## A gap for covers

For every sufficiently large even $v$ there is a simple bipartite graph on $v$ vertices of maximum degree 100 and a scale $s>v/B$ for an absolute $B$. Suppose a finite set of certificates covers every independent set. A certificate can accept any collection of inputs, with arbitrary overlaps between collections. To each certificate assign its own partition of the vertices into parts of size at most $10101s$.

For one fixed certificate take, independently for each part, **any** independent set carrying it. Copy the bits of that set on that part. Suppose every such assembly induces at most $7v/40$ undirected edges. The assembly need not carry the certificate, and may even lie outside the cover.

Then the number of certificates exceeds $2^{\lfloor v/2040000001\rfloor}$. Moreover, one probability distribution on independent sets gives every such certificate mass less than $2^{-\ell}$ whenever $2040000000\ell<v$. Thus even covering a fixed positive fraction of that distribution takes exponentially many certificates.

The formal statement is [HybridCover](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/HybridCover.lean) with the distributional refinement in [HybridMass](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/HybridMass.lean). The same graphs also give the [branching program bound](../replication/README.md). In Lean, [HybridCost](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/HybridCost.lean) uses directed conflicts, two per undirected edge. The error allowance is linear in the **number of vertices**.

### Why two draws suffice

Choose each left vertex independently with probability $1/101$. Include all right vertices with no chosen neighbor. This law on independent sets uses no knowledge of the certificates. Now fix one certificate whose preimage $E$ has probability at least $2^{-\ell}$. Orient edges from left to right. At least $48.98v$ edges cross the certificate's partition by local sparsity. Call this set of edges $F$.

Take two independent draws $x,z$ conditioned to be in $E$. Count the edges in $F$ with left endpoint selected in $x$ and right endpoint selected in $z$. Its mean is exactly the expected number of crossing conflicts if **each part** instead gets an independent draw from $E$. Indeed each crossing edge sees two different draws, whichever scheme we use. Linearity of expectation suffices. Actual assemblies obey the promise, so the two-draw mean is at most $0.175v$. A particular two-draw word may have no realization as an assembly.

With conditioning removed but $F$ fixed, the probability for an edge ending at $j$ is
$$
\frac1{101}\left(\frac{100}{101}\right)^{\deg(j)}\ge 0.00366 .
$$
Thus the original mean is at least $0.179v$. Each pair of coins affects at most $100^2$ indicators, since each only needs the coins at the neighbors of $j$. The mean inequality above now yields
$$
\frac{0.179v}{51}\le \frac{0.175v}{50}+20000\ell .
$$
This gives $v\le 2040000000\ell$ with no factor for the number of parts.

[HybridCoins](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/HybridCoins.lean), [HybridMarginal](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/HybridMarginal.lean) and [HybridDependence](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/HybridDependence.lean) establish the product law, marginal and read bound. [HybridOwners](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/HybridOwners.lean) proves the mean identity. [HybridForward](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/HybridForward.lean) and [HybridCrossing](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/HybridCrossing.lean) count the crossing edges.

For comparison, [Capelli's graph CNF argument](https://florent.capelli.me/publi/these_capelli.pdf#page=173) uses exact satisfaction and a matching crossing a balanced cut. [De Colnet and Mengel](https://ijcai.org/proceedings/2020/0254.pdf) study approximation by counting misclassified inputs. Here soundness is a pointwise allowance of violated edge constraints, and the argument bounds the mass of each certificate under a fixed nonuniform law. An unrestricted circuit tests independence exactly with one binary test per edge followed by conjunction.

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.HybridMass
lake env python3 -B ../../tools/witness-rigidity/replay.py HybridMassAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/hybrids/edges.py
~~~

The control enumerates all 64 bipartite graphs on two plus three labeled vertices and all nonempty conditioning sets of left patterns. Direct weighted enumeration of assemblies verifies 3,840 mean identities. In 1,483 cases the identity fails if the pair count includes internal edges.
