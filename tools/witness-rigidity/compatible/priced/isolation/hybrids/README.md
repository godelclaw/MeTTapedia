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

## Decomposable circuits with shared gates

The gap above applies to circuits with unlimited sharing among gates. We use [DynamicCoverDAG](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/DynamicCoverDAG.lean). Each gate has a variable scope. At a conjunction the scopes of the two inputs must be disjoint and their union must be the scope of the output. A true choice gate has a true lower alternative of smaller or equal scope that implies it on every input. This permits unbounded fan-in, ambiguity and choices that skip variables. A leaf may compute any predicate on at most $k$ variables.

By [GatePiecesLarge](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/GatePiecesLarge.lean), for some absolute positive $B,E$ and every sufficiently large even $v$, there is a graph as above and $a>v/B$ such that a circuit must have more than $2^{\lfloor v/E\rfloor}$ gates if

* $k\le 10100a$,
* the designated root accepts every independent set, and
* every accepted input induces at most $7v/40$ edges.

There is also a distributional bound. Write $S$ for the number of gates. For any circuit satisfying just the soundness condition, its acceptance probability under the bipartite input law is at most
$$
(S^2+1)^b 2^{-\ell}
$$
whenever $k\le 2s$, $\max(1,2s)\le 10101a$, the root scope has size less than $(s+1)(b+1)$, and $2040000000\ell<v$. The partition, the inputs accepted and the circuit itself need not be fixed before the input law is chosen.

### The certificate

For comparison, the [balanced rectangle method](https://florent.capelli.me/publi/kc_meets_cc.pdf) uses a cut into two large pieces. Here we need many small pieces. A variable that a branch entirely skips need not fit into the same piece as the branch test.

Process one accepting trace in postorder. Its record consists of pairs of gate identifiers. Let $U$ be the union of the scopes of the first gates of all earlier pairs. A new pair $(p,q)$ asserts that if all earlier first gates hold then agreement with the donor on
$$
\operatorname{scope}(q)\setminus U
$$
forces $p$. Require the displayed set to have size at most $2s$. Then add **the full scope of $p$** to $U$. This is important at a choice that skips many variables.

Under each gate keep a list together with an unrecorded final test on at most $s$ residual variables. At an AND, concatenate the lists. The regions in the second list are unchanged because the scopes are disjoint. The two residual tests together use at most $2s$ variables. At an OR follow one true child $q$. If the parent's residual scope has more than $s$ variables, append $(p,q)$, where $q=p$ for a conjunction or a leaf. This uses at most $2s$ variables for the test but removes at least $s+1$ fresh variables from further consideration. Otherwise keep the parent as the unrecorded test. The root is fixed, so its final test needs no identifier.

All test regions are disjoint. Put skipped variables in singletons. Taking the input of any donor carrying the record on each region forces the earlier gates successively, then the root. The record costs at most $b$ pairs, and padding with a blank symbol gives at most $(S^2+1)^b$ records. The same gate identifier can occur in many different accepting traces.

[GatePiecesStep](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/GatePiecesStep.lean), [GatePiecesCharge](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/GatePiecesCharge.lean) and [GatePiecesList](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/GatePiecesList.lean) prove the list invariant. [GatePiecesOwner](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/GatePiecesOwner.lean) proves the recombination property. [GatePiecesCode](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/GatePiecesCode.lean) counts records and [GatePiecesCover](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/GatePiecesCover.lean) applies the mass bound.

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.GatePiecesLarge
lake env python3 -B ../../tools/witness-rigidity/replay.py GatePiecesLargeAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/hybrids/gates.py
~~~

For 200 shared circuits on seven variables and three thresholds, the control compares full truth tables with all assemblies from each record, allowing unrestricted values at skipped sites. It checks 71,510 assemblies over 1,618 records, including 1,546 with skipped sites.

## The sign of a decoder

A lower bound for a positive decomposable output can disappear when one is free to exchange the two output labels. This matters when transferring an isolation theorem to a shared circuit.

Take the same graphs, with two witness values $0,1$. Witness $0$ always satisfies. Witness $1$ satisfies exactly when some edge has both endpoints selected. The two columns are $\{0,1\}$ and $\{1\}$ in that order. This list can isolate every nonempty subset of the two-element universe. On inputs in this construction there is exactly one successful index. It is the first index precisely on independent sets.

[GatePiecesEdges](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/GatePiecesEdges.lean) builds a decomposable circuit for **both** witness tests with at most $101v+2$ gates, using single-variable leaves and a constant. [GatePiecesSign](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/GatePiecesSign.lean) verifies the two-column decoder. In [GatePiecesContrast](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/GatePiecesContrast.lean), a circuit whose positive output denotes the **first** index needs exponential size, even with arbitrary local leaf predicates of the given linear scope bound. With the opposite convention the second witness test itself is enough.

[Capelli's treatment of negation](https://chercheurs.lille.inria.fr/~fcapelli/publi/these_capelli.pdf#page=175) already gives the underlying obstruction for DNNFs. Here it applies inside an exact-one selection task with a universally valid list. A selection lower bound in a model that permits arbitrary terminal labels needs a separate argument. The branching program proof uses exactly that freedom to relabel outputs.

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.GatePiecesContrast
lake env python3 -B ../../tools/witness-rigidity/replay.py GatePiecesContrastAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/hybrids/sign.py
~~~

The control evaluates both signs on all simple graphs on five vertices and all inputs. It finds 12,625 first-index cases and 20,143 second-index cases.

## Correlated samples without simultaneous conditioning

Independent components can underestimate the largest possible number of conflicts. Can a proof use positively or negatively correlated donors even if the probability that they all carry the chosen record is zero?

Let $\Omega$ be a product of finite uniform spaces. The random variables $A_j$ each have this marginal law and may be arbitrarily correlated. Fix a nonempty class $E\subseteq\Omega$ of mass at least $2^{-\ell}$ and a real score $V$ of the tuple of donors. Assume $V(u)\le a$ whenever every $u_j$ belongs to $E$. Suppose local costs $d_j$ and nonnegative coordinate weights $c_i$ satisfy
$$
V(u)-V(v)\le\sum_j d_j(u_j,v_j),
\qquad \sum_j d_j(x,z)\le\sum_i c_i [x_i\ne z_i].
$$
The second bound is only required when **all components undergo the same change** from $x$ to $z$. Then [ReadProductTransport](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ReadProductTransport.lean) proves
$$
2\max(0,\mathbb E V(A)-a)^2 \le \ell\log(2)\sum_i c_i^2.
$$
No separate factor for the number of components occurs. The costs and the coupling can both depend on $E$.

Let $T$ map each word to a nearest word in $E$ for the weighted Hamming distance. Use the same map on every donor. Taking expectations in the first inequality and using equal marginals gives a sum of costs evaluated on one random pair $(x,T(x))$. The second inequality bounds this by the expected distance to $E$. This argument in [ReadProductCoupling](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ReadProductCoupling.lean) does not assume that $T(x)$ is uniform on $E$.

The distance changes by at most $c_i$ upon editing coordinate $i$. Apply bounded differences to its negative times $t\ge0$, using that the distance vanishes throughout $E$. This gives
$$
t\,\mathbb E\, \operatorname{dist}(x,E) \le \ell\log(2) + t^2\sum_i c_i^2/8 .
$$
Optimizing gives the stated result, including zero total weight. For background see [McDiarmid on concentration and Hamming distance](https://www.math.cmu.edu/~ctsourak/T797003/Readings/concentration/mcdiamird-conc-survey.pdf#page=41) and [Marton's distance-divergence inequality](https://isl.stanford.edu/groups/elgamal/abbas_publications/M003.pdf#page=5).

### The constant in the finite proof

Write $\Phi(f)=\log\mathbb E e^f$. When the range of $f$ has width at most $c$, [ReadProductHalf](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ReadProductHalf.lean) proves
$$
\Phi(f)\le 2\Phi(f/2)+c^2/16 .
$$
Indeed, for $a$ the midpoint of the range, $\cosh((f-a)/2)\le e^{c^2/32}$. Multiply by $2e^{(f+a)/2}$ and average. Completing the square gives the inequality. [ReadProductDyadic](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ReadProductDyadic.lean) iterates it starting with the coarse bound $\Phi(f)\le \mathbb E f+c^2$. The error after $n$ halvings is at most $c^2/2^n$ above Hoeffding's $c^2/8$. [ReadProductBounded](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ReadProductBounded.lean) eliminates one coordinate at a time, retaining the oscillation bounds on all other coordinates. [ReadProductRepair](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ReadProductRepair.lean) specializes this to the nearest-word map.

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.ReadProductTransport
lake env python3 -B ../../tools/witness-rigidity/replay.py ReadProductTransportAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/hybrids/transport.py
~~~

The three-bit control includes zero coordinate weights. It checks all nonempty classes, three partitions and eight translations for each weight vector. Of 18,360 couplings, 5,040 never put both donors inside the class simultaneously. A constant donor shows why preserving the marginal is essential.

[Coupling a neighborhood](../coupling/README.md) computes the exact local optimum when the samples may be correlated.
