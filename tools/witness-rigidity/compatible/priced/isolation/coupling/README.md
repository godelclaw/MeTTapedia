# Coupling the choices on a neighborhood

Suppose a right vertex is present exactly when its neighbors are absent in one sample. We would like many of those same neighbors to be present in a second sample. Each sample separately has a prescribed product distribution. How much conflict can we force by correlating them?

## The exact one-event problem

Let $P$ be an event and $f$ any real score on a nonempty finite uniform space. [FiniteCouplingDual](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/FiniteCouplingDual.lean) proves an attained equality
$$
\max_{\sigma}\mathbb E[1_P(x) f(\sigma x)]
=\min_{a\in\mathbb R}\left(\Pr(P)a+\mathbb E (f-a)_+\right)
$$
over permutations $\sigma$ of the space. The left side is a finite rearrangement problem. For positive event mass the right side is the mass times an upper tail average, as in the [Rockafellar–Uryasev variational formula](https://sites.math.washington.edu/~rtr/papers/rtr187-CVaR2.pdf). The equality also holds at mass zero. [FiniteCouplingOrder](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/FiniteCouplingOrder.lean) maps $P$ onto a set that includes every point scoring above a quantile and fills the remaining places from ties. No additional random variable is necessary.

For nonnegative integer $f$, take $P=\{f=0\}$ and assume $\Pr(f>1)\le\Pr(P)$. Write $e=\Pr(P)$ and $u=\mathbb E f$. Then the maximum is
$$
\min(u,u-1+2e).
$$
All scores above one fit, and any omitted positive scores are ones. Equivalently a minimizing threshold is zero or one. [FiniteCouplingOptimum](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/FiniteCouplingOptimum.lean) proves the identity. The hypothesis matters. With three independent fair bits and their sum as score, the formula gives $3/4$ and the optimum is $3/8$.

## The loss per missing neighbor

For $m$ independent coins with active probability $p$ and inactive probability $q=1-p$, let $f$ count active coins. The condition becomes $q\le (2q+mp)q^m$ when $q>0$. It suffices to check this at the largest $m$ under consideration. See [FiniteCouplingCoin](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/FiniteCouplingCoin.lean) and [FiniteCouplingCapacity](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/FiniteCouplingCapacity.lean).

Now let $m+b=d$. Suppose $dp\ge1$ and $q^d\le3/8$. The benefit of the $m$ assigned neighbors, when another $b$ independent coins must all be inactive, satisfies
$$
q^b\min(mp,mp-1+2q^m)\ge dp-1+2q^d-dp^2 b .
$$
For the first branch use $q^b\ge 1-bp$ and $bp(1-bp)\le1/4$. For the second, $(mp-1)q^b\ge mp-1-bp(dp-1)$ holds for either sign of $mp-1$. The formal lemma is in [FiniteCouplingLoss](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/FiniteCouplingLoss.lean).

[FiniteCouplingScale](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/FiniteCouplingScale.lean) takes $d=100$ and $p=21/1838$, realized by a uniform symbol in a disjoint sum of alphabets of sizes 21 and 1817. For every $m\le100$ the capacity condition holds, and the gain is at least
$$
0.77637 - 0.013055(100-m).
$$
All decimals are exact rationals. A coupling on one neighborhood can interact with the choices at other vertices. Applying this bound simultaneously requires a separate compatibility argument.

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.FiniteCouplingDual Mettapedia.Combinatorics.WitnessRigidity.FiniteCouplingScale
lake env python3 -B ../../tools/witness-rigidity/replay.py FiniteCouplingScaleAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/coupling/tail.py
~~~

The control exhausts permutations for 6,144 score and mass combinations including ties and negative scores. It also counts strings by integer multiplicity at all 101 group sizes. The affine estimate has its least slack at 100.

## Simultaneous gains with overlapping neighborhoods

Fix a collection of neighborhoods $D_j$ of at most 100 coordinates each, indexed by $j\in S$, and a set $T$ of coordinates that must stay fixed. For a home word $x$ use a single permuted guest word $\sigma x$ for the whole collection. A neighborhood gains one unit per active home coordinate in it if its guest neighborhood is empty, and zero otherwise.

Write $L=(\bigcup_{j\in S}D_j)\setminus T$. [FiniteCouplingAssign](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/FiniteCouplingAssign.lean) proves that some permutation fixing every coordinate in $T$ has expected total gain at least
$$
0.77637|S|-0.013055(100|S|-|L|).
$$
The loss term counts missing incidences, fixed coordinates and repeated uses of the same external coordinate.

Assign each element of $L$ to one neighborhood containing it. Within the resulting disjoint groups, perform the optimal permutations independently. [FiniteCouplingBlocks](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/FiniteCouplingBlocks.lean) glues them to a permutation on all words. The remaining members of each neighborhood still need to be inactive. Even if they are assigned to other groups, uniformity of the **guest** word makes these coin tests independent of the local gain on the assigned group. To see this, use the inverse permutation to recover the home values of the group from the guest values of just that group. [FiniteCouplingPassive](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/FiniteCouplingPassive.lean) proves the identity and [FiniteCouplingCompatible](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/FiniteCouplingCompatible.lean) sums the contributions with the incidence bound.

### Why optimizing each neighborhood separately can fail

Take three coordinates with active probability $1/4$ and the three two-element neighborhoods. For a single pair, at most $7/16$ of home words have a hit, and $9/16$ of guest words are clear. A permutation can put every home hit opposite a clear pair. If all three pairs attain that full gain simultaneously, **any** active home coordinate forces all three guest coordinates to be inactive. This requires mapping 37 of the 64 words into 27. The same marginal obstruction applies to randomized couplings.

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.FiniteCouplingAssign
lake env python3 -B ../../tools/witness-rigidity/replay.py FiniteCouplingAssignAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/coupling/groups.py
~~~

The control checks 225 permutations on four-letter words with one fixed coordinate, including overlapping neighborhoods. Of 450 neighborhood bounds, 121 are strict. It also checks the three-coordinate obstruction.

## Three eighths of the vertices in conflicting edges

[GatePiecesCoupled](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/GatePiecesCoupled.lean) proves the following two results on the same family. There are absolute constants $B,E>0$ such that for every sufficiently large even $v$ a simple bipartite graph on $v$ vertices of maximum degree 100 has a scale $a>v/B$ with these properties.

1. Cover the independent sets by arbitrary certificates, each with its own partition into parts of size at most $100a$. For each part one can choose any independent set with that certificate and keep its values on the part. If every assembly induces at most **$3v/8$ undirected edges**, there are more than $2^{\lfloor v/(4\cdot10^{15}+1)\rfloor}$ certificates.
2. A decomposable circuit accepting every independent set and inducing at most $3v/8$ edges on every accepted input has more than $2^{\lfloor v/E\rfloor}$ gates. It can reuse gates arbitrarily, choose among overlapping alternatives and use arbitrary predicates on up to $100a$ variables as leaves.

The threshold counts edges per vertex. At degree 100 it permits about $0.75\%$ of the edges of these graphs. The [independent donor proof](../hybrids/README.md) has a larger exponent and allows larger pieces at a smaller conflict threshold. Both are statements about restricted computations. A circuit with unrestricted conjunctions tests independence by combining all individual edge constraints.

### Incidence budget

The graphs have equal parts, at least $(50-1/20000000)v$ edges, and each set of at most $10101a$ vertices induces at most $1.00005$ times its size in edges. For a piece $T$ of the certificate let $S$ be its right vertices and $L$ their neighbors outside the piece. Then $|T\cup L|\le101|T|$. Every edge touching $S$ is internal to this enlarged set, so
$$
\sum_{j\in S}\deg(j) \le 1.00005(|T|+|L|)\le 1.00005|T| + |L| + 0.005|S|.
$$
Summing gives $\sum_T (100|S|-|L|)\le1.003v$. See [FiniteCouplingExterior](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/FiniteCouplingExterior.lean) and [FiniteCouplingExteriorTotal](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/FiniteCouplingExteriorTotal.lean).

### One shared source of randomness

Choose each left vertex with probability $21/1838$ independently, and include each right vertex if all its neighbors are absent. The word of uniform symbols generating this independent set is called the home word. For each piece, transform that word by its own permutation from the simultaneous gain lemma. Use the resulting guest word to generate the donor for the piece. As the permutation fixes the coordinates in the piece, every left vertex keeps its home value in the assembly.

Each right vertex now earns the gain of its neighborhood as the number of conflicting edges touching it. The expected total is at least
$$
0.77637v/2-0.013055\cdot1.003v\ge0.37508v .
$$
[FiniteCouplingDonors](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/FiniteCouplingDonors.lean), [FiniteCouplingSource](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/FiniteCouplingSource.lean) and [FiniteCouplingScore](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/FiniteCouplingScore.lean) give this construction and identify its score with half the number of directed conflicts.

### Moving into a certificate

Use the [transport inequality](../hybrids/README.md#correlated-samples-without-simultaneous-conditioning) with one donor per piece. A local cost is 100 times the number of changed vertex values on that piece. Upon changing the same input word for all donors, the sum is at most 10100 times the number of modified left symbols. Each such symbol can alter at most 101 vertices, each touching at most 100 edges. Therefore the sum of squared weights is at most $51005000v$. See [FiniteCouplingCharge](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/FiniteCouplingCharge.lean) and [FiniteCouplingEdits](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/FiniteCouplingEdits.lean).

Suppose a certificate has probability at least $2^{-\ell}$ under the independent-set law. Repairing the donors into its preimage bounds the score by $0.375v$, so
$$
2(0.00008v)^2 \le \ell\log(2)\cdot51005000v.
$$
This gives $v\le 4\cdot10^{15}\ell$. The argument in [FiniteCouplingCost](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/FiniteCouplingCost.lean) and [FiniteCouplingCover](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/FiniteCouplingCover.lean) works with a different coupling for every certificate, while the independent-set law stays fixed. [GatePiecesStable](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/GatePiecesStable.lean) applies the resulting mass bound to the short gate records, including for circuits accepting only some of the independent sets. The constants are conservative. The proof gives no optimality claim for the threshold.

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.GatePiecesCoupled
lake env python3 -B ../../tools/witness-rigidity/replay.py GatePiecesCoupledAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/coupling/graph.py
~~~

The control checks 131,072 assemblies over all 512 bipartite graphs on three plus three vertices and four partitions. It uses a four-symbol alphabet to enumerate whole permutations, then checks the degree-100 aggregate inequalities separately with rational arithmetic.

## How much reuse pays for separate observations?

Suppose a finite sample $x$ requests $d(x)$ and offers $s(x)$ in an ordered space $Y$. Think of $d(x)$ as a set of features that must survive a change of representation. An offer $s(z)$ can satisfy $d(x)$ if $d(x)\le s(z)$. A principal test at $t$ compares the number of requests and offers above $t$.

**Exact price.** Suppose $Y$ has binary meets and a bottom element, requests take values in $A\subseteq Y$ containing bottom, and offers can take any value. Fix arbitrary nonnegative integer capacities $c(y)$. The following are equivalent.

* For every finite sample space and every pair $d,s$ passing every principal test, all requests can be assigned simultaneously. An offer at position $z$ may be used at most $c(s(z))$ times.
* For every $y$, each finite antichain in $A\cap{\downarrow}y$ has size at most $c(y)$.

The result holds for infinite $Y$ as well. If the widths below a value are unbounded, no finite price at that value suffices. For a finite set of features $y$, with arbitrary subsets as requests, the sharp price is
$$
c(y)=\binom{|y|}{\lfloor |y|/2\rfloor}.
$$
Each offer is charged by its own size, independently of the size of the feature vocabulary. See [FiniteCouplingSharp](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/FiniteCouplingSharp.lean) and [FiniteCouplingSperner](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/FiniteCouplingSperner.lean). A particular sample may need much less. The lower bound varies the sample size.

### Proof

* **Service with capacities.** For any subfamily $U$ of requests, let $N(U)$ be all positions that could serve at least one of them. Hall's theorem on separate copies of the offers gives the exact test $|U|\le\sum_{z\in N(U)}c(s(z))$. See [FiniteCouplingRoutes](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/FiniteCouplingRoutes.lean).
* **Upper bound.** Take the minimal generators of $d(U)$ from [IsolationBasis](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/IsolationBasis.lean). Every request in $U$ lies above one. Sum the principal comparisons over these generators. An offer contributes at most the width below its own value, and only positions in $N(U)$ contribute. This proof in [FiniteCouplingWidth](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/FiniteCouplingWidth.lean) works for arbitrary partial orders, different demand and supply sample spaces, position-dependent capacities, and tests at attained requests alone.
* **Lower bound.** For a nonempty antichain $B$ below $y$, take sample space $B\times B$. Put requests at the diagonal, one per element. A single diagonal position offers $y$. Off the diagonal $(a,b)$ offers $a\wedge b$. Fill every unused entry with bottom. A nonbottom threshold passed by $j>0$ requests is passed by at least $1+j(j-1)$ offers. Yet only the distinguished position can serve any diagonal request. This forces $c(y)\ge |B|$ regardless of all the other prices. See [FiniteCouplingMeets](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/FiniteCouplingMeets.lean) and [FiniteCouplingSharp](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/FiniteCouplingSharp.lean).
* **Single use.** Every pair of allowed requests with a common upper bound must be comparable, and that condition suffices. The common-upper-bound condition matters when $Y$ has no greatest element. See [FiniteCouplingCones](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/FiniteCouplingCones.lean).

This is a quantitative comparison of [upper orthant order](https://link.springer.com/article/10.1007/s10687-024-00486-0) with ordinary stochastic order. The [finite Hall proof of Strassen's theorem](https://galton.uchicago.edu/~lalley/Courses/388/Matching.pdf) supplies the simultaneous criterion. [FiniteCouplingHall](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/FiniteCouplingHall.lean) specializes it to permutations of uniform samples and upper sets of any preorder. The set-valued price uses [Sperner's theorem in Mathlib](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Combinatorics/SetFamily/LYM.html). The extra conclusion here is the sharp local capacity required to upgrade principal comparisons to simultaneous service.

### Coordinate application

For an iid word let each active site $i$ require inactivity in a second word at every $j$ related to $i$. The demand is the neighborhood of the active set. The offer is the inactive set. [FiniteCouplingHall](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/FiniteCouplingHall.lean) proves that a single permutation avoiding all conflicts exists exactly when every increasing event has at least as much supply as demand.

For the relation $S\times T$ this reduces to $(1-p)^{|S|}+(1-p)^{|T|}\ge 1$ where $p$ is the activity probability. Necessity follows by counting words. Sufficiency uses the quantile permutation in [FiniteCouplingRectangle](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/FiniteCouplingRectangle.lean). With three sites and $p=1/4$, every square on two sites admits a permutation. A simultaneous permutation would have to serve all 37 words with some activity using the 27 completely inactive words. [FiniteCouplingThree](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/FiniteCouplingThree.lean) verifies the separation. This example tests overlapping relations. It does not show that all principal tests on the full relation pass.

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.FiniteCouplingSperner Mettapedia.Combinatorics.WitnessRigidity.FiniteCouplingThree
lake env python3 -B ../../tools/witness-rigidity/replay.py FiniteCouplingSpernerAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/coupling/width.py
~~~

The independent control enumerates 50 naturally labelled meet orders of at most five points and all request alphabets containing bottom. Among 88,802 passing pairs of three-element multisets, 851 fail single use. An augmenting-path matcher verifies 3,373 sharp prices and six Boolean middle layers. The control uses one offer per unordered pair, so even the smaller sample with $1+\binom{|B|}{2}$ positions suffices for the obstruction.

## The exact price of a change of representation

A finite sample can require far less reuse than the worst case over samples. Let $X$ index requests, $Z$ index offers and $d(x)\le s(z)$ mean that $z$ serves $x$. This can encode any bipartite relation, by requesting a singleton and offering a set. Assume there is at least one offer and each request can be served individually.

Write $N(U)$ for all offers serving at least one request in $U$. The exact price is
$$
\rho=\max_{U\ne\varnothing}\frac{|U|}{|N(U)|}
=\max_{Q\text{ increasing},\ s^{-1}(Q)\ne\varnothing}
\frac{|d^{-1}(Q)|}{|s^{-1}(Q)|},
$$
where the first value is taken to be zero for no requests. Use counts even when the sizes of $X$ and $Z$ differ. On equal uniform spaces the ratios are also ratios of probabilities. The price is the reciprocal of the minimum expansion ratio for nonempty requests. This quantity is related to [bottleneck decompositions in resource sharing](https://www.ifaamas.org/Proceedings/aamas2020/pdfs/p1813.pdf), which study allocation problems on graphs.

* **Fractional service.** $q>0$ copies per request fit into $p$ slots per offer precisely when $p/q\ge\rho$. Ordinary whole requests therefore cost $\lceil\rho\rceil$. See [FiniteCouplingFactor](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/FiniteCouplingFactor.lean), [FiniteCouplingOptimumRatio](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/FiniteCouplingOptimumRatio.lean) and [FiniteCouplingTight](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/FiniteCouplingTight.lean). The maximum exists even in an infinite preorder because there are only finitely many attainable count pairs.
* **Transfer.** Allow extra matches without removing any old one. For a positive price the value stays the same precisely when some maximizing request set gains no new neighbor. Extra matches to its old neighbors do no harm. This equivalence in [FiniteCouplingTransfer](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/FiniteCouplingTransfer.lean) is for the exact price. Rounding can hide a strict improvement.
* **Independent composition.** A request pair must be served in both coordinates. The exact price multiplies. To upper bound an arbitrary increasing test, fix one coordinate, use the other comparison, exchange the sums and repeat. The product of two maximizing tests attains the bound. [FiniteCouplingProduct](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/FiniteCouplingProduct.lean) and [FiniteCouplingPower](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/FiniteCouplingPower.lean) prove the result for two factors and any finite number of independent copies. The whole-request cost for $n$ copies is $\lceil\rho^n\rceil$. [FiniteCouplingRecode](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/FiniteCouplingRecode.lean) allows separate relabellings on the two sample spaces and an order isomorphism on observations.

Two relaxations can preserve the price individually and lower it jointly. Start with two requests having different unique offers, plus an unused third offer. Let each relaxation allow one request to use the spare offer. Each alone leaves a singleton of price one. Together the price drops to $2/3$. For the rounding effect, three requests sharing two offers require a capacity of two slots per offer. A product with two requests sharing three offers costs just one slot per offer, since the exact prices multiply to one.

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.FiniteCouplingPower
lake env python3 -B ../../tools/witness-rigidity/replay.py FiniteCouplingPowerAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/coupling/product.py
~~~

The control checks 1,449 single extensions and finds 30 pairs of individually safe changes that jointly lower the price. It also checks all 1,323 products of supported two-by-three and three-by-two relations. Direct slot matching agrees with the tight subset calculation, with 234 strict savings from multiplying before rounding.

## A symmetric ladder with exponential reuse

Take the simple bipartite graph with two sides numbered $1,2,3,4$ and an edge from left $i$ to right $j$ exactly when $|i-j|\le1$. This is a ladder of maximum degree three. Independently at each vertex choose a uniform symbol from eleven, active on three of them. A word requests inactivity at every neighbor of each active site. A second word supplies its own inactive sites.

For $n$ disjoint ladders **all** $2^{8n}$ principal comparisons pass, yet the least whole number of times one must allow any one word to be used is
$$
\left\lceil(7473/7168)^{2n}\right\rceil.
$$
The assignment may depend jointly on the entire input word. [LadderLaw](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/LadderLaw.lean) proves both conclusions and rules out a permutation for every positive $n$. [LadderGraph](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/LadderGraph.lean) checks the degree and proves that the comparisons mean exactly the absence of a conflict across every graph edge.

### The separating observation

On one half the attainable demands are two chains sharing their endpoints. Here $123$ means the subset containing sites 1, 2 and 3. Counts are out of $11^4=14641$.

| Exact demand | Empty | 12 | 34 | 123 | 234 | 1234 |
|---|---:|---:|---:|---:|---:|---:|
| Count | 4096 | 1536 | 1536 | 2112 | 2112 | 3249 |

Testing for the pair $23$ gives 7473 requests and 7744 offers. The combined test “contains $123$ or $234$” keeps all 7473 requests but discards the 576 offers that contain exactly $23$. Only 7168 offers remain. Every separate comparison still passes, including the ones for $123$ and $234$.

[LadderSlots](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/LadderSlots.lean) reduces an exact four-symbol count to four binary sums. [LadderPrices](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/LadderPrices.lean) bounds every increasing test by the ratio $7473/7168$ using monotonicity of its indicators. [LadderOne](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/LadderOne.lean) checks all 16 principal tests and exhibits the attaining union. Swapping the two offer halves yields the symmetric graph. Multiplicativity then gives the full formula.

This is an obstruction to combining coordinate tests by one permutation. It has no read restriction and supplies no circuit size conclusion on its own. In particular, its ten edges on eight vertices violate the small-set sparsity hypothesis used for the earlier circuit bound.

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.LadderLaw
lake env python3 -B ../../tools/witness-rigidity/replay.py LadderLawAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/coupling/ladder.py
~~~

The control enumerates all 167 nonempty increasing events on one half and checks the unique maximum. On the full graph it checks 256 principal comparisons and runs an integral flow calculation on 36 request types and 256 offer types. At single use it leaves 4,465,505 of the $11^8$ requests unserved.
