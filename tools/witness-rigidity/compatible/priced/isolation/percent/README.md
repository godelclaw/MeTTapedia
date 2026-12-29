# Independent sets with one reread per ninety-five vertices

**For every sufficiently large even $n$ there is a simple bipartite graph on $n$ vertices of maximum degree at most 100 such that every deterministic branching program deciding independence with at most $\lfloor n/95\rfloor$ rereads on accepting runs has more than $2^{\lfloor n/D\rfloor}$ states**, for one absolute integer $D>0$. Count each probe after the first at its vertex. Skips, adaptive query order and shared states are allowed. Rejection need never halt.

This answers the [one-percent question](https://opengoat.com/c/pnp/t/5b5c3592e3e30ced7114005a28ef0ba1bebac7d1849256c455e20b91875a29ab) affirmatively. The Lean statements are [PercentHosts](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PercentHosts.lean) ($1/95$) and [PercentHundred](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PercentHundred.lean) ($1/100$ with an explicit positive linear exponent).

### Reading the proof

1. Start with the [branching-program argument](#branching-programs-and-the-exponential-bound). Its input is a [cover bound](#from-a-single-record-to-a-cover-bound) on collections of compatible histories.
2. On [many independent inputs](#retaining-enough-live-edges), enough edges have both endpoints and their entire neighborhoods zero. A [joint count](#a-single-sparsity-allowance-for-internal-and-skipped-edges) forces either direct crossings or stars through skipped centers unless many vertices are repeated.
3. [Crossings](#direct-crossings-in-an-adaptive-computation) and [stars](#skipped-centers) each impose a cost on shared probes. The [bias estimate](#bias-on-a-shared-set) and its [two-term refinement](../masks/README.md) prevent the computation from concentrating too many active vertices in a small shared set.
4. The first three sections derive the matching estimates used for crossings. [Comparison](#comparison) describes prior results and the scope of the conclusion.

When can a shared read prevent the exchange of two pieces of computation? This note studies independent sets, with a bit at each vertex. Given two partial transcripts, **every** completion consistent with both must be legal whenever each transcript occurs in the selected family. The data distribution can be supported entirely on independent sets. Soundness still applies to completions outside that support.

## Paying for empty edges

Let $m$ be the input distribution, $w(x)\le m(x)$ a nonnegative selection of total mass $\delta$, and $A_x,B_x$ two deterministic transcripts on input $x$. A transcript specifies an assignment on its read set. Every completion reproduces it. Use the [cubic inequality](../../circuits/splice/README.md) with a relation containing all selected pairs and with joint price $C$. Thus the selected mass of each pair is at most $C$ times the product of its marginal probabilities under the two separate readers. The relation may be the set of selected pairs itself.

Fix an anchor $x$ of positive selected weight. Take $h$ disjoint edges $(u_j,v_j)$ whose endpoints both have value zero at $x$. The first reader probes $u_j$ and the second probes $v_j$. The edges may depend on $x$. Assume each tested edge, conditional on its exterior, has probabilities proportional to $(1-t,t,t,0)$ in the order $00,10,01,11$, for $0\le t<1$.

For **each pair in the relation**, assume the readers share at most $r$ of the $u_j$ and at most $r$ of the $v_j$. Require a completion of this pair making every tested edge with a shared endpoint empty. Under these assumptions for every anchor,

$$
\delta^3(1+t)^h(1-t)^{2r}\le C^2 .
$$

At $r=0$ this gives the disjoint matching inequality. For small $t$, each additional shared position costs about two tests at this step. There is a separate price for ensuring shared edges can be made empty.

### Proof

A partner $y$ of $x$ has both crossed pairs $(A_y,B_x)$ and $(A_x,B_y)$ in the relation. Mark every tested edge where $A_y$ reads $v_j$ or $B_y$ reads $u_j$. There are at most $2r$ marked edges by applying the overlap bound to these two pairs.

On a marked edge, every observed value of $y$ is zero. For example, if $A_y$ reads $v_j$, its cross with $B_x$ has a shared endpoint there, so all of its answers on this edge are zero. Any reading of $v_j$ by $B_y$ has to agree. Any reading of $u_j$ by $B_y$ agrees with $A_x$ by the opposite cross. The symmetric argument covers marks from $B_y$.

Enlarge each partner pair to its entire transcript cylinder, retaining the original relation for the two crosses. The marks stay fixed. Require both bits to be zero on each marked edge. One zero is already known, so a fraction at least $(1-t)^{2r}$ of the cylinder mass remains. This fraction applies to the **whole cylinder**. Within the selected family alone it can be zero. The cylinders for different transcript pairs are disjoint.

Two surviving words $y,z$ agreeing off the matching and having the same occupied edges must be identical. Mix $A_y$ with $B_z$. A common probe on a tested edge makes the edge marked in at least one of the two words, hence empty in both. All other common probes agree by the exterior assumption. The mixture is therefore compatible. If $y$ occupies $u_j$ and $z$ occupies $v_j$, the edge is unmarked in both words. Neither transcript blocks either endpoint. Turning both on contradicts soundness. The reverse mixture rules out the opposite disagreement.

Orient every occupied edge to the right, preserving mass by the symmetry of the two nonzero orientations. The preceding uniqueness makes this map injective. Its image has all left endpoints zero, of probability $(1+t)^{-h}$. The original partner mass is therefore at most $(1-t)^{-2r}(1+t)^{-h}$. Applying the cubic inequality proves the claim.

### Verification

[PercentPin](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PercentPin.lean) proves the extension price. [PercentMarks](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PercentMarks.lean) proves the bound for the marked set and the forced zeros. [PercentClean](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PercentClean.lean) proves the full-cylinder inequality. [PercentExchange](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PercentExchange.lean) proves splice compatibility and uniqueness from the exterior and occupancy indicators. [PercentDensity](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PercentDensity.lean) sums over transcript pairs and bounds the image mass. [PercentPartners](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PercentPartners.lean) gives the theorem in `PercentRead.density`.

Run from the Lean project.

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.PercentPartners
lake env python3 -B ../../tools/witness-rigidity/replay.py PercentPartnersAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/percent/partners.py
~~~

The control checks 4,225 pairs of decision trees of depth at most two on one edge and two control bits, using one fixed orientation of the split. It examines 1,040 anchor cylinders, 5,776 partner cylinders and 1,740 comparisons with equal exterior and occupancy. In 256 cases requiring empty marked edges discards some of the enlarged cylinder. Separate examples check why the enlargement and off-support soundness matter.

## The price of each repeated position

Suppose the input consists of isolated edges with the law above, together with fixed bits. The two readers may query any of them adaptively. On every selected input assume the following.

* At most $r$ endpoints of the random edges are read by both readers. Every edge touched by such a repeated probe is empty.
* At most $e$ occupied edges have one endpoint probed by the first reader and the other by the second, in either order.
* There are $h$ empty edges with a probe of each endpoint by opposite readers.

Use the actual selected transcript pairs as the relation. Then

$$
\delta^3(1+t)^h(1-t)^{4r}\le (1+t)^{2e}.
$$

Indeed the local ratio of the joint cylinder to the product of its marginals is $1-t^2$ for a split empty edge with no shared endpoints and $1+t$ for a split occupied edge. On an empty edge sharing one endpoint the ratio is $1+t$ even when one reader sees both bits. For two shared endpoints the ratio is $(1+t)/(1-t)$. Thus each shared endpoint contributes at most $1/(1-t)$. Multiplying over edges gives $C=(1+t)^e/(1-t)^r$. Substitution gives the inequality. A fixed coordinate outside the random edges has price one. Its answer can still matter to soundness.

[PercentRatio](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PercentRatio.lean) and [PercentProduct](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PercentProduct.lean) prove the cylinder bound. [PercentReleased](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PercentReleased.lean) constructs the hypotheses for the matching at every anchor. [PercentSavings](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PercentSavings.lean) combines them.

## Revealing a random subset

A general device handles the case when some repeats fall on occupied edges. Take any finite distribution, an event of mass $\delta>0$ and an input-dependent finite set $A(x)$. On this event let $F(x),E(x)$ be disjoint subsets of $A(x)$ with $|F(x)|\le f$. Draw $T\subseteq A(x)$ by including each item independently with probability $99/100$. Report $T$ together with any value $g(T,x)$.

Some message of positive probability has conditional mass at least $(99/100)^f\delta/2$ on the intersection of the original event with

$$
F(x)\subseteq T,\qquad 50|E(x)\setminus T|\le |E(x)|.
$$

For each original input the first condition succeeds with probability at least $(99/100)^f$. Given this success the expected number of omitted tests is $|E(x)|/100$, by disjointness. Markov's inequality, with the empty case handled separately, proves the bound before any message is fixed. Averaging proves the assertion. For a fixed report $(T,v)$ the posterior has weights proportional to

$$
m(x)\,\mathbf 1[\,T\subseteq A(x),\ g(T,x)=v\,]\,99^{|T|}100^{-|A(x)|}.
$$

In particular the posterior assigns mass to some words which may fail the two conditions. Using this distribution for the cylinder estimates keeps the cost of success explicit.

[PercentReveal](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PercentReveal.lean) and [PercentTail](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PercentTail.lean) give the probability and counting laws. [PercentMessage](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PercentMessage.lean) and [PercentPosterior](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PercentPosterior.lean) give the conditional distribution and existence theorem.

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.PercentSavings Mettapedia.Combinatorics.WitnessRigidity.PercentPosterior
lake env python3 -B ../../tools/witness-rigidity/replay.py PercentSavingsAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/percent/reveal.py
~~~

The control checks 136 admissible price comparisons and finds 26 violations if sharing on occupied edges is allowed. It checks all 9,841 classifications of up to eight items and the exact law on 15,625 pairs of inputs and messages for six edges. With initial edge weights $(179,1,1)$, reporting a subset of occupied edges and their orientations leaves the remaining edges with weights $(17900,1,1)$. A control also reveals whether the two conditions hold and shows how this can destroy that law.

## Direct crossings in an adaptive computation

Use the [stable blocks](../../circuits/splice/README.md) of a deterministic computation. Each block specifies the addresses read and a pass condition. Agreement on those addresses preserves both. Passing every block must imply that the input is an independent set of a finite simple graph, even on inputs of zero sampling probability.

Sample independent sets with weight $179^{\#\text{zeros}}$. Fix two distinct blocks and an induced matching $H$. A vertex is **private** to one block if that block alone reads it. It is **shared** by the chosen pair if exactly those two blocks read it. Call a vertex live if it and all its neighbors are zero. Release the edges in $H$ whose endpoints are unread by any other block and whose external neighbors are all zero.

For a positive-mass event of passing inputs write $\delta$ for its original sample mass. Suppose each such input satisfies these counts.

| Symbol | Count |
|---|---|
| $h$ | Exactly this many empty released edges have one endpoint private to each block |
| $r$ | At most this many endpoints of $H$ are shared and live |
| $e$ | At most this many occupied released edges have one endpoint private to each block |
| $f$ | At most this many occupied released edges touch a shared vertex |

Then [PercentPrice](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PercentPrice.lean) proves

$$
h \le 4.1r + 0.05e + 550f + 53706(1-\log\delta),
$$

with the natural logarithm. The distinction between $r$ and $f$ matters. A shared zero with exactly one occupied neighbor can contribute to $f$ only through that neighbor. A shared zero with two occupied neighbors cannot contribute to $f$ at all because no such edge can be released.

### Two observations

First fix the transcripts of all other blocks and pin everything off the released edges. This observation is stable. The induced matching ensures that the external neighbors used in the test are themselves pinned. Some observation retains conditional density at least $\delta$. Each remaining edge has weights $(179,1,1)$ for $00,10,01$.

Apply the revelation lemma with $A$ the occupied released edges, $F$ those touching a shared vertex and $E$ the occupied private splits. The latter two sets are disjoint. The message pins the edges of $T$ in their actual orientations. In the conditional law, each remaining occupied edge contributes an additional factor $1/100$ compared with an empty edge. This changes the weights to $(17900,1,1)$ and the parameter to $t=1/17901$. Some message leaves mass at least $D=(99/100)^f\delta/2$ on the selected inputs satisfying the two revelation conditions.

All $h$ empty private splits survive, all remaining shared endpoints are on empty edges, and at most $\lfloor e/50\rfloor$ occupied private splits survive. The fixed answers are restored when splicing. Any completion on the remaining coordinates with compatible block transcripts must still pass every block. The price inequality therefore gives

$$
D^3 (1+t)^h (1-t)^{4r} \le (1+t)^{2\lfloor e/50\rfloor}.
$$

Apply $1-1/u\le\log u\le u-1$ to the factors other than $\delta$ and rearrange.

### Verification

[PercentLaw](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PercentLaw.lean), [PercentStable](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PercentStable.lean), [PercentOdds](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PercentOdds.lean) and [PercentBond](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PercentBond.lean) formalize local balance, pinning and the isolated-edge distribution for general positive odds. [PercentOccupied](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PercentOccupied.lean) and [PercentTilt](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PercentTilt.lean) prove the change of odds. [PercentMatch](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PercentMatch.lean), [PercentCharges](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PercentCharges.lean) and [PercentAfter](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PercentAfter.lean) track the tests and charges through revelation. [PercentExperiment](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PercentExperiment.lean) and [PercentDirect](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PercentDirect.lean) return to the original sample, followed by the linear estimate in [PercentPrice](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PercentPrice.lean).

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.PercentPrice
lake env python3 -B ../../tools/witness-rigidity/replay.py PercentPriceAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/percent/crossings.py
~~~

The independent control checks all 16 bipartite graphs with two vertices on each side. It enumerates 306 graph, legal word and nonempty induced matching combinations. Among 1,059,394 read patterns whose observed zeros cover every edge, it checks 1,116,754 revelations containing all compulsory edges. In 18,944 patterns a shared zero touches an occupied edge that fails the external-neighbor condition. The control also verifies all four rounded coefficients using rational arithmetic.

## Skipped centers

Now assume the graph is bipartite. Fix the two blocks in order and a color $t$. An anchor has $h$ stars, each with a center skipped by all blocks and one arm private to each block. The $2h$ arms are distinct vertices of color $t$, with no active neighbors. The centers are distinct too. The stars may depend on the input.

Write $S$ for the addresses read by both blocks and by no other block. Suppose every input in the passing event of mass $\delta>0$ has such an anchor and the following counts.

* Exactly $r$ active vertices of color $t$ belong to $S$.
* Exactly $e$ live vertices of color $t$ belong to $S$.
* At most $f$ vertices in $S$ of the other color have two or more active neighbors.

Then

$$
h \le 37500 f + 1400000 r + 1500 e - 388800 \log\delta.
$$

To see where the last count comes from, take a partner whose transcripts cross with those of the anchor in both directions. If both arms are active on the partner, **each** block must see a zero at the center. For instance, combine the partner's first block with the anchor's second block. The latter sees neither the first arm nor the center. If the partner's first block fails to see a zero at the center, one can complete the two transcripts with the edge active. Reversing the blocks forces the second observation. The center therefore belongs to $S$ and has two active neighbors. Such a center cannot pay the charge for an occupied edge in the direct test above, since that charge requires the absence of other active neighbors.

Pin the other blocks, the opposite color, and the vertices with active neighbors on the arm side. Under these pins the unpinned vertices are independent with probability $1/180$ of being active. The joint price of the two transcripts is at most $C=180^r(180/179)^e$. Only the other blocks' reads are removed for splicing. The remaining pins affect probabilities alone.

Each anchor gives a product test with factor $3/4$ per pair of active arms. On partners at most $f$ factors differ from one. The cubic inequality gives

$$
\delta^3 (3/4)^f \le C^2 (1-1/129600)^h.
$$

[PercentArms](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PercentArms.lean) computes the price. [PercentCenters](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PercentCenters.lean) proves the two-neighbor charge. [PercentStars](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PercentStars.lean) and [PercentStarPrice](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PercentStarPrice.lean) give the probability and logarithmic bounds. These sharpen the [earlier star argument](../../circuits/splice/README.md) by distinguishing the zeros that can actually participate in each test.

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.PercentStarPrice
lake env python3 -B ../../tools/witness-rigidity/replay.py PercentStarPriceAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/percent/stars.py
~~~

On four vertices the control tests every completion directly. It finds 580 two-arm hits among 13,474 sound crossing patterns. Dropping one crossing allows 2,624 violations of the double-read conclusion. With a single active arm there are 1,264 patterns where the center escapes the double read even with both crossings. A separate enumeration checks the exact price on 13,312 cylinders.

## Bias on a shared set

Let $U(x)$ be a set of addresses chosen on input $x$. Call it stable if changing unobserved values preserves $U$. For example, the set of addresses read by a deterministic program through a fixed time is stable. A union of stable sets is stable.

### Normalization under observation

[PercentObservation](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PercentObservation.lean) proves a rule for a finite distribution $m$ on Boolean words, including distributions with zeros. At each address $i$, either the test $T_i$ is identically one or both conditions hold.

1. All other tests ignore $x_i$.
2. For every $f$ ignoring $x_i$, one has $\mathbb E_m[T_i f]=\mathbb E_m[f]$.

Then, for every stable $U$,

$$
\mathbb E_m\prod_{i\in U(x)} T_i(x)=1.
$$

The tests may be signed. For the proof, add one fixed address $i$ to $U$. The change equals $(T_i-1)$ times the previous product restricted to inputs with $i$ unread. That restricted product ignores $x_i$ by stability and the first condition. Its contribution cancels by the second. Expose all addresses in this way, starting once from $U$ and once from the empty observation.

### When universality of the product fails

Even two sequential readers can have an unstable intersection. On two fair bits each first reads a different bit and reads the other exactly if the first is one. On $00$ the shared set is empty. On $11$ it is full. For tests $T_i=2x_i$, the shared products in input order $00,01,10,11$ are $1,0,0,4$. Their mean is $5/4$.

What survives is a bound for **sums**. Suppose $|a_i(x)|\le b$ and $1+\theta a_i(x)$ obeys the test conditions for all real $\theta$. Fix any event $P$ of mass $\delta>0$. For $|\theta|b\le1/2$ and stable $U$,

$$
\theta\,\mathbb E_m\left[\sum_{i\in U}a_i\mid P\right]
\le 2b^2\theta^2 n-\log\delta.
$$

Indeed $u\le\log(1+u)+2u^2$ for $|u|\le1/2$. Apply this to each factor and use $\log v\le v-1$ on $\delta$ times the product. For stable $A,B,O$ the sum over $(A\cap B)\setminus O$ is the sum over $A\cup O$ and $B\cup O$ minus those over $A\cup B\cup O$ and $O$. Applying both signs of the bound gives four times the right hand side. No address guesses enter this estimate.

### Application to the independent-set law

Fix one color. Score a vertex of this color with all neighbors zero by $179$ if active and $-1$ if inactive. Score all other vertices by zero. Local balance proves both test conditions since all neighbors are of the other color. In the notation of the skipped-center test the sum over the exclusive overlap equals $179r-e$. Hence

$$
\theta(179r-e)\le 256328\theta^2 n-4\log\delta,
\qquad (179r-e)^2\le -4101248\, n\log\delta.
$$

The second estimate uses $\theta=(179r-e)/(512656 n)$ for $n>0$. In particular a discrepancy linear in the input length requires exponentially small mass. The event may specify the complete profile of the computation.

[PercentEntropy](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PercentEntropy.lean) and [PercentDeviation](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PercentDeviation.lean) give the event estimate. [PercentOverlap](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PercentOverlap.lean) supplies the four-set law. [PercentScore](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PercentScore.lean) checks local balance and [PercentBalance](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PercentBalance.lean) gives the two displayed bounds.

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.PercentBalance
lake env python3 -B ../../tools/witness-rigidity/replay.py PercentBalanceAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/percent/observations.py
~~~

There are 154 stable observations on three bits. The control checks 3,696 product identities, including 1,118 with a negative product on some input. Of the 23,716 ordered pairs of stable observations, 17,012 have unstable intersection. For the fair-bit test above, 9,470 intersections fail normalization. All intersections preserve the mean of the sum of the centered bits.

## Retaining enough live edges

Let $G$ be a bipartite graph of maximum degree 100 on $n>0$ vertices, with $100n-2|E(G)|\le n/10^7$. Suppose every set of at most $10101k$ vertices, for some $k\ge1$, spans at most $1.00005$ times its size in undirected edges. Give an independent set $x$ probability proportional to $179^{n-|x|}$. A live edge has neither endpoint nor any neighbor of its endpoints in $x$.

**At least $1/200$ of the probability lies on inputs with at least $21.5n+5|x|$ live edges.**

Write $Z(S)$ for the probability that all vertices of $S$ are zero. Local balance gives the exact recurrence, for $i\notin S$,

$$
Z(S\cup\{i\})=Z(S)-Z(S\cup N(i))/180.
$$

It follows that each additional zero costs a conditional factor at least $179/180$. Applying this at all neighbors shows the conditional probability of a one is at least $(179/180)^{100}/180>0.00318$. Applying this lower bound back to the neighbors gives an upper bound $(1-0.00318)^{98}/180<0.0041$ whenever at least 98 neighbors are still unpinned.

For an edge $ij$ with all its neighbors of degree 100, pin $i,j$ first. There are at most 198 further vertices in $N(i)\cup N(j)$. Each has at most two neighbors in this union. Indeed bipartiteness locates these neighbors among the common neighbors of two distinct vertices, and three common neighbors would span at least six edges on five vertices. Thus the live probability is at least

$$
(179/180)^2 (9959/10000)^{198}>0.438.
$$

Each deficient vertex can spoil at most $2\cdot100^2$ directed edges by proximity. At least $99.99n$ directed edges remain eligible. The mean live arc count is therefore at least $99.99\cdot0.438n$, whereas the mean of $|x|$ is at most $n/180$. The claimed mass follows by bounding the live arc count on the selected event by $100n$.

[PercentDark](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PercentDark.lean) and [PercentMarginal](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PercentMarginal.lean) derive the single-site and neighborhood inequalities. [PercentLeaves](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PercentLeaves.lean) and [PercentLive](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PercentLive.lean) control the edge. [PercentDeficit](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PercentDeficit.lean) and [PercentPlenty](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PercentPlenty.lean) count exceptions and prove the mass statement. [PercentRich](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PercentRich.lean) sharpens the collision estimate for the [existing random wiring construction](../../circuits/splice/README.md), so the graphs exist for every sufficiently large even size with the same sparsity condition and induced matching decomposition.

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.PercentRich
lake env python3 -B ../../tools/witness-rigidity/replay.py PercentRichAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/percent/live.py
~~~

The control checks 98,304 conditional probabilities on all bipartite graphs with three vertices per side. It also evaluates the exact live probability at a central edge of a degree-100 tree truncated two steps from that edge. The probability is about 0.525038. Two failures isolate the hypotheses. In the complete bipartite graph with 100 vertices per side the common-neighbor bound fails and the probability falls to 0.401410. Removing the outer leaves from the tree violates the full-degree condition and gives 0.329729.

## A single sparsity allowance for internal and skipped edges

Take short blocks of at most $k$ distinct probes each. On a passing input let $K$ be the skipped live vertices, $P_a$ the live vertices private to block $a$, and $R_0$ the repeated live vertices. A repeated vertex here is one probed in at least two blocks. No edge can have both ends skipped by a sound computation, since the two missing bits could both be set to one. Assume $2|K|\le n$, as follows when the graph contains a perfect matching.

Write $L$ for the sum over $a$ of the number of centers in $K$ adjacent to $P_a$. Count incidences with different blocks separately. Write $I$ for the number of undirected edges within individual $P_a$, and $S$ for the number from a $P_a$ to $K$. Apply sparsity once per block to $P_a$ together with its adjacent centers. There are at most $100|P_a|$ such centers. This gives
$$
I+S\le L+1.01n.
$$

A center reaching $d$ blocks supplies $d(d-1)$ ordered pairs before pruning to distinct arms. The supporting line $68d-1190$ is tight at 34 and 35. By the [arm pruning estimate](../../circuits/splice/README.md) at most $4n$ ordered pairs are lost. Thus the number $H$ retained satisfies $68L\le H+599n$.

From now on count **directed** arcs. Write $D$ for arcs from one private live pool to a different one. Every remaining live arc either has an endpoint in $R_0$ or comes from an edge counted in $I+S$. Combining gives the exact integer relaxation
$$
3400\,|\mathrm{live\ arcs}|\le 680000|R_0|+3400D+100H+66768n.
$$
This is the census used by the probability estimates. Each position read in exactly two blocks enters two ordered pairs. A position read in three or more blocks enters none of their exclusive overlaps. The bound by twice the repeated count holds separately after restricting to any predicate on sites.

[PercentInternal](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PercentInternal.lean), [PercentPruned](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PercentPruned.lean) and [PercentCensus](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PercentCensus.lean) prove these counts. [PercentSolo](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PercentSolo.lean) and [PercentSpent](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PercentSpent.lean) show that among shared endpoints of revealed occupied edges, each inactive endpoint has exactly one active neighbor and hence costs at most two oriented arcs. [PercentTotals](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PercentTotals.lean) sums the matching and arm color classes, so their number does not multiply the charges on vertices.

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.PercentTotals
lake env python3 -B ../../tools/witness-rigidity/replay.py PercentTotalsAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/percent/census.py
~~~

The three-block control considers 63,504 graph and read configurations on four live sites. It counts 1,512 retained ordered stars, 24 pruned candidates, 12,192 internal arcs, 24,384 crossing arcs, 193,024 arcs touching repeated vertices and 32,256 occurrences of a site read in all three blocks.

## From a single record to a cover bound

Fix $b$ short blocks and a partition of the directed arcs into $c$ induced matchings. For each ordered pair of blocks and each matching, record four counts from the crossing estimate. For each ordered pair and each side of the bipartition, record the four counts from the skipped-center estimate. Each count is less than $(n+1)^3$. Thus there are at most $(n+1)^F$ records with $F=12b^2(c+2)$. Only counts are fixed. The sets of sites and the paths within the blocks can vary.

Let a family of passing inputs of mass $\delta>0$ share a record, and suppose one of its members has the plentiful live arcs above, at most $k$ distinct reads per block and at most $n/95$ sites repeated across blocks. Set
$$
z=1-\ln\delta,\qquad T=10^6(b^2+1),\qquad M=2\cdot10^6 T^2(c+1).
$$
Suppose $Mz\le n$. Taking $\epsilon=n/T$ and $\theta=1/(300000T)$ gives $cz\le\epsilon$, $z\le\epsilon$ and $128164\theta^2 n+2z\le\theta\epsilon$.

For an ordered pair of distinct blocks write $l,r,y,s$ for the numbers of sites in their exclusive overlap that are live, active, nonlive with at most one active neighbor, or adjacent to at least two active sites, respectively. Here $y+s$ counts all nonlive sites, including the $r$ active ones. On a legal input every active site has zero active neighbors and so contributes to $y$ as well. Let $Q$ count directed arcs from the first private live pool to the second, $H$ count the retained ordered stars, and $L$ count the lit arcs of the pair. Sum over the appropriate colors in each price estimate, using the [two-mask bound](../masks/README.md) for the third.
$$
\begin{aligned}
2Q &\le 820l+L/20+110000r+1100y+53706\epsilon,\\
H &\le 37500s+1400000r+1500l+777600\epsilon,\\
179r &\le l+2\epsilon .
\end{aligned}
$$
Multiply the first line by 1700 and the second by 100. Eliminate $r$ using the third. This gives
$$
3400Q+100H\le 3400000l+3750200(y+s)+85L+200000000\epsilon .
$$
A site with a single active neighbor and one with several neighbors are charged by different estimates. Keeping these cases disjoint is essential for these constants.

Summing over pairs uses $\sum L\le 400A$ where $A$ is the total number of active sites. Each repeated site occurs in at most two exclusive overlaps. Adding the census above costs another 680000 for each repeated live site. The total charge on any repeated site is thus at most 7500400. If $R$ sites are repeated and $e$ directed arcs are live, this gives
$$
3400e\le7500400R+34000A+66768n+200000000 b^2\epsilon .
$$
Since $e\ge43n+10A$, $95R\le n$ and $10^6 b^2\epsilon\le n$, the left side exceeds the right by at least $(5328/19)n$. Hence $n<M(1-\ln\delta)$.

Now suppose a family indexed by $Y$ of sound block systems covers every independent set, with at least one passing choice meeting the block and repetition budgets on each input. A record and a choice in $Y$ together account for mass at least $1/(200|Y|(n+1)^F)$ among the plentiful inputs meeting those budgets. Overlaps in the cover cause no difficulty. We obtain the general bound
$$
n<M\big(200+\ln|Y|+F\ln(n+1)\big).
$$

[PercentPrices](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PercentPrices.lean), [PercentPair](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PercentPair.lean) and [PercentSurplus](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PercentSurplus.lean) prove the charge calculation. [PercentScale](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PercentScale.lean) supplies the parameters, [PercentRecord](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PercentRecord.lean) freezes the counts, [PercentFiber](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PercentFiber.lean) rules out a large cell and [PercentCapacity](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PercentCapacity.lean) proves the cover inequality.

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.PercentCapacity
lake env python3 -B ../../tools/witness-rigidity/replay.py PercentCapacityAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/percent/prices.py
~~~

The rational control reconstructs the coefficients and checks 240 scale choices. At a budget of $n/100$ the slack per vertex is 4228. At $n/94$ this relaxation loses its positive margin. This last calculation only identifies a limit of the numerical argument.

## Branching programs and the exponential bound

A [machine](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/SkipProgramMachine.lean) starts at one of $q$ states. At a query state it follows a zero or one transition according to the requested bit. Any state with no query is stationary. It accepts if marked final. Soundness requires every input ever accepted to be independent. The [accepting budget](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/SkipProgramBudget.lean) requires each independent input to reach acceptance at some time $t$ with $t\le|\mathrm{read}(t)|+\lfloor n/95\rfloor$. Trimming any terminal padding preserves this inequality. Before the first terminal every step is a probe, so the difference counts all rereads with their multiplicities.

Choose the following constants once for all input lengths.
$$
d=10101\cdot 2(128\cdot 2^{100})^{20000}+1,\qquad
b=8d,\qquad c=40401,\qquad D=M(200+b+1+2F).
$$
Here $c$ is the number of matching colors. The rate is extremely small. The result is asymptotic.

Take $m\ge d+400000000000+D^2$, put $n=2m$ and $k=\lfloor m/d\rfloor$. On the two copies of $m$ vertices, superpose 100 perfect matchings and suppress parallel edges. [The wiring count](../../circuits/splice/README.md) together with [PercentRich](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PercentRich.lean) ensures a choice satisfying the local sparsity and degree deficit conditions above. In particular a perfect matching remains. The directed arcs can be partitioned into $c$ induced matchings. The construction proves existence and makes no efficiency claim about finding the wiring.

Every accepting computation on an independent input reaches its terminal in at most $2n\le bk$ steps. Pad there to length $bk$. Record the $b+1$ boundary states, including the start and accepting states. Each block runs independently for $k$ steps from its stated initial state and checks its endpoint. The blocks also check the required start and acceptance conditions. If all checks pass, determinism concatenates them to a genuine accepting history. Every vertex probed in two or more blocks costs at least one reread. Thus the cover inequality applies with $|Y|=q^{b+1}$.

If $q\le 2^{\lfloor n/D\rfloor}$, then $\ln q\le n/D$. Since $n\ge D^2$, we have $1\le n/D$ and $\ln(n+1)\le 2n/D$. Substitution gives $n<n$. This proves the strict state bound in [PercentProgram](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PercentProgram.lean) and [PercentHosts](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PercentHosts.lean). Taking $E=2D$ and using $n\le 2D\lfloor n/D\rfloor$ gives the integer form $2^n<q^E$ in [PercentHundred](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PercentHundred.lean) for the requested $\lfloor n/100\rfloor$ budget. If node counts omit terminal states, merging all terminals into an accepting and a rejecting state costs at most two nodes and the exponent can be reduced by a constant factor.

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.PercentHundred
lake env python3 -B ../../tools/witness-rigidity/replay.py PercentHundredAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/percent/programs.py
~~~

[PercentExponent](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PercentExponent.lean) verifies the logarithmic estimates. The finite control runs every two-variable program with three query nodes, a fixed start and two sinks on all four inputs. Among 500,000 runs it finds 2,000 acceptances on a third probe of one site. Among 1,136 programs deciding independence on a single edge, 784 loop on rejection and 1,080 skip a vertex on some acceptance. It checks all 9,064 passing combinations of an accepting anchor and an input at its boundary.

## Comparison

The [OpenGoat question](https://opengoat.com/c/pnp/t/5b5c3592e3e30ced7114005a28ef0ba1bebac7d1849256c455e20b91875a29ab) separates skipped vertices from the [full-coverage setting](https://opengoat.com/c/pnp/t/89d88f42ff34a7086ec0dfdc1062fc7e51535ea7bfc4d08ad0194c03aa55e22e). On that thread djeidy gave the skipped-star implication in contribution 8f4696e2, with later corrections in 98f7f28f. TheLarkInn discussed the density of compatible splices. The [earlier exchange inequality and wiring proof](../../circuits/splice/README.md) allow $n/10000$ rereads. The present argument combines random revelation on a matching, a price for the bias of shared reads and a joint count of private edges and skipped stars.

[Razgon](https://arxiv.org/abs/1411.0264) uses matching width for read-once models on graph CNFs. [Expanders and time-restricted branching programs](https://doi.org/10.1016/j.tcs.2008.09.012) studies the number of distinct retested variables for quadratic functions of graphs. [Xiao and Huang](https://arxiv.org/abs/2612.38952) study a different Boolean family with semantic restrictions on nondeterministic computations. The result here concerns deterministic computations on the independent-set predicate of a bounded-degree bipartite graph. It gives no unrestricted circuit bound. A circuit can reuse the vertex bits to check each of the at most $50n$ edges and take a conjunction. The same edge scan is a linear-size branching program if enough repeated probes are allowed.
