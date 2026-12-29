# Repeated probes and exchanges on a matching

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
