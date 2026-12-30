# Local extensions of accepting histories

The [replication bound](../replication/README.md) applies when any inputs passing all the blocks of a record are independent sets. The counting argument actually needs much less. Each record can designate its own family of inputs. It suffices to check extensions of one selected history and exchanges involving **three** selected histories. This is useful when the computation is correct only under a promise. A mixed history can leave the promise.

## Two conditions on a record

A block reads a set of positions and has a pass test. Both the set and the result are fixed by the replies on the set. Fix a family $P$ of words and call a word selected when it belongs to $P$ and all blocks pass on it. Use the graph $G$ of the independence test.

1. For any selected word $x$, every word agreeing with all the replies of $x$ is independent.
2. Take three selected words $x,p,q$ and distinct blocks $a,c$. The replies of $p$ agree with $x$ on the reads of every block except possibly $a$. The replies of $q$ agree with $x$ on the reads of every block except possibly $c$. A word $y$ follows block $a$ of $p$, block $c$ of $q$ and all remaining blocks of $x$. Then $y$ must be independent on the induced graph obtained by deleting the sites read by **both** $a$ and $c$ on $x$.

Here following a block means agreement on all of that block's reads on the specified word. Neither condition requires the new word to belong to $P$. The second condition has three corners of a rectangle of transcripts. It can hold even when arbitrary pairs of observations cannot be combined safely.

For example, consider one edge and two blocks, one reading each endpoint. They always pass. If the selected words are $01,10$, both conditions hold. Combining the first reply of $10$ with the second of $01$ gives the forbidden $11$, but the anchor $00$ needed for this combination is absent. Adding $00$ to the family breaks condition 2 while preserving condition 1.

## Counting theorem

Use the graph, sample law, plentiful inputs, private pool size and charges of the [replication theorem](../replication/README.md#a-charge-on-addresses). If every plentiful independent word is selected by some record on which it fits, then the number of records is strictly greater than
$$
\left(2^{\lfloor n/D\rfloor}\right)^{b+1}.
$$
Here $b$ is the block count, $D$ is the same divisor as in the original proof and $n\ge D^2$. The full host hypotheses are in [PercentCornerCover](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PercentCornerCover.lean), theorem `corner_count`. More generally the [mass bound](../replication/README.md#how-much-of-the-distribution-can-fit) holds on any event covered in this way.

### Localizing the matching argument

Freeze the other blocks and the exterior. Write $E$ for the pairs of transcripts occurring on selected inputs of positive mass, and $(A,B)$ for one anchor. Restrict $E$ to
$$
E_x=\{(a,b)\in E:(a,B)\in E,\ (A,b)\in E\}.
$$
Restrict the weights to the corresponding words. The mass of partners of $x$ is unchanged. Each partner was already retained, and the two pairs witnessing partnership were retained as well because $(A,B)\in E$.

Any left transcript in $E_x$ and any right transcript in $E_x$ now have genuine witnesses $p,q$ for condition 2. That condition gives exactly the exchange property needed on edges avoiding the shared anchor sites. The [cleaning and orientation argument](../percent/README.md#paying-for-empty-edges) uses private anchor splits, so every tested edge qualifies. Apply this restriction **inside the partner estimate**. The cubic inequality still uses the original joint law and its price. No lower bound on the mass of $E_x$ is required.

The [skipped-center test](../percent/README.md#skipped-centers) also qualifies. Each arm is private to one anchor block, and both miss the center. For the edge census we can pin every block to the anchor's replies and use condition 1. This preserves all read sets at the anchor, so the charge is unchanged.

### Proof map

* [PercentCornerLaw](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PercentCornerLaw.lean) defines `Corners`. The earlier global assumption implies these conditions for every $P$.
* [PercentCornerPair](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PercentCornerPair.lean), [PercentCornerView](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PercentCornerView.lean) and [PercentCornerBound](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PercentCornerBound.lean) prove the partner identity, the exchange property after freezing and the bound on partner mass.
* [PercentPartners](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PercentPartners.lean), [PercentSavings](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PercentSavings.lean), [PercentMatch](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PercentMatch.lean), [PercentExperiment](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PercentExperiment.lean), [PercentDirect](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PercentDirect.lean) and [PercentPrice](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PercentPrice.lean) give the matching estimate. [PercentCenters](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PercentCenters.lean), [PercentStars](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PercentStars.lean) and [PercentStarPrice](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PercentStarPrice.lean) do the same for skipped centers.
* [PercentFiber](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PercentFiber.lean), [PercentCharge](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PercentCharge.lean), [PercentMass](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PercentMass.lean) and [PercentCover](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PercentCover.lean) assemble the cost and probability bounds. Their original statements follow by specialization.

The proof uses the same deterministic transcript model as the [one-percent argument](../percent/README.md#comparison). The change is in which exchanges have to be certified. The count concerns histories in that model. An unrestricted circuit can reuse bits to check every edge directly.

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.PercentCornerCover
lake env python3 -B ../../tools/witness-rigidity/replay.py PercentCornerCoverAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/corners/triples.py
~~~

[Declaration audit](../../../../PercentCornerCoverAudit.lean) · [Independent check](triples.py)

The control tests all 49,392 combinations of two depth-at-most-two three-bit readers without repeated probes on a path, and a nonempty family of inputs independent on one edge. Of 32,548 passing condition 1, exactly 31,208 pass both, while 28,108 permit all mixtures of individually represented transcripts. In 188 trials with a genuine corner the local test holds and the unrestricted mixture test fails. The control checks the partner mass identity with unequal input weights.

## Repairing additive promises

Let $v_i$ be the contribution of bit $i$ to an observation in a cancellative commutative monoid. The promise is the single equation
$$
\sum_{i:x_i=1} v_i=s.
$$
Write $F(T)$ for the set of attainable sums on $T$. Assume that whenever all blocks pass on a word satisfying the promise, the word is independent. There is no restriction outside the promise.

For each selected word choose a reserve $S$ of skipped sites. If $T$ is the set of **all** skipped sites on the word, it suffices to have $S\subseteq T$ and $F(S)=F(T)$. Group histories by their reserve. In each group add the observation of $S$ and its graph neighbors to every block, without changing any pass test. **The two local conditions now hold.** The added observations serve the count only.

### Why the correction is possible

Write $C=F(S)$. Call a site repairable if $v_i+C=C$. Every skipped site outside $S$ is repairable. In fact $v_i+C\subseteq F(T)=C$, and translation is injective on the finite set $C$. Thus every nonrepairable site outside the reserve is read on each selected word, possibly by different blocks on different words.

Compare sums by $a\sim b$ if $a+C=b+C$. This is an additive congruence with cancellation. Its meaning here is exact. If two outside sums are equivalent, every total attainable at the first is attainable at the second by changing only $S$. This works even if $C$ is neither a group nor a coset.

For a single history, any word following the enlarged blocks agrees on every nonrepairable site outside $S$. Its outside sum is equivalent to the original, so a change on $S$ yields a passing true word. The promise gives independence away from $S$. On edges touching $S$ both bits are fixed to the original true word, explaining the neighborhood observation. Merely pinning $S$ can fail. On one edge let the promise be odd parity and let both blocks read nothing and always pass. The first endpoint alone is a reserve. On the input $10$, pinning just that bit allows $11$.

### Three histories

Use $x,p,q,y$ as in condition 2. They agree on $S$ because each substituted history retains an unchanged enlarged block. Let $r$ follow $y$, with one exception. Keep $x_i$ where both anchor blocks queried $i$ and both replacement blocks omit it. Untouched blocks still agree. This exception cannot affect a tested endpoint.

At each nonrepairable site outside $S$,
$$
\{x_i,r_i\}_{\rm multiset}=\{p_i,q_i\}_{\rm multiset}.
$$
If an unchanged outside block probes it, all replies coincide. Otherwise $x,p,q$ must each see it in the chosen pair of blocks.

* If just one replacement reads it, the history for the other replacement necessarily sees it in its unchanged anchor block. This gives one copy of $x_i$ and one of the proposed reply.
* If both read it, their replies coincide. The anchor reads it at least once, so one history retains $x_i$.
* If both omit it, both histories must use their unchanged anchor blocks there. Both anchor blocks therefore read it and $r_i=x_i$.

On repairable sites all bit contributions are equivalent under $\sim$. Adding over the exterior of $S$ shows that the outside sums of $x,r$ together are equivalent to those of $p,q$. The three true words have identical outside sums by cancellation. Cancel one copy to see that $r$ admits a correction on $S$. The result follows the original blocks and hence is independent. It agrees with $y$ on both tested endpoints. This proves condition 2.

There are examples where the exception really changes the result. Take two blocks with separate flags. Each probes the first endpoint of an edge precisely when its own flag is zero. Both always pass, and the promise fixes the first endpoint to zero. At an anchor with both flags zero and second endpoint one, change one flag at a time. Both replacements now omit the first endpoint. Their mixture allows both endpoints to be one. The promised completion retains the original zero.

### Exact reserve parameter

The least uniform bound on the reserve size over arbitrary skipped sets is the maximum size of a sublist on which **every deletion changes the attainable set**. Every skipped set has an inclusion-minimal representative. Conversely, if a smaller sublist represents an irredundant list, deleting any omitted element retains the same attainable set by monotonicity. For $h$ parity bits the bound is at most $h$. For an observation taking at most $h+1$ values it is also at most $h$. In these statements a reserve only has to represent the final skipped set. The [promise compiler](../advice/README.md#read-once-only-on-the-promised-inputs) represents all cuts simultaneously.

### Verification

* [FiberCornerPeriods](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/FiberCornerPeriods.lean), [FiberCornerRepair](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/FiberCornerRepair.lean) and [FiberCornerBalance](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/FiberCornerBalance.lean) prove the congruence and correction lemmas.
* [FiberCornerObservation](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/FiberCornerObservation.lean) proves the pointwise identity. [FiberCornerSelected](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/FiberCornerSelected.lean), [FiberCornerBoundary](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/FiberCornerBoundary.lean) and [FiberCornerSplice](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/FiberCornerSplice.lean) prove `local_sound`.
* [FiberCornerSize](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/FiberCornerSize.lean) proves `short_iff`, `short_of_light` and `reserve`.

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.FiberCornerSize
lake env python3 -B ../../tools/witness-rigidity/replay.py FiberCornerSizeAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/corners/repair.py
~~~

[Declaration audit](../../../../FiberCornerSizeAudit.lean) · [Independent check](repair.py)

The control exhausts the allowed local bit patterns when all three histories must read the site, and when they need not. It combines these on three sites outside a reserve, testing seven tables modulo 2, 3, 4 and 6. Among 881,960 cases, 329,528 require changing the reserve after the prescribed outside replies are fixed. In 104,684 the shared-site exception changes the sum. The two boundary examples are checked separately.

## Retesting with free parity observations

For every sufficiently large even $n$ there is a simple bipartite graph on $n$ vertices of maximum degree 100 with the following property. Fix the positive constant $D$ from [FiberCornerHosts](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/FiberCornerHosts.lean), put
$$
h=\left\lfloor n/(4\,000\,000+128D^2)\right\rfloor,
$$
and allow up to $2^h$ deterministic programs. Each program can have **its own system of $h$ parity equations** on the input. Its cell consists of the words satisfying these equations. Cells may overlap.

* Every independent set must have some program whose cell contains it and whose accepting run retests at most $\lfloor n/95\rfloor$ distinct sites. A retested site can be probed arbitrarily often.
* Every acceptance within the accepting program's cell must be independent. No restriction is imposed on rejections, nontermination, or behavior outside that cell.

Then **some program has more than $2^{\lfloor n/D\rfloor}$ states**. In particular a preliminary adaptive decision tree of depth $h$ with parity queries can select the program at no charge. More generally, each record can test its own additive promise as above provided every sublist admits a reserve of size at most $h$.

### Finite inequality

Assume a rich host with $b\ge 2$ windows, $n<bk$ and $n\ge L^2$, where $L$ is `PercentRead.divisor` at $b$ and the number of edge colors. Let $q_j$ be the number of states of program $j$. For any reserve bound $h$ and retest bound $r$ with
$7\,500\,400(r+101h)\le 79\,200n$, `Solves.count` gives
$$
\left(2^{\lfloor n/L\rfloor}\right)^{b+1} <
\left(\sum_{i=0}^h {n\choose i}\right)\sum_j q_j^{b+1}.
$$

Cut a successful run at first visits as in the [replication bound](../replication/README.md). Store the program, its $b+1$ boundary states and a single reserve for the skipped positions. The local conditions apply to enlarged windows. Adding observations can only shrink private pools, and at most $101h$ new sites can become shared because each reserve vertex has at most 100 neighbors. This proves the inequality by the record count. Set $D=2L$. The displayed choice of $h$ makes the charge fit even at $r=\lfloor n/95\rfloor$ and absorbs both the choice of program and reserve in a factor of $2^{\lfloor n/D\rfloor}$.

[Jukna, Theorem 16.28](https://web.vu.lt/mif/s.jukna/boolean/bool-V7.pdf#page=473) uses a parity condition in the function being computed to prove a bounded replication lower bound. Here the equations are freely chosen observations. In the [linear query model of Gryaznov, Pudlák and Talebanfard](https://arxiv.org/abs/2201.10997) linear independence of queries plays a central role. Here the individual probes may depend linearly on those observations. As in the semantic restriction studied by [Xiao and Huang](https://arxiv.org/abs/2612.38952) for a different function, one efficient witness of acceptance suffices. Here the choice between programs is external, and each program is deterministic. The graph test itself has a linear size unrestricted circuit.

### Verification

* [FiberCornerCharge](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/FiberCornerCharge.lean) proves the enlarged windows fit. [FiberCornerCount](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/FiberCornerCount.lean) proves the finite inequality.
* [FiberCornerRate](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/FiberCornerRate.lean) proves `Solves.large`. [FiberCornerHosts](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/FiberCornerHosts.lean) gives `all_large` and `Resistant.bits`.

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.FiberCornerHosts
lake env python3 -B ../../tools/witness-rigidity/replay.py FiberCornerHostsAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/corners/windows.py
~~~

[Declaration audit](../../../../FiberCornerHostsAudit.lean) · [Independent check](windows.py)

The control exhausts $75^3=421\,875$ programs with three query states and two terminals on a three-vertex path, including cycles. It tests all 14 nonconstant parity cells. Of 1,060,559 program and cell pairs having a nonempty, sound acceptance set inside the cell, 543,099 accept a forbidden word outside the cell, 672,664 loop on some word in the cell and 154,556 retest on some selected word. Grouping by boundary states and reserve gives 37,325,280 mixed completions for triples of distinct words. In 480, both substituted blocks change a reply.
