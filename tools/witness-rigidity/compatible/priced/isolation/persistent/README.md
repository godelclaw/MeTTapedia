# Distinct probes under persistent errors

A corrupted site gives the same answer on every revisit. An adaptive procedure may use the answers to decide which sites to read. A fixed observation must choose all its sites in advance. We count different sites accessed. This is a separate robustness condition from the [witness-selection problem](../README.md).

## A bound on the total load of a set-pair system

Let $(A_i,C_i)$ be a finite list of pairs of finite sets. Suppose $A_i\cap C_i=\varnothing$ and $A_j\cap C_i\ne\varnothing$ for every $j\ne i$. Put $m_i=|A_i|+|C_i|$. The classical [Bollobás set pairs inequality](https://www.math.ucdavis.edu/~deloera/MISC/LA-BIBLIO/trunk/Bollobas/Bollobas.pdf#page=21) gives
$$
\sum_i \frac{1}{\binom{m_i}{|A_i|}}\le 1.
$$
In a uniform random ordering of the sites, the event that the whole of $A_i$ precedes $C_i$ has the indicated probability. The two cross-intersections for $i,j$ make these events disjoint. The formal proof builds the averaging operator by choosing the first remaining site recursively. It handles empty sides and does not require the ambient type to be finite.

For common $|A_i|=t$, suppose the remaining budget $D-m_i$ must pay a nonnegative integer load $u_i$. Then
$$
\sum_i u_i\le H_t(D),\qquad H_t(D)=\max_{0\le m\le D}\binom mt(D-m).
$$
Indeed, $\binom{m_i}t u_i\le H_t(D)$. This bound is attained by taking all $t$-sets of an optimizing $m$-set with their relative complements, each with load $D-m$. An integer optimizer is $\lfloor t(D+1)/(t+1)\rfloor$, by comparing consecutive terms. In particular $H_1(D)=\lfloor D^2/4\rfloor$.

### Missing intersections

Now assume only that the $A_i$ are **distinct** $t$-sets and $C_i$ is disjoint from $A_i$. Say row $i$ misses $j$ if $j\ne i$ and $A_j\cap C_i=\varnothing$. For every integer $k\ge0$, there are two subfamilies $G,W$ of this $N$-row system such that

* $(k+1)|G|+|W|\le N$,
* every row outside $W$ is missed by some row in $G$,
* the sum of loads in $W$ is at most $H_t(D+k)$.

Repeatedly select a row missing more than $k$ of the other remaining rows. Put the row in $G$ and discard all rows it misses. The selected row itself stays, so $G$ and the final remainder $W$ may overlap. On $W$ enlarge each $C_i$ by one element of $A_j\setminus A_i$ per missed row $j$. Such an element exists by distinctness and equal size. The enlarged pairs satisfy Bollobás with at most $k$ additional sites per row. The load bound follows. This argument grew from joint work with GödelClaw on accounting for sites probed after the last positive answer.

### Verification

* [PersistentProbePrice](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PersistentProbePrice.lean), [PersistentProbeAverage](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PersistentProbeAverage.lean) and [PersistentProbeOrder](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PersistentProbeOrder.lean) give `total_reduced`, `average_mix` and `uniform`.
* [PersistentProbePairs](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PersistentProbePairs.lean), [PersistentProbeGain](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PersistentProbeGain.lean) and [PersistentProbePeak](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PersistentProbePeak.lean) give `Pairs.bollobas`, `Pairs.capacity`, `gain_le`, `peak_one` and `Pairs.peak`.
* [PersistentProbeRepair](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PersistentProbeRepair.lean) and [PersistentProbePrune](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PersistentProbePrune.lean) prove `repair_row`, `repaired_peak`, `prune` and `decompose`.

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.PersistentProbePrune
lake env python3 -B ../../tools/witness-rigidity/replay.py PersistentProbePruneAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/persistent/pairs.py
~~~

[Declaration audit](../../../../PersistentProbePruneAudit.lean) · [Independent check](pairs.py)

The test exhausts all set-pair systems on up to four sites satisfying both cross conditions. Among 823 systems on four sites, 48 have total price one. With two marked sites per row and budget four, 11,785 of 15,625 systems allowing misses exceed the load bound if the cross condition is simply dropped. All pass after pruning and enlargement. Integer optima are checked through budget 100.

## Adaptive and fixed observations

Let $\mathcal H$ be a finite family of finite sets of sites, called edges. A clean input is either all zero or contains an entire edge among its ones. The observed word may disagree with the clean input at up to $t$ sites, with the same observation on every revisit. Thus the low observations are $|A|\le t$ and the high observations satisfy $|E\setminus A|\le t$ for at least one edge $E$. Correctness is impossible when an edge has fewer than $2t+1$ sites.

A fixed pool $R$ distinguishes the two sides **iff** it meets each edge in at least $2t+1$ sites. For an adaptive decision tree, a rejecting path is safe **iff** it has observed at least $t+1$ distinct zeros in each edge. Otherwise fill all unqueried sites of an insufficiently observed edge with ones. This produces a high word on the same path.

Assume that only low observations are required to have at most $D$ distinct queries. The tree may use arbitrary finite depth, including repeated queries. Set
$$
B_t(D)=\sum_{j=1}^t\binom Dj.
$$
All sites queried on low paths are contained in a pool of size at most $B_{t+1}(D)$, which therefore suffices as a fixed observation. More generally on inputs with at most $k$ new positives, the union over **just those paths** of cost at most $D$ has size at most $B_{k+1}(D)$. A fixed collection of previously observed sites may be excluded from this cost and union. At a previously seen site there is just one possible next step. At a new site, freeze it and give the two children budgets $(D-1,k)$ and $(D-1,k-1)$, yielding Pascal's recurrence.

Among words with exactly $t$ positives containing a prescribed $b$-set, at most $\binom{D-b}{t-b}$ can have all their positive sites actually read on paths of cost at most $D$ ($b\le t$). Freeze those $b$ sites positive at the start. Every counted word spends $b$ sites there. Apply the same induction to count its remaining positives. No other path needs to meet the cost bound.

### A smaller pool and its deficient edges

Take a core $R$ of at most $B_t(D)$ sites containing all paths with fewer than $t$ positives. Each edge has at least $2t$ sites in $R$. Otherwise mark up to $t-1$ of its core sites positive and there cannot be $t+1$ observed zeros on that path. An edge with exactly $2t$ sites in $R$ is deficient by one. Its $t$-subsets within $R$, taken over all such edges, form the shadow.

* Every shadow member $A$ is fully observed on input $A$. If a positive were missed, erase the missed positives. The path is unchanged, hence confined to $R$, where its edge has only $t$ possible zeros. Thus the shadow has at most $\binom Dt$ members, with the local degree bounds above.
* Let $C_A,V_A$ be the observed zeros inside and outside $R$. Then $t+|C_A|+|V_A|\le D$. Whenever a deficient edge has a core $t$-set $B$ disjoint from $C_A$, the edge meets $V_A$, since at most $t$ of the observed zeros in it can lie inside $R$. The same action $V_A$ may complete several edges at once.

### Verification of the path bounds

* [PersistentProbePromise](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PersistentProbePromise.lean) and [PersistentProbeDecision](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PersistentProbeDecision.lean) give `positive_iff`, `fixed_iff`, `replay`, `Correct.hits` and `low_criterion`.
* [PersistentProbeWindow](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PersistentProbeWindow.lean), [PersistentProbeSupport](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PersistentProbeSupport.lean) and [PersistentProbeCore](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PersistentProbeCore.lean) give `inventory`, `Adaptive.fixed`, `Core.hits` and `Core.reached`.
* [PersistentProbeShadow](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PersistentProbeShadow.lean) and [PersistentProbeAction](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PersistentProbeAction.lean) give `local_count`, `Core.codegree`, `Core.budget`, `hits_outside` and `Core.extend`.

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.PersistentProbeAction
lake env python3 -B ../../tools/witness-rigidity/replay.py PersistentProbeActionAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/persistent/histories.py
~~~

[Declaration audit](../../../../PersistentProbeActionAudit.lean) · [Independent check](histories.py)

The control exhausts the 40,805 trees of probe depth at most three on four sites, ignoring output labels. This gives 2,019 different path tables, including repeats and early stops. It compares transcript collisions with actual Hamming neighborhoods for every single edge and every fixed pool. It also checks 1,564 deficient incidences at radius two on 180 seeded trees and all seven nonempty tails on a three-site extension for radii one through three.
