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
