# Which input representations preserve a reread bound?

A machine probes physical addresses. Some contain constants. Others contain a source bit or its negation. A change of representation may create several addresses for the same source bit. Count a reread whenever an address occurs again on the same run.

## An exact conservation law

Let $h$ be a list of physical probes, $T(h)$ the corresponding list of source probes after erasing constants and $F(h)$ the subsequence of probes to fixed addresses, retaining their physical names. Write $r$ for length minus the number of distinct addresses. For a finite set $U$ write $d(U)$ for the number of distinct varying addresses in $U$ minus the number of source addresses they name. Then

$$
r(T(h))+r(F(h))=r(h)+d(\\operatorname{supp}h).
$$

Indeed the two lists on the left split the length of $h$. Their supports together lose exactly the copies counted by $d$. For histories contained in $U$, the best uniform bound on the increase is $d(U)$. One pass through $U$ attains it. Thus **different varying addresses must refer to different source bits** precisely when the representation preserves the reread bound for all histories. This is a characterization of the projection of histories. A machine might have another implementation with shorter histories.

There is also an exact chain rule. If $q$ projects physical addresses to intermediate ones and $p$ projects those to source addresses, first charge $q$ on the addresses that survive both maps. Add the cost of $p$ on the intermediate support. Charging $q$ on all addresses can overcount. For example, two copies of a bit that is subsequently fixed cause no source reread.

## Transfer to machines with shared states

For each state, follow fixed queries until reaching a terminal, a varying query or a cycle. Inspecting at most the number of states suffices. A fixed cycle becomes a rejecting terminal with no original output. At a varying query the new transition reads the source bit and compensates for its sign. The state type and initial state stay unchanged.

A translated terminal reports an original state $z$ with history $u$ exactly when the original computation halts at $z$ with some history $h$ and $T(h)=u$. The iff excludes the rejecting terminals introduced for divergence. This gives the full set of possible acceptance budgets even in the presence of merging, skipping and loops.

Suppose $A(x)$ is the set of permitted answers on the encoding of $x$. A fixed Boolean label on answers decides a predicate $P$ for every allowed answer iff $A(x)$ and $A(y)$ are disjoint whenever $P(x)$ and $P(y)$ differ. Coverage is a separate condition. For a selector that always halts correctly on the encoding, take $P$ to be independence in a [hard host graph](../circuits/splice/README.md). If its reread bound plus the copy charge is at most $\\lfloor n/10000\\rfloor$, the selector needs at least $2^{\\lfloor n/D\\rfloor}$ states. Here $n$ counts vertices, $D$ is the constant in `SkipHosts.all_large`, and the decoder can be built into the output labels. The sharper history theorem only needs termination and the budget on independent inputs, together with correctness whenever a computation halts.

The [syntactic read-$k$ model](https://www.cs.toronto.edu/~bor/Papers/lower-bounds-read-k-times-branching.pdf) limits each variable on a path. Here we count the total excess on actual runs. One address can consume the whole allowance. The graph predicate has linear-size Boolean circuits. The state bound by itself has no implication for unrestricted circuits or P versus NP.

## Proof map

| Source | Results |
| --- | --- |
| [ProbeProjection](../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ProbeProjection.lean) | Signed substitutions, composition and `conservation` |
| [ProbeProjectionLoss](../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ProbeProjectionLoss.lean) | `duplicates_comp`, `optimal`, `safe` |
| [ProbeHalt](../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ProbeHalt.lean) | Unique histories, stationary padding and `within_iff` |
| [ProbeSilent](../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ProbeSilent.lean) | First exit and finite cutoff |
| [ProbePullback](../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ProbePullback.lean) | Same-state simulation and forward direction |
| [ProbeRestore](../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ProbeRestore.lean) | `reports_iff` and `cost_iff` |
| [ProbeDecision](../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ProbeDecision.lean) | Relational selection, `decodes_iff` and relabeling |
| [ProbeTransfer](../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ProbeTransfer.lean) | `hard_histories`, `hard_selector`, `hard_separate` |

## Reproduction

From `lean/mettapedia` with the pinned dependencies available, run

```sh
lake build Mettapedia.Combinatorics.WitnessRigidity.ProbeTransfer
lake env python3 -B ../../tools/witness-rigidity/replay.py ProbeProjectionAudit
cd ../../tools/witness-rigidity/compatible/priced/isolation
python3 -B probes.py
```

The independent control checks 164,592 compositions with histories up to length six and 2,986,848 runs on all machines with one to three states, two physical addresses and two source bits. It distinguishes 289,440 terminal computations, 781,120 runs ending in a fixed cycle and 1,916,288 runs with a cycle containing a source query. Terminal identity is checked before any Boolean labeling.

For a combined declaration audit from `lean/mettapedia`, run

```sh
audit=../../tools/witness-rigidity/compatible/priced/isolation/audit.py
lake build $(python3 -B "$audit" --targets)
lake env python3 -B "$audit"
```

## Simultaneous affine coverage after a deletion

Let $Y$ be a Boolean cube of dimension $N$. Fix any $K$ subsets $S_j$ of $Y$, possibly empty, and a finite abelian group of $q\ge2$ labels. There is one map

$$
g(y)=b+\sum_{i:y_i=1}a_i
$$

such that **all but at most $Kq(q-1)$ points** $d$ satisfy the following condition simultaneously for this map.

$$
\forall j,\quad d\in S_j\ \Longrightarrow\ g(S_j\setminus\{d\})=\text{the whole group}.
$$

In particular $Kq(q-1)<2^N$ suffices for a joint choice of $g,d$. The subsets precede the choice. The test only concerns subsets containing $d$. It does not impose surjectivity on arbitrary small subsets. For binary labels the threshold is sharp, even allowing all functions as maps. At $2^N=2K$, partition the cube into pairs. Deleting any point leaves a singleton in its pair.

### Proof

Take coefficients uniformly and independently, including the offset. Evaluation at one point or at two distinct points is a surjective homomorphism in the coefficients. To prescribe two outputs use just the offset and one coordinate on which the points differ. Translation identifies the fibers, including over groups of composite order.

Fix a label and a set of $m$ remaining points. For the number $X$ of hits, put $t=q-1$ and $a=m+t$. Then $qE X=m$ and $q^2E X^2\le ma$, using only pairwise upper bounds for the same label. The inequality

$$
a^2[ X=0 ]+2aqX\le a^2+q^2 X^2
$$

gives $a\Pr[X=0]\le t$. Apply this separately to the $s$ deletions from a nonempty set of size $s$. Since $a=s-1+t\ge s$, their total failure probability for this label is at most $t$. Sum over the requests and average over the maps. The same proof allows any prescribed subset of candidate deletions, with the same absolute loss bound, and any collection of $J$ individual set-label requests, with loss at most $Jt$.

[Alon, Dietzfelbinger, Miltersen, Petrank and Tardos](https://theory.stanford.edu/~trevisan/cs174/linearhash.pdf) study coverage of a fixed set under random linear maps. The point here is counting deletions across a precommitted family. The second-moment technique is classical. A good threshold for coverage of one set with constant probability need not give the needed sum over deletions.

### Formal dependencies and checks

[LabelMoments](../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/LabelMoments.lean) gives the two integer moment bounds.
[LabelDeletion](../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/LabelDeletion.lean) sums the miss estimate over a set.
[LabelRequests](../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/LabelRequests.lean) averages over a family of requests.
[LabelAffine](../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/LabelAffine.lean) supplies the regularity assumptions.
[LabelReserve](../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/LabelReserve.lean) gives the joint choice and
[LabelSharp](../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/LabelSharp.lean) the binary boundary.

From the Lean project run

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.LabelSharp
lake env python3 -B ../../tools/witness-rigidity/replay.py LabelCoverAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/labels.py
~~~

The independent control enumerates all subsets of the eight-point cube, every coefficient tuple and every target label for the cyclic groups of order two, three and four and the Klein four group. This gives 594,688 set-map-label tests. Over the 32,896 unordered pairs of binary filters with repetition, the largest minimum number of failed deletions is four. Keeping only uniform single-point marginals permits random constant maps, which fail on the full cube.
