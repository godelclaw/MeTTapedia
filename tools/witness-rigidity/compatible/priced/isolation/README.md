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
