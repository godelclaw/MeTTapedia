# Choosing compatible answers along a history

In the [three-reading example](../diagonal-repair), getting from the pointwise minimum to the largest agreement while preserving all three readings requires an exponentially large simultaneous edit. What changes if we allow a temporary error in just the third reading?

Use the same two lists with $n+1$ layers, replicated $k\ge1$ times. Keep the first two readings exactly matched after every edit. At each stage count the error of a third-reading label by the absolute difference in its two retained counts. Let $E$ be half the **sum** of these errors. The two retained lengths agree, so $E$ is also the total excess on the positive labels. Costs and errors count occurrences, including repeated copies.

## Exact answers

For $n\ge2$ write $r=\lceil n/2\rceil$. At the last layer prescribe a count $c$ of retained copies at one fixed side-zero state of the first list. Every integer between zero and $k2^n$ is allowed. At that state the second list has zero inventory.

* **Separate requests.** Each $c$ admits a pair with $E\le r$. Some $c$ requires $E\ge r$.
* **A single history.** To travel between the prescribed endpoints with at most eleven edits per step, some stage must reach $E\ge r+1$. Every history needs at least $k(2^{n+1}-1)$ steps under this edit limit.
* **Simultaneous attainment.** There is such a history with exactly **six** edits per step, exactly $k(2^{n+1}-1)$ steps and peak error $r+1$. Every individual label error stays at most one. Even without any bound on $E$, a history with fewer than six edits per step is impossible.

Thus the least error that allows a response to each request can fail to support any sequence between the endpoints. The lower bounds allow backtracking, arbitrary temporary deletions within the inventories, and arbitrary errors on individual labels.

On 120 states with one copy of each list, the exact-agreement jump is 6,291,450 entries. The relaxed schedule performs precisely that many individual edits spread across 1,048,575 steps, with peak $E=11$. Separate requests cost at most ten units of error. This measures how much must change at once and how many allowed steps are needed. It gives no lower bound for computing a compressed description of the final answer.

## A reduction preserving histories

The first two readings force the signed count differences at layer $i$ to be three copies of $x_i$ and three of $-x_i$. The third reading has two opposite errors per link. Consequently

$$
E(x)=\sum_{i=0}^{n-1}|x_{i+1}-2x_i|,\qquad
\text{edits}(u,v)\ge 6\sum_{i=0}^n |x_i(u)-x_i(v)|.
$$

Conversely every integer vector in $0\le x_i\le k2^i$ has a canonical realization. Above layer zero keep $x_i$ copies at each state on the respective side. At layer zero keep $k$ on the respective side and $k-x_0$ on the opposite side. The edit inequality is an equality between **any** two such realizations.

An arbitrary feasible pair may have a negative bottom coefficient. Take the positive part of every coefficient and realize the result canonically. This retraction fixes both endpoints, retains at least as many copies at every state of both lists, decreases or preserves every absolute label discrepancy and contracts every pairwise edit cost. It can therefore be applied to entire histories. No extra step to change a prescribed noncanonical endpoint is included.

## Why the extra unit is necessary

For separate requests, round the prescribed last count backwards two links at a time. At each pair a multiple of four is within two of the request. Distance two can be absorbed as one earlier tick. This costs at most one per pair. For the alternating target $A_0=0$, $A_1=1$, $A_{j+2}=4A_j+1$, induction gives

$$
r\le E(x)+|x_n-A_n|.
$$

With fewer than twelve edits a step can change at most one clock by one tick. At the target slice $x_n=A_n$ the budget $r$ must be saturated. Entering from below forces positive last drift $x_n-2x_{n-1}$, and leaving above requires negative drift. Changing the penultimate clock by one changes the parity of the sum of absolute drifts, which is impossible on that slice under the budget. This gives a cut even when the path returns to earlier requests.

For attainment, the clock schedule grows by two coarser clocks at a time. Repeat the old schedule in four successive quarters, translating the suffix by multiples of its final vector. Tick the second clock immediately before the old first tick in quarter two and immediately after it in quarter three. Tick the coarsest clock at the midpoint. The induction protects the old first tick by keeping its endpoint costs at most one. This makes the transient overlap of two new label discrepancies affordable. Repetition handles every replication factor.

## Context and checks

This question belongs to [optimization versions of reconfiguration](https://arxiv.org/abs/2212.04207). The static calculation is related to [redundant signed-digit representations](https://es.cs.rptu.de/publications/datarsg/ScWi14.pdf#page=2). The key extra constraint here is the price of changing the representation between requests. The argument concerns these specific operations on two sublists.

The [independent check](checks.py) enumerates 198 and 990 raw pairs obeying the first two readings, checks all mutual edit distances and the retraction, computes static optima and tests bidirectional reachability through ten layers, and runs the explicit schedule up to 120 states.

See the [Lean audit](../../PathRepairAudit.lean) and [PathRepair modules](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity). Theorems include `isometry`, `normalization`, `static_iff`, `crossing`, `schedule`, `Revision.peak`, `Revision.minimum_time`, `achieve`, `dynamic_iff` and `separation`. From the Lean project run

```sh
lake build Mettapedia.Combinatorics.WitnessRigidity.PathRepairRevision
lake env python3 -B ../../tools/witness-rigidity/replay.py PathRepairAudit
python3 -B ../../tools/witness-rigidity/compatible/path-repair/checks.py
```
