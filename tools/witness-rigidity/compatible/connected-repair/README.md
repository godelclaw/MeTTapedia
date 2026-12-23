# Recovering from an arbitrary legal state

A path from the given start to the optimum tells us little about recovery from an arbitrary checkpoint. In the [three-reading example](../path-repair) these have different sharp thresholds.

Take $n+1$ layers, $n\ge2$, and replicate both inventories $k\ge1$ times. A legal pair of retained lists agrees on the first two readings and has total third-reading error $E\le r$. The error is half the sum of absolute label-count differences. Each revision may make at most $B$ insertions or deletions within the inventories, counted across both lists. A checkpoint may use any legal sublists.

## Exactly when recovery is possible

For $B<12$, **every legal pair can reach every other legal pair** if and only if

$$
6\le B \quad\text{and}\quad
\max\left(\lceil n/2\rceil+1, n-1\right)\le r.
$$

This is equivalent to being able to reach the specified optimum from every legal checkpoint, since edits are reversible. The sufficiency also holds for larger $B$. For larger batches the [endpoint threshold](../batch-repair) still applies, but this theorem does not determine the sharp recovery threshold there.

| For 120 states and six edits per step | Least allowed peak error |
| --- | ---: |
| Answer each final-layer request independently | 10 |
| Travel from the pointwise minimum to the optimum | 11 |
| Recover from every currently legal state | 18 |

At the middle threshold the state graph has **at least 12,376 connected components**. The first two thresholds are [proved separately](../path-repair). The third quantifies over all states legal under the stated error budget. As $r$ changes, the set of admissible checkpoints changes too.

## A local obstruction

Write $x_i$ for the signed count on layer $i$ and $e_i=x_{i+1}-2x_i$. Then $E=\sum_i|e_i|$. Each change by one in a single clock costs at least six edits. Below twelve, only one clock can change, by at most one.

On unrestricted integer clock vectors of length $n+1$, a legal state admits no nonconstant single-clock move precisely when

* $E=r$,
* the first and last drifts are zero,
* all drifts have magnitude at most one,
* consecutive nonzero entries at adjacent positions have the same sign.

Indeed, slack permits a last-clock change. A nonzero end drift permits a boundary adjustment. A drift of magnitude at least two can be reduced at a cost of at most one upstream. Opposite signs on adjacent links permit a change that flips one and cancels the other. In the remaining cases the local sum of absolute drifts increases under every unit change.

For any $r\le n-2$, take $x_0=0$ and choose $r$ of the $n-2$ internal drifts to be one, setting all others to zero. The resulting vectors lie inside the inventory box. Their canonical realizations belong to at least $\binom{n-2}{r}$ different components. An isolated clock vector may still have many raw lists connected by changes that preserve every signed count. The proof uses separation of components, without assuming isolation of the raw lists.

## Why the higher threshold suffices

1. **Reduce large drifts.** Whenever a drift has magnitude at least two, tick its coarser clock toward its finer neighbor. Total error strictly decreases. When the first two remaining drifts both have magnitude one, choose the sign on the first by adjusting clock zero, then move clock one. The first two links together now cost at most one.
2. **Straighten the suffix.** Keep the first two clocks and clock two fixed. Align the finer clocks to the exact doubling sequence from clock two. Inductively, when a penultimate clock moves from $a$ to $b$ with $|a-b|\le1$, let the last clock visit $a+b$ between $2a$ and $2b$. Every link in this suffix stays within one, costing at most $n-2$ in total.
3. **Join a known history.** The aligned suffix and two leading links now lie at an endpoint, a quarter point or a midpoint of a translated or reflected [optimal unit schedule](../path-repair). Moving to an exact line costs at most $\lceil n/2\rceil+1$ in peak error. All exact lines are connected by repetition.
4. **Respect the inventories.** Clamping each clock to $[0,k2^i]$ contracts every individual drift and never increases a step size. This transfers the signed argument to the box.
5. **Account for noncanonical lists.** If the bottom coefficient is negative, raise it by adding six occurrences, three on each side. This preserves legality until the coefficient reaches zero. The remaining slack to the canonical realization consists of common additions, each costing two. Thus every raw state reaches its canonical representative by permitted edits. Reversing such a preparation path allows arbitrary target lists.

The last step is important. A map that contracts distances and preserves canonical endpoints alone would only prove results for those endpoints.

## Checks and scope

The [independent check](checks.py) enumerates 990 raw pairs on three layers and checks connectivity at edit budgets five, six and eleven. It explores 179,074 vertices across the tested box graphs and checks the isolation criterion against all single-clock moves on 97,650 signed drift patterns. This is a connectivity statement. It does not bound the time to find the shortest path or the size of an implementation.

The [Lean audit](../../ConnectedRepairAudit.lean) covers the [ConnectedRepair modules](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity). Main results are `isolated`, `connect`, `universal_iff`, `prepare`, `local_iff`, `many` and `gap`. From the Lean project run

```sh
lake build Mettapedia.Combinatorics.WitnessRigidity.ConnectedRepairComponents
lake env python3 -B ../../tools/witness-rigidity/replay.py ConnectedRepairAudit
python3 -B ../../tools/witness-rigidity/compatible/connected-repair/checks.py
```
