# Trading temporary error for simultaneous edits

In the [three-reading revision problem](../path-repair), let $n\ge2$ and let $k\ge1$ replicate both lists. A history starts at the retention of all shared entries and ends at the unique optimum. It obeys the inventories and keeps the first two readings exactly matched after every step. Let $r$ be the allowed peak error of the third reading, in count units. The error is half the sum of absolute label-count differences.

## The full threshold

For a nonnegative integer $r$ write $a=\lceil n/2\rceil$. A finite history with at most $B$ single-occurrence additions or deletions per step exists **if and only if**

$$
B\ge
\begin{cases}
6(2^{n+1}-1) & r=0,\\
6\cdot 2^{1+\max(0,n-2r)} & 1\le r\le a,\\
6 & r>a.
\end{cases}
$$

The threshold holds for every $k$. Each batch attaining it can also respect an error of at most one on **every individual label** at every stage. There is no cap on the number of steps in this theorem.

For 120 states the required batch sizes are

| Allowed error | Minimum batch |
| ---: | ---: |
| 0 | 6,291,450 |
| 1 | 1,572,864 |
| 2 | 393,216 |
| 3 | 98,304 |
| 4 | 24,576 |
| 5 | 6,144 |
| 6 | 1,536 |
| 7 | 384 |
| 8 | 96 |
| 9 | 24 |
| 10 | 12 |
| 11 or more | 6 |

The geometric decrease is exact in the interior. Two boundary effects are visible. The exact case has a subtraction of six, and at odd $n$ the last two transitions each halve the threshold.

## Lower bound

Use the signed layer counts $x_0,\ldots,x_n$ from the [clock representation](../path-repair). Each unit of $\ell_1$ movement costs at least six edits. Let $F_i(x)$ be the sum of $|x_{j+1}-2x_j|$ over $j<i$.

Suppose $n=2r+d$ with $r\ge1$. Put $A=(4^r-1)/3$. Both consecutive values $A,A+1$ at layer $2r$ consume the entire error budget in that prefix. More generally

$$
r \le F_{2r}(x)+\operatorname{dist}(x_{2r},[A,A+1]).
$$

The proof groups the links in pairs. Replacing $A$ by $4A+1$ and adding two links pays for one more unit of this inequality.

Every history must cross from some $x$ with $x_{2r}\le A$ to some $y$ with $y_{2r}\ge A+1$. The prefix distance is at least two. A single tick at the boundary would have to change the last drift by one while the two prefix costs were both $r$, which is impossible.

At each finer layer $i=2r+j$ the separation satisfies

$$
y_i-x_i\ge 2^j+(r-F_i(x))+(r-F_i(y)).
$$

Indeed, the two unused budgets cover any subsequent shortfall from doubling. Summing the separations beyond the prefix gives a total movement of at least $2+2+4+\cdots+2^d=2^{d+1}$, with just the initial two when $d=0$. Reversals before or after this crossing cannot help.

## Attainment

With one error unit, start at all zero and first set the last clock to one. Then bring successively earlier clocks to one while doubling exactly on their entire suffix. Stop before changing clock zero. The first clock now ticks alone. Finish by reflecting the first half around the midpoint and reversing its order. The largest batch moves $2^{n-1}$ clock units.

To add two coarser layers and one unit of error, use the four successive translated quarters from the [unit-step schedule](../path-repair). At each middle quarter's first-clock tick, move its new neighbor in the **same batch**. This uses at most two units of movement. The new coarsest tick remains isolated, so the construction iterates without increasing the largest batch once it is at least two. Translation and concatenation give every replication factor.

The exceptional odd boundary $n=2r-1$ starts the construction with one link and a batch allowance of two. The unit-step obstruction rules out one. For $r>a$ the earlier unit-step theorem applies. For $r=0$ the histories coincide with the [exact histories](../diagonal-repair).

## Checks

The [independent check](checks.py) tests both sides of 63 thresholds by bidirectional movement in the integer box. It also checks 71 explicit monotone schedules through 17 layers. These are counts of edits in a specified representation. The theorem neither bounds program running time nor determines the shortest schedule for every larger batch.

See the [Lean audit](../../BatchRepairAudit.lean) and [BatchRepair modules](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity). Main results are `interval`, `spread`, `jump`, `grow`, `sweep`, `positive_upper` and `threshold_iff`. From the Lean project run

```sh
lake build Mettapedia.Combinatorics.WitnessRigidity.BatchRepairThreshold
lake env python3 -B ../../tools/witness-rigidity/replay.py BatchRepairAudit
python3 -B ../../tools/witness-rigidity/compatible/batch-repair/checks.py
```
