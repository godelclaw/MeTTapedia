# How much memory does a winning observer need?

In the [countdown](../contingent) a controller sees a report after each action. It wins once all possible runs reach the visible goal. With four hidden states giving the same unfinished report, the fastest play needs 15 actions. A timer that cycles through eight phases can produce those actions with no further memory. **Giving it a period of nine makes it slower.** At twelve phases the optimum is back to 15.

| Clock period | Memory states per phase | Fastest successful time |
|---:|---:|---:|
| 1 | 7 | Impossible |
| 1 | 8 | 15 |
| 3 | 3 | 16 |
| 3 | 4 | 15 |
| 8 | 1 | 15 |
| 9 | 1 | 16 |
| 10 | 1 | 17 |
| 11 | 1 | 18 |
| 12 | 1 | 15 |

The period is exact. A nine-phase clock advances modulo nine, so it cannot simulate the eight-phase clock for free. A freely programmable counter of capacity nine would be a different resource.

## No external clock

An unfinished state is a bit position. On action $a$ a bit above $a$ stays, one below $a$ may stay or activate $a$, and $a$ itself may give way to any lower bit or to the goal. The population records the unfinished possibilities. The next report restricts that population.

A [controller](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/Controller.lean) reads the initial report into memory, issues an action from memory, and updates memory from the current memory and the next report. The initial report has a fixed start state. The goal ends the play for free. The observer has no separate access to the last report, history length or deadline.

For **every partition** of the unfinished positions into nonempty cells of sizes $m_i$, the [exact minimum number of memory states](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ControllerOptimal.lean) for eventual success is

$$\sum_i 2^{m_i-1}.$$

One controller of this size also attains the optimal deadline from every nonempty population inside a cell when initialized for that population. Its worst time over full cells is $\sum_i(2^{m_i}-1)$.

* **Upper bound.** Always add the maximum bit of the current cell when encoding a nonempty population. Its least active bit remains unchanged. When the added bit was absent, it can only stay during that action. The next report drops it or the next encoding adds it anyway. Thus [one distinction per cell can be forgotten](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ControllerCode.lean) without changing the action or any live update.
* **Lower bound.** Feed one constant report and count the memory states that issue actions in its cell. At the [last use of the maximum](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ControllerLast.lean) before success the population must be the singleton maximum. Both sides of that action must pay for a full countdown on the smaller cell. If that memory state has not occurred before, count the prefix. Otherwise count one return period, since the following successful suffix must avoid another maximum. Each cell [charges disjoint states](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ControllerLower.lean) according to their outputs.

## One unfinished report and a free cyclic clock

Let $p,r>0$ be the period and the number of internal states per phase. A [clocked controller](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ControllerClock.lean) starts at phase zero. The phase advances by one modulo $p$ on every action. The other state can change arbitrarily. Write $L=pr$ for the total number of pairs. For $m>0$ positions let $N$ be the binary value of the initial population. The full population has $N=2^m-1$. Write $\ell(q)=2^{\nu_2(q)}$ for the lowest nonzero bit of a positive integer and $h(q)=2^{\lfloor\log_2 q\rfloor}$ for its highest.

1. With **unlimited time**, a controller wins from the full population exactly when [the table has at least $2^{m-1}$ pairs](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ControllerDelay.lean).
2. The **fastest unconstrained time** is $N$. A controller attains it exactly when [$N<L+\ell(p)h(r)$](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ControllerDeadline.lean). Each fastest move removes one unit of value. The required action at zero-based step $i$ is $\nu_2(N-i)$. Beyond the table every output repeats with a fixed period $P$ divisible by $p$ and at most $L$. A shift of $P$ matches the final $\ell(P)-1$ letters and fails at the preceding letter when that comparison exists. The best low bit occurs at $P=p h(r)$.
3. For **any deadline** $b$, [the exact criterion](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ControllerFrontier.lean) requires $N\le b$. If $N\le L$ that suffices. Otherwise there must be positive integers $Q\le P\le L$ with $p\mid P$ and

$$N+(P-Q)\le b,\qquad N+(P-Q)<L+\ell(Q).$$

### Why one pause suffices

Let the first success be at time $t>L$. Read the suffix from time $L$ twice, once in its earlier occurrence starting at $L-P$, once at $L$. At the end of the earlier copy, at $t-P$, a positive value $Q$ remains. It must fit in $P$ steps, while reaching it takes at least $N-Q$ steps.

The extra constraint comes from [what two populations can do under the same word](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ControllerOverlap.lean). Every bit surviving the earlier copy is at least as large as every action in that copy. Indeed, after any higher action, the later population either retains a higher bit or covers all the earlier population's low bits. This alternative persists until the later population first vanishes. Hence every bit above the least surviving bit stayed unchanged during the earlier copy. Its net progress is [strictly less than $\ell(Q)$](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ControllerCut.lean). The preceding $L-P$ steps complete the lower bound.

Conversely, take the fastest word and [insert $P-Q$ bottom actions](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ControllerPause.lean) just before its last $Q$ letters. These moves cannot increase the population. The repeated suffix now corresponds to a shift of $Q$ in the fastest word. The second inequality makes the letters match. All the necessary slack can thus be spent in one place.

For [a pure timer](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ControllerPhase.lean), $r=1$ and $2^{m-1}\le p<2^m$, the optimum is $p-1$ plus the smallest power of two at least $2^m-p$. From $p=2^{m-1}$ to $p=2^{m-1}+2^{m-2}-1$ the time rises by one per additional phase. At the next phase count it drops back to $2^m-1$.

## Scope and checks

The full fastest word is a [Zimin word](https://cow-amsterdam.github.io/03.pdf#page=46). [Ryzhikov, Theorem 4](https://arxiv.org/pdf/2405.19622#page=4) gives the underlying binary countdown idea and unique shortest word for a related automaton with a global reset. Here the transition from a lower bit has just two possible unfinished successors. The results here concern its local dynamics, the cost of realizing play by a finite controller, and the precise effect of a forced timer. No priority claim is intended.

The unit is a controller state. $2^{m-1}$ states can be indexed with $m-1$ bits. Computing a transition, storing a program, and building a controller are separate costs. These theorems do not give a lower bound for arbitrary programs deciding a language.

The [Lean audit](../../ControllerAudit.lean) lists the results. From the repository root, run `python3 -B tools/witness-rigidity/compatible/controllers/checks.py`. It checks 5,295 partitions and 89,532 initial populations, rejects 145,740 smaller blind orbits, and checks 8,989 timer budgets for the fastest word. Direct controller enumeration compares all 150 initial population and budget combinations through three positions with $pr<2^m$, plus the four-position examples $(p,r)=(3,3),(9,1),(5,2)$.

From `lean/mettapedia`, run `lake env python3 -B ../../tools/witness-rigidity/replay.py ControllerAudit` for isolated compilation, axiom checks and fresh kernel replay.
