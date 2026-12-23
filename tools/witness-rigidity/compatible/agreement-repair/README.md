# How much mass can survive exact agreement?

Two populations $p,q$ have $k\ge1$ categorical readings. Each reading can have its own alphabet, and the two state spaces can differ. Let $\delta$ be the sum of the total variation distances between corresponding reading distributions.

Retain subpopulations $0\le r\le p$ and $0\le s\le q$ of the same mass $a$, requiring **exact equality of each reading distribution** on the retained portions. Each reading may use a different matching. No probability can be added anywhere. How small can the universal constant $C$ be in

$$
1-a\le C\delta\,?
$$

## The sharp constant

Call a support pair **blocked** if no pair of probability laws supported within it agrees on every reading. Any such agreeing pair could be scaled down to positive mass and retained. Call a pair [pinned](../rational-transport) if some system of $k$ categorical agreements uniquely determines it. Those pinning readings can differ from the readings being repaired.

The best nonnegative $C$ is

$$
\max\left(\{0\}\cup\{1/\delta(p,q)\mid (p,q)\text{ pinned and blocked}\}\right).
$$

Both tests are finite. The pinned pairs form a finite list, and a support is blocked exactly when no pinned pair within it agrees on the given readings. If any discrepancy is possible, some pinned blocked pair attains the worst constant. For that pair the only possible retention is zero.

In fact the inequality holds for **every inclusion-maximal retention**. It is enough that the two remainders support no further positive agreement. Different maximal retentions can have different masses.

## Why the reduction works

An agreeing portion contributes zero to every signed label discrepancy. On removing it, the discrepancy measured in the original mass units is unchanged. Normalizing the remainders of mass $b>0$ therefore multiplies $\delta$ by $1/b$.

If the pair is not blocked, take any supported agreeing pair and scale it up until a state empties. Normalize the remainder and repeat. Support decreases at every nonterminal step. This proves that a bound for blocked pairs suffices, and the same cancellation argument works for any maximal retention. The proof does not supply an efficient procedure for selecting a supported agreeing pair.

On blocked supports the [support-preserving reduction](../rational-transport) with zero common price and unit mismatch prices finds a pinned pair of no greater discrepancy. It is still blocked. This proves the formula. Its precision bound gives $C\le\min(k+1,N)^N$ where $N$ is the sum of the two state space sizes. A nonzero discrepancy between equal-length empirical lists costs at least one entry.

## Two readings versus three

* For two readings on spaces of sizes $m,n$, one always has $C\le\min(m,n)$. This is sharp on equal spaces of size $m$. Compare the readings $x,x+1$ on the left with $y,y$ on the right, with indices from zero through $m-1$. Agreement of both expectations would require a difference of one to vanish. Uniform laws have discrepancy $1/m$.
* For the **same** two readings on one common space of size $N$, one has $C\le\lfloor N/2\rfloor$. Blocked supports are disjoint, and the [pinned pairs for two readings](../commitment) are uniform on equally large supports. The alternating path on $2m$ states attains $m$.
* With three readings on the common space of $6(n+2)$ states in the [geometric example](../layer-transport), one needs $C\ge 3(2^{n+1}-1)$. Delete the bottom layer and renormalize both sides. The discrepancy is exactly one entry in lists of length $3(2^{n+1}-1)$. An agreeing signed difference must double from each layer to the next. The empty bottom layer forces it to vanish, and the disjoint supports preclude any positive retention.

Thus a single exponential is sometimes necessary and always sufficient for three readings. This is a sensitivity bound for deletion. It leaves open how quickly a largest retained pair can be constructed in a particular representation.

## Checks and background

[Hoffman bounds](https://arxiv.org/abs/1905.02894) are general precedents for controlling distance to feasibility by residuals. Here the admissible correction only deletes mass, and the sharp constant is expressed by pairs admitting no positive common portion.

The [independent check](checks.py) tests all 225 ordered pairs of partitions on four states and all 2,704 on five states. For two readings, a positive common portion is equivalent to a directed cycle between the two sets of reading labels, by [circulation decomposition](https://fabiofurini.github.io/network-optimization/flows/min-cost-flow/circulations-and-their-decomposition/). Source states are forward edges and target states are reverse edges. The check compares uniform disjoint subsets with 922 and 470 signed count differences per system respectively. For three readings, exact rational rank verifies the lack of a nonzero signed cancellation for 20 truncations.

See the [Lean audit](../../AgreementRepairAudit.lean) and [AgreementRepair modules](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity). Main results are `scale_loss`, `criterion`, `finite_criterion`, `blocked_iff`, `sharp`, `Maximal.guarantee`, `bound`, `two`, `common_two`, `Line.sharp`, `Path.sharp`, `cut_blocked`, `cut_loss` and `exponential`. From the Lean project run

```sh
lake build Mettapedia.Combinatorics.WitnessRigidity.AgreementRepairMaximal
lake env python3 -B ../../tools/witness-rigidity/replay.py AgreementRepairAudit
python3 -B ../../tools/witness-rigidity/compatible/agreement-repair/checks.py
```
