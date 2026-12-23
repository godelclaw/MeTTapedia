# How many observations reveal what a certificate is worth?

Consider the [two-half family](../adaptive) with $q=2\cdot4^r$ colors, $n=2q-2$ bits and $r\ge 1$. The permutation relating the colors is unknown. A hidden input is drawn uniformly. The observer sees the verdict and the number of shortest certificates for free. It can then inspect up to $j$ input bits adaptively and give an integer score.

Give an analyst **every exact expected score** for that budget. How accurately can the analyst estimate the maximum number of rewarded inputs under a fixed order of reading, with arbitrary early stopping? An input earns one unit if the procedure can leave a designated bit and one other bit unread, subject to being correct everywhere.

The best possible worst-case multiplicative factor is

$$
\begin{cases}
2^r & j < q-2,\\
1 & j\ge q-2.
\end{cases}
$$

The same threshold holds even if the answer is allowed unlimited computation. In the 14-bit case it takes six reads for exact identification. Through five reads the best guarantee is a factor of two. At 62 bits the guarantee jumps from a factor of four to exact identification at 30 reads.

This is an information result. Expected scores are known exactly, the estimator can use the entire table simultaneously, and reconstruction carries no time or sample bound. A single observed input need not identify the task.

## The gap between an answer and its count

More generally take two distinct Boolean functions $f,g$ attaining the [parity certificate bound](../parity) relative to the same parity $p$. Every input has a constant face of dimension $d$, and the fraction of parity errors is exactly $d/(n+d)$ for each function. Assume $0<d<n$.

| Information received before any queries | First number of reads that permits different expected scores |
|---|---:|
| Verdict | $(n-d)/2$ |
| Number of optimal masks | $(n+d)/2$ |
| Both | $(n-d)/2$ |

The count is the Bennett weakness of the set of allowable optimal masks, treating a mask as one completion. These thresholds hold for **every** distinct pair. At the threshold the entire table separates all functions in the promised class. Below the threshold the two laws agree even for adaptive observations. A fixed subset suffices for a difference at the threshold.

## Why this happens

Let $v$ be a nonzero integer-valued eigenfunction of the cube, so the sum over its neighbors is $\lambda v$. Fix a word $x$ and let $M(S)$ be the sum of $v$ over words agreeing with $x$ on $S$. Counting flips that stay in this cylinder and those that cross its boundary gives

$$
(\lambda+2|S|-n)M(S)=\sum_{i\in S} M(S\setminus\{i\}).
$$

Thus the cylinder mass vanishes whenever $2|S|<n-\lambda$. At any $x$ where $v(x)\ne0$, a smallest nonzero projection has exactly $(n-\lambda)/2$ fixed positions. This gives a direct proof of the usual spectral fact. Any adaptive tree partitions the cube into cylinders, and each path below the threshold has zero sum against $v$.

Write $e_f$ for the indicator of error against parity. Its neighbor sum is $d(1-e_f)$. Subtracting gives an eigenfunction $e_f-e_g$ with eigenvalue $-d$. The optimal mask count is one on correct inputs and $n/d$ on errors, so it reveals exactly this binary error status. The difference of verdicts is obtained by multiplying the error difference by the parity sign. This changes the eigenvalue to $+d$. For a joint observation, the difference of the two scores decomposes into contributions from those same two eigenfunctions. The analyst can choose different trees for different free reports.

The relation between perfect colorings and correlation immunity is classical. See [Potapov](https://arxiv.org/abs/1101.3627) and [Bespalov et al.](https://arxiv.org/abs/1911.13151). Here the projection argument is used to price a particular operational choice and to compare the cost of the different observations. No priority claim is intended.

## From observation to price

In a fixed reading order all possible unread sets are nested. Only one two-position set can occur. Trying that set as the sole candidate earns at least as much. Conversely every one-candidate policy has a fixed order and can be implemented by the [two-stage tree](../parity). This identifies the benchmark even if stopping depends on all earlier observations.

For $d=2$, the price ratio between the identity permutation and the changed example is $4^r$, yet every table of joint observations below $q-2$ agrees. No common estimate for the two prices can have a smaller worst-case factor than their square-root ratio. The geometric mean works for the entire class since every price lies between these extremes. Once the table determines the function it also determines the optimal price. The Lean proof of this last implication uses choice.

## Independent checks

On 14 bits the [check](checks.py) computes every Walsh coefficient of every observable outcome difference. The verdict differences occur only at level six, the count differences only at level eight, and the joint differences at both. With positions numbered from zero, the following fixed observations already distinguish the two examples.

* For the verdict, read $0,1,2,7,8,9$.
* For the count, read $1,2,3,4,8,9,10,11$.

The check directly counts the outcomes on these subsets and each one-coordinate deletion. It also enumerates all $8!$ color permutations. The best fixed rewards are 1,024 on 21,504 permutations, 2,048 on 16,128 and 4,096 on 2,688.

The [audit](../../MaskSignalAudit.lean) lists the [Lean results](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity) under `MaskSignal`. See `recurrence`, `orthogonal`, `thresholds`, `joint_threshold`, `order_iff`, `through_table`, `family` and `jump`. From the Lean project directory run

```sh
lake build Mettapedia.Combinatorics.WitnessRigidity.MaskSignalMinimax
lake env python3 -B ../../tools/witness-rigidity/replay.py MaskSignalAudit
python3 -B ../../tools/witness-rigidity/compatible/observation/checks.py
```
