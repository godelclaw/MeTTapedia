# Which joint costs can an observation forget?

Two observers record $i=α(x)$ and $j=β(y)$. The separate laws $p,q$ of the fine states are fixed. The unknown is their correlation. A table of joint frequencies of $i,j$ is much smaller than one of $x,y$. When can it answer a budget question about a loss $f(x,y)$?

## A single threshold can determine the cost

Work over finite sets and real probabilities. Discard unused observation labels. In each observed cell $(i,j)$ fix a rule $K_{ij}$ for drawing fine states. It must have left marginal $p(·∣i)$ and right marginal $q(·∣j)$. Hidden draws can be correlated. Write $Rπ$ for the result of observing a coupling $π$ and resampling from the corresponding cells. The observed joint table stays fixed, so $R^2=R$.

Assume $p,q$ have full support, some resampled law has full support, and resampled expected losses take **both strict signs**. Then the following are equivalent.

1. For every coupling $π$, $E_π f ≤ 0$ implies $E_{Rπ} f ≤ 0$.
2. Resampling preserves every expected loss of this particular $f$ exactly.
3. The joint table determines the expected loss, allowing any decoder.
4. There exist functions with $f(x,y)=g(α(x),β(y))+a(x)+b(y)$.

The last three are equivalent even without the sign and resampled support hypotheses. Independent conditional draws supply the resampled support hypothesis automatically. Any other threshold can be absorbed into the loss.

**Proof.** Write $A(π)=E_π f$ and $B(π)=A(Rπ)$. If $B(π)>A(π)$, mix $π$ with a fixed point of opposite sign to bring $A$ to zero. Then $B>0$, a contradiction. When $A$ already vanishes use $π$ itself. Thus $B≤A$. There is equality on a strictly positive fixed point. That point can be written as a mixture containing a positive fraction of any given coupling, forcing equality everywhere. This proves 1 implies 2. Conditions 2 and 3 are equivalent because resampling is a section of observation applied to the recorded table. Subtract the table of cell expectations from $f$. Its expectation is constant on the transport polytope. Taking tiny alternating perturbations on each two-by-two rectangle gives zero alternating differences, precisely the sum of two unary functions. The converse follows by summing the three terms separately.

The Lean proof also supplies an affine dual certificate on **any** slice with prescribed moments. Opposite-sign contacts force the nonnegative multiplier to be one. A strictly positive contact forces the pointwise slack to vanish. See [calibration](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/KernelLiftCalibrate.lean), [decomposition](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/KernelLiftDecompose.lean) and [arbitrary decoding](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/KernelLiftRecoverable.lean).

## Least observations and a test for incompatibility

For each $x$ keep the public label required on the left and the full profile of differences $f_t(x,y)-f_t(x,v)$ over all requested prices $t$ and right pairs $y,v$. Do the transpose on the right. Every sufficient pair of observations must refine these two partitions. Conversely the profiles suffice. Subtract the row and column at one reference pair, and the remaining interaction factors through both profiles. The family of costs may be infinite. The images of the two profiles are finite.

Suppose hidden tests also require specified unary charges to have mean zero separately in each observed class. This property passes to every coarsening. So either the least pair just described passes, attaining both minimum alphabet sizes simultaneously, or **no** refinement can meet the specifications. See [exact_widths and attainable](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/KernelLiftAlphabet.lean). This is an existence and cardinality result. It assigns no running time to computing the profiles.

For example, consider the cost $a(x)1_V(y)$ where $V$ is readable on the right and has probability strictly between zero and one. Its expectation vanishes on **every resampled plan** exactly when $a$ is centered in each left class. One can preserve a hidden test in this sense even when its initial value is lost. For the empty window the constraint vanishes, and for the full window only global centering matters. See [robust](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/KernelLiftWindow.lean).

Finally, if each demand survives resampling and its table of cell prices passes the [three-point test](../threshold) for the same two orders, a single sorted observed plan lifted by $K$ serves all separately feasible demands. [The service theorem](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/KernelLiftSort.lean) allows zeros in the fine marginals.

## Limits and checks

Let each state consist of a public and a hidden fair bit, uniform on four states per side. Charge $+1$ for different public bits and $-1$ otherwise, plus one for different hidden bits. Resample equal hidden bits in every public cell. Both strict signs remain possible. The rule only reduces costs, sometimes strictly. No lifted law has full support. With independent hidden draws the rule can turn zero into a positive loss. Conversely a nonpositive charge for hidden disagreement alone always passes and its numerical value can be lost. This drops the sign hypothesis.

Run `python3 -B check.py` here. It checks all 492,075 pairs of partitions and ternary losses on a uniform three-by-three grid. Of the 124,782 mixed cases exactly 16,962 pass, agreeing with the difference profiles. Another 204,831 pass without equality outside that regime. Checking permutation inputs alone misses 32,886 failures. By the Birkhoff theorem, slicing at zero only requires additional checks on mixtures of two permutation inputs. The control checks all opposite-sign pairs by integer cross multiplication. A separate four-state enumeration compares 18,225 balance problems with exhaustive refinement, finding 567 feasible. These controls are external to Lean.

From the Lean project directory run

```sh
lake build Mettapedia.Combinatorics.WitnessRigidity.KernelLiftAlphabet
lake env python3 -B ../../tools/witness-rigidity/replay.py KernelLiftAudit
lake env python3 -B ../../tools/witness-rigidity/compatible/priced/audit.py
```

The two-stage conditional construction is familiar from [causal transport](https://arxiv.org/abs/1606.04062). [Whittemore's collapsibility problem](https://academic.oup.com/jrsssb/article/40/3/328/7027572) concerns retention of log-linear parameters under summation. Here the question is preservation of a fixed expected-loss threshold across all couplings with known marginals. The multiplier, rectangle and centering arguments use standard convexity and linear algebra. The useful combination is the exact threshold criterion, the two minimum observers and the complementary test for information that must stay hidden. It gives no unrestricted circuit lower bound.
