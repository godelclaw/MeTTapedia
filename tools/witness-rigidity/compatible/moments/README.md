# Which verification histories can reveal a hidden difference?

Two finite populations produce records with $n$ coordinates. Every deletion of one coordinate leaves identical distributions. A checker accepts a named witness after inspecting part of a record. If replaying the same readings forces the same successful trace, we can bound the number of coordinates by the variety of witness counts.

Let $r$ bound the number of distinct coordinates in any successful trace. Let $S$ contain every positive number of valid witness names occurring at a record whose probability differs between the two populations. This is the spectrum of the Bennett weakness of the set of valid completions. A name counts once, even when different records lead to different verification paths for that name.

**If the probability of having any valid witness differs, then**

$$n \le r |S|.$$

More precisely, there is a **single record of different probability** with at most $|S|$ successful traces that jointly cover all its coordinates. At equality with $r>0$, exactly $|S|$ such traces can be chosen, each reads $r$ positions, and they partition the record. Restricting the *number of different positive counts* can therefore be much stronger than bounding the largest count. A promise of either zero or exactly a million valid names has $|S|=1$.

## How much changes?

Write $\Delta$ for the left expectation minus the right expectation, and $M$ for the number of valid names. Let $C_j$ count ordered $j$-tuples of successful names, allowing repetitions, whose traces cover all positions. Then

$$\Delta(M^j)=\Delta C_j.$$

For signed witnesses replace $M$ by the sum of the weights and count each covering tuple with the product of its weights. Replaying a nonzero contribution must preserve both its weight and its trace. A rejected name may have arbitrary trace data. Decision trees have this replay property even when the next position depends on the earlier answers.

For a proof, restrict the sum to witnesses whose traces are contained in a subset $T$ of the positions. Its value depends only on the readings in $T$. The expected difference vanishes on every proper $T$. Thus we can take the full alternating difference over subsets without changing the contrast. After expanding the power, a tuple contributes exactly when the union of its traces is the entire record. The same calculation works for any polynomial by linearity.

Interpolating at zero and the possible nonzero weights now gives a joint cover whenever any statistic of the total weight separates the populations. In particular, if no shorter cover exists on any record of different mass and $s=|S|$, the monic polynomial $\prod_{a\in S}(X-a)$ gives

$$\Delta C_s=(-1)^{s+1}\left(\prod_{a\in S}a\right)\Delta[ M>0 ].$$

A cover alone does not force any difference. For example, two checks that always succeed and inspect complementary sets give a cover everywhere, with constant acceptance.

## Sharpness

Take $s$ blocks of $r$ bits. Check one parity in each block. Sample the block verdicts uniformly subject to their total parity being odd on the left and even on the right, then sample each block uniformly subject to its verdict. Deleting any one bit destroys the difference. Every positive count from $1$ to $s$ occurs, and the acceptance rate differs by $2^{1-s}$. The all-success record exhibits the partition.

The [independent check](checks.py) enumerates sixteen choices of block dimensions and 5,050 pairs from a family of adaptive two-query verifiers on three bits. It also checks signed moments through degree six and gives a false trace claim that fails replay.

## Scope and sources

The event-count formulation belongs to the literature on approximate inclusion-exclusion. See Sherstov's [paper on symmetric functions](https://eccc.weizmann.ac.il/eccc-reports/2007/TR07-116/index.html). The calculation here retains the actual traces. It identifies exactly which terms in the moment expansion can contribute under deletion equality, even with signed, record-dependent weights. The weakness count uses the [existing formal definition](../../../../lean/mettapedia/Mettapedia/Algebra/QuantaleWeakness.lean). Neither counting names nor bounding the number of readings charges the time to check them or to discover a successful trace.

The [audit](../../CompletionMomentAudit.lean) lists the [Lean results](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity) under `CompletionMoment`. See `replay`, `trees`, `identity`, `moment`, `formula`, `spectrum`, `weakness`, `width`, `partition`, `first_cover`, `exact_gap` and `exact_spectrum`. From the Lean project directory run

```sh
lake build Mettapedia.Combinatorics.WitnessRigidity.CompletionMomentSharp Mettapedia.Combinatorics.WitnessRigidity.CompletionMomentLeading
lake env python3 -B ../../tools/witness-rigidity/replay.py CompletionMomentAudit
python3 -B ../../tools/witness-rigidity/compatible/moments/checks.py
```
