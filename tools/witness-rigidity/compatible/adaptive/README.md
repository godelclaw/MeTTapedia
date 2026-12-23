# Which positions can be saved together?

Two known Boolean functions on 14 input bits have exactly the same histogram of shortest certificates. On 14,336 inputs each has one possible set of bits to leave unread. On the other 2,048 inputs each has seven. The task is to decide the function correctly on every input. An input earns one unit of reward if the procedure leaves the designated bit and one other bit unread.

| Function | Best fixed pair | Best adaptive procedure |
|---|---:|---:|
| Equal colors | 4,096 | 4,096 |
| Permuted colors | 1,024 | 4,096 |

The entries count rewarded inputs out of 16,384. A fixed strategy chooses an omitted set in advance, reads the complement, stops if that determines the answer and reads the rest otherwise. The adaptive strategy can choose the set after some observations. Neither strategy needs to repeat any query.

**The ratio in the second row is unbounded.** For every $r\ge 1$ the same comparison holds with ratio $4^r$ on $4\cdot 4^r-2$ bits. The advantage concerns a joint saving. The adaptive probability of earning the reward is $1/4^r$ and the smaller fixed probability is $1/16^r$. Both methods still inspect all positions in the worst case.

## When a fixed candidate always suffices

Use the [parity equality case](../parity). Each input has a constant face of dimension $d>0$ through it. The fraction of errors against parity equals $d/(n+d)$. At each error the available masks of $d$ dispensable positions partition the coordinates. Give the procedure any real reward for the exact set of unread positions, normalized to zero on the empty set.

For every reward schedule some fixed candidate is optimal **if and only if** the partition is identical at all errors.

* When the partitions agree, a mask possible at one error works at every error. Choose the most valuable possible mask there. The savings identity on errors proves optimality over all adaptive trees.
* Otherwise take two distinct intersecting masks $S,T$ occurring at different errors. They cannot both work at any input, by the partition at errors and uniqueness elsewhere. A constant $S$-face and a constant $T$-face must disagree somewhere outside $S\cup T$. Otherwise their defining assignments would fit together. Inspect that exterior first, choose a candidate accordingly and test it. Reward either exact mask. This earns strictly more than every fixed candidate.

The proof prunes any repeated reads, retaining both the answer and the set of queried positions on each input. A finite reward schedule and a relabeling may be expensive to compute. The results charge input queries only.

## The family

Write $G$ for a binary vector space of size $q$. Each half of the input has one position for each nonzero vector. Its color is the sum of vectors whose bits are set. For left and right colors $u,v$, and a permutation $\psi$ of the colors, take the parity verdict and reverse it exactly when $\psi(u)=v$. These exceptions are the errors.

Outside the errors, exactly one change in the left half and one in the right half can restore equality. These two changes span a constant face. At every error, each left position $a$ pairs with the right position

$$
 b=\psi(u+a)+\psi(u).
$$

The result is a partition into $q-1$ pairs. All color pairs have the same number of inputs. This proves equality of the count histograms for **all** choices of $\psi$, using the Bennett count of admissible masks.

Read the left half except for the designated position $a$. The two remaining left colors give the same partner $b$. Read the right half except for that partner. If the verdict is settled, stop. Otherwise finish both bits. This earns the reward on every error. The savings identity shows that this is optimal even over all replayable records. A fixed pair receives the fraction of this reward given by the frequency of its partner over uniform $u$. Each partner that occurs appears at least twice, so the ratio is at most $q/2$.

For equality take $G=\mathbf F_2\times W\times W$, where $W$ has dimension $r$. Use $a=(1,0,0)$. When the first component is zero, keep the color. When it is one, replace $(x,y)$ by $(y,x+y)$. The right partner is $(1,x+y,x)$. It determines both $x$ and $y$. Thus each partner occurs exactly twice and the ratio is $q/2=4^r$. Using the identity permutation instead gives one fixed partner for the entire cube.

## Context and checks

The construction uses [Hamming columns](https://errorcorrectionzoo.org/c/hamming) and the familiar technique of combining color classes by a permutation. See [Bespalov et al. on perfect colorings of Hamming graphs](https://arxiv.org/abs/1911.13151). The question here is the operational cost of the available faces, including when a single candidate always suffices. The input is uniform. Equal histograms alone do not identify the sets behind the counts. No priority claim or unrestricted time lower bound is intended.

The [audit](../../MaskPriceAudit.lean) lists the [Lean results](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity) under `MaskPrice`. See `prune`, `fixed_iff`, `TwoHalves.identical`, `TwoHalves.upper_ratio`, `TwoHalves.Comparison` and `TwoHalves.Twist.gap`.

From the Lean project directory run

```sh
lake build Mettapedia.Combinatorics.WitnessRigidity.MaskPriceUnbounded
lake env python3 -B ../../tools/witness-rigidity/replay.py MaskPriceAudit
python3 -B ../../tools/witness-rigidity/compatible/adaptive/checks.py
```

The independent 14-bit check enumerates every input of both functions. It determines masks by direct bit changes, counts the four assignments in every candidate face, and checks that the first six queries suffice to choose the partner.
