# The price of a failed test

Take a Boolean rule $F$ of $m$ bits. Partition its accepting strings into disjoint subcubes. A word such as $10{*}$ fixes the first bit to one, the second to zero and leaves the third free. Equivalently a subcube is an interval of the Boolean lattice, ordered by inclusion of the sets of true bits.

Give a word with $b$ forced zeros cost $s^b$. Write $W_F(s)$ for the minimum sum of these costs over partitions. We use counts, with no rounding to bits.

## Separate inputs

Replace each bit by the AND of a separate block of $s\ge1$ private bits, one bit per player. Then the smallest disjoint accepting box partition has **exactly** $W_F(s)$ boxes. This holds for every $F$, including nonmonotone rules. Even a partition required to work only on inputs with at most one zero per block needs this many boxes.

**Upper bound.** For a forced one all members of its block check one. For a forced zero name the first player whose bit is zero. Earlier players check one and that player checks zero. A free coordinate needs one vacuous certificate. Concatenating the labels gives the stated cost.

The upper bound is a special case of a composition law. Each literal can itself have any disjoint local certificate system. Take the product of its label counts within each outer cube and sum over cubes. Intersect the corresponding predicates at each player. Different tests may read the same input. A successful input determines its outer cube and every inner label uniquely.

**Lower bound.** Choose one live position independently and uniformly in each block. Set every other bit to one. The live bits are the outer string. Restrict an arbitrary box partition to this section and remove its empty parts. The result is a partition for $F$. For a fixed original box and a single block there are two cases.

1. If all ones are allowed, every section permits one. Each position contributes cost one.
2. Otherwise at most one choice of position has a nonempty section. Indeed, two choices would permit one at every position. That one section, if present, forces zero and contributes cost $s$.

In both cases the sum over positions is at most $s$, counting empty sections at zero. By independence the expected cost of this box is at most one. Sum over boxes and choose a section of cost at most the original count. This proves the reverse inequality. The Lean proof uses finite sums throughout.

## One private set per player

Now each of $k$ players holds a private $m$-bit word. Apply $F$ to the coordinatewise AND of these words. Let $P_F(k)$ denote the minimum disjoint accepting box count, allowing arbitrary predicates on a player's whole word. For $k\ge m\ge1$,
\[
 W_F(\lfloor k/m\rfloor)\ \le\ P_F(k)\ \le\ W_F(k).
\]

The upper construction still works. For the lower bound assign each player to a position in the separate-block problem, using all positions at least once. Give the player just that bit, filling other entries of its word with ones. When several players receive copies, intersect their predicates. This explains the loss from $k$ to $\lfloor k/m\rfloor$.

## Application to common items

For $F$ equal to OR, every singleton must belong to a different cube. For each pair of singletons, at least one of their cubes forbids the other's coordinate. Otherwise both contain the corresponding two-element set. Averaging gives a cube with at least $\lfloor m/2\rfloor$ forced zeros. Consequently
\[
 P_{\rm OR}(k) \ \ge\ \lfloor k/m\rfloor^{\lfloor m/2\rfloor}.
\]
Theorem 1.1 of [Biró, Howard, Keller, Trotter and Young](https://posets.tcs.uj.edu.pl/archive/attachements/Papers/121-IntervalPartitionsStanleyDepth.pdf) partitions the nonempty sets into intervals whose upper endpoints have size at least $m/2$. Lifting those intervals gives the matching exponent. Thus for each fixed $m$ the count grows as $\Theta_m(k^{\lfloor m/2\rfloor})$. This last implication uses the cited existence theorem. The Lean results below include the general lower bound and explicit upper constructions up to five items.

| Items | Accepting boxes constructed | First common item in a fixed order |
|---:|---:|---:|
| 3 | $3k+1$ | $k^2+k+1$ |
| 4 | $2k^2+3k+1$ | $k^3+k^2+k+1$ |
| 5 | $5k^2+5k+1$ | $k^4+k^3+k^2+k+1$ |

For three items, the three rotations of $10{*}$ and the word $111$ partition the nonempty sets. A nonconstant cyclic string of length three has just one transition from one to zero. The [pair bound](../) proves optimality even with arbitrary local predicates for $k\ge2$. For five items use the five rotations of each of $1{*}{*}00$ and $11{*}10$, together with $11111$. Fixing the last coordinate to zero gives the four-item construction. At ten players the five-item counts are 551 and 11,111. These are counts of labels, independent of how fast a circuit can compute an answer.

[The exact price formula](optimum/) gives $W_{\rm OR}(s)$ for all block counts at integer $s\ge2$ and includes a Lean proof of the required interval construction.

## Verification

The [Lean modules](../../../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity) use two prefixes.

| Modules | Results |
|---|---|
| IntervalBoxesLift, Cost | Composition with shared observations and price formula |
| IntervalBoxesCycle, Short | Exact three-item result and four- and five-item certificates |
| BlockLiftLocal, Sections, Average | One-block contribution and extraction by averaging |
| BlockLiftRead, Exact, Shared | Local substitution, exact equivalence and bounds with repeated reads |
| BlockLiftPairs, Power | Pair counting and the general power lower bound |

[Independent tests](../../intervals.py) check all 16 two-bit outer rules with block sizes one and two, test 1,566 boxes on every live section for four sizes, and verify disjointness and the product structure of every label in six common-item tables.

Run from the Lean project directory.

```sh
lake build Mettapedia.Combinatorics.WitnessRigidity.IntervalBoxesShort Mettapedia.Combinatorics.WitnessRigidity.BlockLiftPower
lake env python3 -B ../../tools/witness-rigidity/replay.py IntervalBoxesAudit BlockLiftAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/networks/shared/intervals.py
```
