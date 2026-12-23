# How many public moves can hide behind a three-outcome test?

Use the [public interaction rules](../interleaving). Every component can guarantee exactly those sets containing at least two of the three outcomes. All interactions ask whether a controller can make the final outcomes equal. The only freedom is **when** a controller or its environment can choose.

An $n\times n$ interaction table has one game per row and one per column. Its entry is one precisely when the two games can be made to agree. Depth is the maximum number of moves in **one component**. We charge every choice and every environment response.

| Allowed moves | Table | Required depth as $n$ grows |
|---|---|---|
| Arbitrary finite branching | Identity, or worst square table | $\log^* n+O(1)$ |
| Two branches per move | Identity | $\Theta(\log\log n)$ |
| Two branches per move | Worst square table | $\Theta(\log n)$ |

Here $\log^*$ counts iterations of the base-two logarithm needed to reach at most one. Repeated children are legal. Duplicating a move can pad shorter binary paths to a common depth.

## Precise bounds

Write $T(0)=1$ and $T(d+1)=2^{T(d)}$.

* If $n\le T(d)$, **every** table with $n$ rows, including one with arbitrarily many columns, can be realized in at most $14+d$ moves with finite branching. The identity table at depth $d$ requires $n+3\le T(3+d)$.
* For binary games, $n\le 2^{2^k}$ suffices for identity at depth $17+3k$. Identity at depth $d$ requires $n\le 2^{3\cdot 2^d}$.
* For binary games, $n+1\le 2^k$ suffices for **every** table on $n$ rows at depth $17+3k$. If every square table can be realized at depth $d$, then $n\le 6\cdot 2^d$. For the explicit table testing membership of each row in every subset, $n\le 3\cdot 2^d$.

The lower bound for worst square tables is by counting. It does not identify a hardest square table. Depth does not account for the size of the description, for the number of bits needed to specify an arbitrary branch or for the work required to choose it.

## The construction

Order games by their behavior with every possible partner. A join lets the controller choose a game. A meet lets the environment do so. Dualization swaps the roles, reverses this order and preserves the three-outcome majority profile.

Start from six of the incomparable games in the [three-color construction](../interleaving). Arrange them in three consecutive pairs. Maintain two properties of a family of pairs.

1. For each member $x$, all the other members have a common upper bound that does not bound $x$.
2. For each $x$, there is **one pair** with a common lower bound that does not lie below $x$.

The second condition is weaker than demanding a lower bound for every other member at once. In the initial family the high end of one index gives such a pair for the low end and conversely.

With $m+1$ pairs, form one join for each binary word of length $m+1$, choosing a member of each pair. The first property makes different words incomparable. The meet of all the other joins cannot lie below a given word join. By Whitman's condition that comparison would require either one other join below the given one, or the whole meet below one of its letters. The second property rules out the latter, because **every word uses one member of the protecting pair**.

Now dualize the joins and pair the results by varying one distinguished bit. For each word there is some other bit on which both members of another pair differ from it. The old upper bound for that letter supplies the new lower bound after dualization. Both properties survive. This costs one additional move and gives $2^m$ pairs when $m>0$.

| Maximum moves in this construction | Pairs |
|---:|---:|
| 13 | 3 |
| 14 | 4 |
| 15 | 8 |
| 16 | 128 |
| 17 | $2^{127}$ |

For an arbitrary table, take the dual of one member per row. In each column offer a join of the marked members plus a dummy for empty columns. The first property forces exactly the intended entries. The binary construction balances each menu over binary decisions, preserving all partner comparisons. Its induction builds at least $2^k$ pairs in $17+2k$ binary moves. An additional $k$ moves can select a letter using a word of length $2^k$. Different words are incomparable, so a word and the dual of another can agree exactly when the words match.

## Why depth cannot shrink indefinitely

At depth zero the only states are three colors. If $b$ tags suffice for comparison at one depth, $3+2\cdot 2^b$ suffice at the next. Record the color or the player and the set of child tags. Repetition and permutation within one public choice change no guarantee in any context. The identity table requires different tags on all its rows.

At binary depth $d$ there are exactly $6^{2^d}/2$ labeled perfect trees with ordered children, allowing both player labels at each internal node. Counting pairs of lists of $n$ such trees against the $2^{n^2}$ square tables gives the stronger worst-case bound. This uses the actual binary trees obtained by balancing, with no free branch of larger arity.

## Context and checks

For classical lattice terms, rank, depth and the comparison rule see [Free and Finitely Presented Lattices](https://math.hawaii.edu/~ralph/Preprints/FreeLat-ExtendedVersion.pdf). The results here concern a fixed three-outcome majority profile, interleaved equality tests, and explicit move bounds. We make no claim of priority for the growth of free lattices or general bounds on labeled tree counts.

The [independent check](checks.py) solves the games directly through 128 pairs. It checks all 65,536 ordered comparisons at that stage, verifies both separation properties and checks equivalence to binary trees of depth at most 20. Lean proves the next row without enumerating it.

See the [Lean audit](../../PublicDepthAudit.lean) and the [PublicDepth modules](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity), especially `Family.expand`, `families`, `upper`, `depth_needed`, `pool`, `identity_upper`, `binary_upper`, `identity_lower`, `powers_lower` and `hard_table`. From the Lean project run

```sh
lake build Mettapedia.Combinatorics.WitnessRigidity.PublicDepthSquare
lake env python3 -B ../../tools/witness-rigidity/replay.py PublicDepthAudit
python3 -B ../../tools/witness-rigidity/compatible/public-depth/checks.py
```
