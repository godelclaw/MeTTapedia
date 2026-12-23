# How much does it cost to give a consistent answer?

Start with a known $k$-element subset of $n$ positions. Each input permutes the positions. After **any** input history, name one current member. A controller sees each permutation as it arrives, with no reread of the set. Assume the possible histories generate all permutations. A rotation and a transposition of two adjacent positions suffice.

With eight members among sixteen positions, a controller can follow one initially chosen member using 16 states. Different paths to the same set may give different answers. If we insist on the same answer every time the same set occurs, the exact minimum rises to **12,870 states**. Even the internal state is allowed to depend on the history in this comparison.

| Distinct answers allowed per current set | Members carried by an optimum | Minimum memory states | Bits to index those states |
|---:|---:|---:|---:|
| 1 | 8 | 12,870 | 14 |
| 2 | 7 | 11,440 | 14 |
| 4 | 5 | 4,368 | 13 |
| 6 | 3 | 560 | 10 |
| 8 | 1 | 16 | 4 |

There is a direct reason for the first row. Suppose a controller in state $u$ returns $i$. To test membership of $j$, try swapping $i$ and $j$ starting at $u$. If $j$ belongs to the set, the swap preserves the set, so consistency forces the original answer. If $j$ is absent, $i$ becomes absent, so correctness forbids the original answer. This [one-swap decoder](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ReversibleDecode.lean) recovers membership without any requirement that the internal state itself be canonical.

## An exact tradeoff and a classification

For $1\le k\le n$ and an answer limit $b\ge 1$, put $a=\max(1,k+1-b)$. The [minimum memory](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ReversibleFrontier.lean) is

$$\min\left\{\binom n a,\binom n k\right\}.$$

To achieve it, choose a size $\ell$ attaining this minimum, carry an $\ell$-subset of the current set, and return its least member. The largest possible answer still has at least $\ell-1$ larger elements in the set. There are at most $k+1-\ell$ different answers. In the other direction, the worlds that can reach any one memory state have at least $a$ common members. Indeed, their common members must meet the answer set after every rearrangement of the current world. Every subset of that size occurs under such a rearrangement. This gives the [hitting bound](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ReversibleInside.lean).

A separate [rigidity theorem](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ReversibleRigidity.lean) classifies **every** smallest machine. Up to renaming its states, it carries all $\ell$-subsets for some single optimal $\ell$. Each letter transports that subset exactly and the readout picks a member of it. The readout may differ from the least-member implementation. The [coordinates](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ReversibleCoordinates.lean) of a state are the common members of all worlds reaching it.

For comparison, a [static menu of answers](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ReversiblePrice.lean) offered to someone who can inspect the whole current set needs only $n-k+1$ entries. With no consistency requirement and $0<k<n$, [online memory](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ReversibleOnline.lean) needs exactly $n$ states. The three quantities refer to different interfaces. The number of controller states can be exponential while its binary index has linear length.

## What survives in general

Let a group $G$ act on states $X$, starting at $x$. Assume every group element can be represented by some word of the input alphabet, so inverse actions are also available as words. A relation $R(y,w)$ specifies acceptable answers. The implementation is an arbitrary deterministic finite machine with an output at every state. Different histories giving the same $y$ can reach different memory states.

**[Coset criterion](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ReversibleCoset.lean).** At most $r$ states suffice exactly when a subgroup $H$ has finite index at most $r$ and

$$\forall g\in G\ \exists w\ \forall h\in H,\quad R(ghx,w).$$

Use the left coset $gH$ as memory. Conversely, let each memory state represent its support, the set of actual worlds reaching it. Enlarge the starting support to an inclusion-maximal support $F$. A word for $g$ takes $F$ into some support. A word for $g^{-1}$ sends that support into another containing $F$. Maximality [forces equality](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ReversibleSupport.lean), so every translate of $F$ is itself represented. Its stabilizer supplies $H$. This argument assumes only finitely many memory states. Both the group and the space of worlds may be infinite.

If $G$ acts on answers too and $R(gy,gw)$ is equivalent to $R(y,w)$, there is an [answer-space criterion](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ReversibleAnswers.lean). Take a nonempty set of correct answers at $x$. Its orbit must fit in the available memory, and the existence of any such set suffices. The construction from a machine takes the answers shared by every world in $F$. For moving sets, this operation is intersection. The orbit has size $\binom n\ell$ when the intersection has size $\ell$. Together with the hitting bound this yields the tradeoff above.

## Bennett weakness, weights and covering designs

A world is a current $k$-set. Count each possible world once, regardless of how many histories lead to it. This is [Bennett's extension count](https://arxiv.org/abs/2301.12987) applied to a memory state. The [quantale formalization](../../../../lean/mettapedia/Mettapedia/Algebra/QuantaleWeakness.lean) distinguishes this count from the square obtained by counting the full ordered pair event.

For a carried $\ell$-set $D$, the exact support is

$$F_D=\{S:|S|=k,\ D\subseteq S\},\qquad |F_D|=\binom{n-\ell}{k-\ell}.$$

[The joint criterion](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ReversibleWeakness.lean) for memory at most $r$, variability at most $b$ and some memory state with at least $w$ possible worlds is the existence of an integer $\ell$ with

$$1\le\ell\le k,\qquad k<\ell+b,\qquad \binom n\ell\le r,\qquad \binom{n-\ell}{k-\ell}\ge w.$$

The same criterion works when **every** state must admit at least $w$ worlds. Maximizing weakness and minimizing memory can pull in opposite directions. For $n=k+2$, $k\ge4$ and $b=2$, the minimum is $\binom n2$ states. To leave even two worlds possible somewhere requires $\binom n3$ states, a factor $k/3$. With that many states three worlds can remain possible everywhere. For 14 members among 16 positions this is a jump from 120 to 560 states.

The [general theorem](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ReversibleRequirements.lean) allows one upward property of supports at every state and a second upward property at some state, without symmetry assumptions. It suffices to check these properties on the families $F_D$ of one feasible size $\ell$. The classification of all smallest machines continues to hold with these requirements.

This applies to [lower bounds on Goertzel's quantale weakness](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ReversibleQuantale.lean), using the join of products of weights over pairs of possible worlds. Give selected worlds weight one and the rest zero. Requiring score at least one at every memory state is [equivalent](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ReversibleCovering.lean) to the selected $k$-sets forming a [covering design](https://ljcr.dmgordon.org/cover.html) of some affordable strength $\ell$. In particular, if the answer must be consistent, every $k$-set must be selected. A single selected world can still give score one at some state. The uniformity conclusion for plain counts therefore cannot extend to arbitrary weights.

## Prior work and scope

[Closed covers of compatible states](https://www2.eecs.berkeley.edu/Pubs/TechRpts/1996/Archive/ERL-96-17.pdf) are classical in minimization of incompletely specified machines. [J. C. Beatty (1967)](https://research.ibm.com/publications/on-some-properties-of-the-semigroup-of-a-machine-which-are-preserved-under-state-minimization) already established strong preservation for permutation machines. The general reversible reduction here belongs to that tradition. The statements above specify the relational task, the scope beyond finite worlds, the exact answer variability tradeoff, the classification under upward requirements and the connection with weakness. No priority claim is intended.

[Pseudo-deterministic streaming](https://arxiv.org/abs/1911.11368) studies reproducibility over random choices. Here the machine is deterministic throughout. The variation is over histories with the same final world. The resources are discrete memory and readout variability. The model puts no time bound on evaluating a transition or constructing a minimum machine. It yields no general complexity-class separation.

## Checks

The [Lean audit](../../ReversibleAudit.lean) lists the results. Run `python3 -B tools/witness-rigidity/compatible/reversible/checks.py` from the repository root. It directly enumerates 200,355 deterministic transition tables on at most $n$ states for nonempty proper subsets through $n=4$. It checks all compatible readouts of the 51 reachable solvable tables and verifies the subset coordinates and updates of each. It also checks 848 combinations of marked families and resource budgets, and 28,501 reachable world–memory pairs across 165 carried-subset machines through $n=9$.

From `lean/mettapedia`, run `lake env python3 -B ../../tools/witness-rigidity/replay.py ReversibleAudit` for isolated compilation, axiom checks and fresh kernel replay.
