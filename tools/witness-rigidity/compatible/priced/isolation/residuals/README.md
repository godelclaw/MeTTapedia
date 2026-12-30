# Residual functions and the cost of sharing a state

How many different questions remain after a program has examined part of its input? Answer this by fixing the bits it actually read to the values observed, and regarding every other bit as a fresh input. Minimizing the number of different resulting questions over **all** deterministic programs, with unrestricted rereading, gives exactly the smallest number of states of a globally read-once program.

## Three equal minima

Fix a finite set of Boolean sites and a predicate $f$. Count terminals as states. A program is [a deterministic machine](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/SkipProgramMachine.lean) with one start, bit queries, and stationary terminals. Acceptance means eventually reaching an accepting terminal. A loop on a negative input is permitted. A **globally read-once** program makes no repeated query on any input, including rejecting ones. Its reachable part is a free binary decision diagram, or FBDD.

For each actual history $h$ let $f_h(y)$ be $f$ on the fresh word $y$ with all bits seen in $h$ restored to their historical values. Include the empty history and all terminal histories. Regard predicates as equal when they agree everywhere. A site is essential if changing it can change the predicate. [ResidualMemoryExact](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ResidualMemoryExact.lean) proves that these three numbers are equal.

1. The minimum state count of a globally read-once program for $f$.
2. The minimum cardinality of $\{f_h\}$ over unrestricted deterministic programs for $f$.
3. The smallest size of a family containing $f$ such that each nonconstant member has **some** essential site whose two restrictions belong to the family.

The proof gives a conversion for each input program, with no bound on the time needed to determine which sites are essential. In a globally read-once computation a reached state suffices to determine $f_h$. Running the continuation on a fresh word has the same behavior as restoring the old bits. Indeed the first potential difference would already require a repeat on the restored word. Thus the second cost is at most the first. See [ResidualMemoryFree](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ResidualMemoryFree.lean).

For an arbitrary program every nonzero residual has a representative prefix on some accepting input. Restore the prefix on a fresh word witnessing nonemptiness. This replays the prefix exactly. Follow this accepting computation to the first essential query. Every earlier step leaves the residual unchanged, even if a bit is read repeatedly. There must be such a query if the residual is nonconstant, since the residual at acceptance is constantly true. The query site is fresh and both branches can be realized. This proves closure, including a branch whose residual is constantly false. See [ResidualMemoryPrefix](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ResidualMemoryPrefix.lean) and [ResidualMemoryClosed](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ResidualMemoryClosed.lean).

Conversely choose one such split for each nonconstant member. Its children have essential support contained in the parent's support with that site deleted. Each path terminates, is globally read-once and computes the required answer. Share one state per function throughout. See [ResidualMemoryTest](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ResidualMemoryTest.lean), [ResidualMemoryScheme](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ResidualMemoryScheme.lean) and [ResidualMemoryHalt](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ResidualMemoryHalt.lean).

[Wegener](https://epubs.siam.org/doi/10.1137/1.9780898719789) treats free choice of variable order, and [Günther and Drechsler](https://cecs.uci.edu/~papers/compendium94-03/papers/1999/aspdac99/pdffiles/12a_1.pdf) study exact FBDD minimization by Shannon decomposition. Here the link to unrestricted programs comes from counting restrictions at real histories, including prefixes of computations with loops. The proof uses the elementary cofactor construction. No efficient minimization claim is needed.

## Accepting histories and live sites

Attach a label $a$ to each cut just before a state on an accepting input. It must determine that state and remain the same if the prefix replays with the same observations on another accepting input. The state alone always works. For a label $a$ let

- $P_a$ be the union of sites read before such a cut,
- $F_a$ be the union of sites read from such a cut onward, including the current probe,
- $L_a=P_a\cap F_a$.

The two unions can use **different inputs**. Along with the label, record one trit per live site indicating whether it was unseen, seen as zero or seen as one. More precisely, given a common label and agreement of these trits, an accepting continuation after restoring one history can replay after restoring the other. Any continuation query whose restored answer could differ must be live. Stability of the label under restoring the history is used here. Reversing the histories proves equality of the residuals. All remaining histories, which have no accepting extension, give the same constantly false function.

Thus [ResidualMemoryLive](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ResidualMemoryLive.lean), [ResidualMemoryCount](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ResidualMemoryCount.lean) and [ResidualMemoryExact](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ResidualMemoryExact.lean) give a globally read-once representation of size at most

$$
1+\sum_a 3^{|L_a|}.
$$

Repeated probes within a computation are unlimited. For example, a program may revisit each bit a thousand times in immediate succession and forget it before moving on. At most one site is live at a time for the natural state labels. The number of repeats can instead be zero on every accepting input and the live set still be large.

On the path $a$–$b$–$u$ test independence as follows. Read $a$. If it is one, read $u$ and if that is zero go to a separate test that accepts exactly when $b=0$. In all other cases proceed to a shared state testing $b$. There, accept immediately on zero and require $u=0$ on one. Only the all-ones input repeats a probe. But at the shared state $u$ is live, since it is in the past on $(1,0,1)$ and the future on $(0,1,0)$. This is why the distinction between global and accepting-only read-once matters. The [semantic read-once literature](https://www.eecs.yorku.ca/~jeff/research/toni/red/ReadOnce1.pdf#page=4) also studies accepting-path restrictions in nondeterministic models.

## Verification

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.ResidualMemoryExact
lake env python3 -B ../../tools/witness-rigidity/replay.py ResidualMemoryExactAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/residuals/exhaust.py
~~~

The independent control checks all 125,000 ordered machines with two input sites, three query states, a fixed query start and two terminals, including cycles. It verifies closure, the trit implication, and the bound on reachable states for all 24,064 globally read-once cases. The optimum sizes agree with an independent closure search for all 16 functions, allowing a terminal start for constants. The eight inputs of the three-site path check the accepting-only distinction.

## A state with exponentially many continuations

For every sufficiently large even $v$, there is a simple bipartite graph on $v$ vertices of maximum degree 100 with the following properties. Put $l=\lfloor v/D\rfloor$ for one absolute positive integer $D$. A program must accept every independent set, and every accepted input must mark at most $3v/8$ undirected edges. A marked edge has both endpoints set to one. The program can skip sites, reread without limit, merge histories and even loop on negative inputs.

- Its bank of distinct residual functions has size greater than $2^{3l+1}$.
- If there are at most $2^l$ states, **one state** has more than $2^{2l}$ different residuals from prefixes on accepting inputs. Its live set has more than $l$ sites. The same holds for any refinement into at most $2^l$ online labels.
- A globally read-once program requires more than $2^{3l+1}$ states.
- Drop the requirement to accept every independent set and retain the bound on conflicts on every accepted input. A bank of at most $2^{3l+1}$ functions accepts probability at most $2^{-l}$ under a single distribution on independent sets. Include sites of one side independently with probability $21/1838$, then include every site of the other side with no included neighbor.

See [ResidualMemoryHost](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ResidualMemoryHost.lean) and [ResidualMemoryLocal](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ResidualMemoryLocal.lean). The last statement holds simultaneously for all the programs on that graph. It survives taking mixtures of such sound programs with input-independent coins. Allowing errors on both sides leads to very different behavior as the [sampling example](../sampling/README.md) shows.

For the proof, [ResidualMemoryGate](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ResidualMemoryGate.lean) constructs a decomposable circuit of at most five gates per function in any closed family. The two restrictions used in a split both omit the splitting site, so they can be conjoined with the matching literals. Disjoin the two terms. Order gates by essential support size with extra levels for literals and conjunctions. Then apply the [three-eighths coupling bound](../coupling/README.md#three-eighths-of-the-vertices-in-conflicting-edges). In detail, [ResidualMemoryMass](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ResidualMemoryMass.lean) charges $(2(k+3)+1)B$ bits at bank size $\le 2^k$ for the host scale $s>v/B$. An additional $l$ bits in the bound gives the distributional conclusion when
$$
4\cdot 10^{15}\left((2(k+3)+1)B+l\right)<v.
$$
It suffices to take $D=16B\cdot4\cdot 10^{15}+1$ and $k=3l+1$. The live-site conclusion uses the trit bound separately at the state given by counting. These constants serve the asymptotic statement.

This locates a source of savings from rereads. For exact independence, simply scan the edges and test the two endpoint bits, rejecting on the first marked edge. That needs only linearly many states on bounded-degree graphs. At a shared state the future computation can recover different answers by probing sites again. An unrestricted constant-depth circuit can test all edges in parallel. Neither its size nor the number of states with unrestricted live sets is bounded below exponentially here.

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.ResidualMemoryLocal
lake env python3 -B ../../tools/witness-rigidity/replay.py ResidualMemoryLocalAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/residuals/layers.py
~~~

The gate control tests all 16 ways to treat the gray inputs on the complete bipartite graph with two sites on either side under two split orders. A matching illustrates why a large bank for one program alone cannot lower-bound all programs. Pre-reading the first endpoints and forgetting their values produces 512 residuals at one state for nine edges. Testing matched pairs in turn avoids the large bank.

## Cost of identifying repeated input sites

A wiring $p$ presents each physical address as a constant, an input bit or its negation. Count the number $b$ of **distinct source sites** used at least twice, with arbitrary multiplicity. For a predicate $g$ on the physical words and $f(x)=g(p(x))$, write $F$ for the least globally read-once state count. Then

$$
F(f)-1\le 2^b(F(g)-1).
$$

[ResidualMemoryPull](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ResidualMemoryPull.lean) also takes an arbitrary physical program and uses its number of residuals in place of $F(g)$. This requires no syntactic normal form and allows loops. In particular a separate wiring, where each input bit occurs at most once, can never increase the optimum even if the physical order is adaptive.

The no-duplication proof projects a closed family directly. If a split is fixed by the wiring or becomes inessential, follow a restriction preserving the projected function. The original support decreases, so for a nonconstant projected function this reaches a usable split. If a site occurs repeatedly, fix every occurrence consistently in two separate wirings. Each has one fewer such site. Join their families by the original test and share the two constants. A nonconstant closed family contains both by following true and false inputs to terminals. If the original predicate is constant, a singleton always suffices. See [ResidualMemoryProject](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ResidualMemoryProject.lean), [ResidualMemoryGlue](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ResidualMemoryGlue.lean) and [ResidualMemoryAliases](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ResidualMemoryAliases.lean).

[Bollig and Wegener, Theorems 1, 2 and 7](https://eccc.weizmann.ac.il/report/1995/042/download/) already establish the read-once projection principle, the failure at multiplicity two, and the logarithmic threshold for the number of repeated variables. The $2^b$ conditioning argument comes from their Theorem 7. The displayed accounting counts terminals and shares both of them throughout. The other parameter here, the number of residuals of arbitrary programs, allows this estimate to be used before imposing any syntactic access restriction.

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.ResidualMemoryPull
lake env python3 -B ../../tools/witness-rigidity/replay.py ResidualMemoryPullAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/residuals/loss.py
~~~

Independent closure optimization checks all 256 three-bit predicates under all signed substitutions of two source bits and constants. This gives 26,624 substitutions with no duplicated source site and 28,672 with one, counting each predicate separately.
