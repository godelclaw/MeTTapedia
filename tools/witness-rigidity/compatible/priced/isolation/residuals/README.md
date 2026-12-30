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
