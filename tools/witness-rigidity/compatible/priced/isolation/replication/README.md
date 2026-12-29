# Repeated variables in accepting computations

**Theorem.** For all sufficiently large even $n$ there is a simple bipartite graph on $n$ vertices of maximum degree at most 100 such that a deterministic branching program for testing independence needs more than $2^{\lfloor n/D\rfloor}$ states for a fixed integer $D>0$ even under the following allowance.

* Each accepting computation may retest up to $\lfloor n/95\rfloor$ **different variables**. For each of these, any number of further probes is allowed.
* This set may depend on the input. All vertices may be skipped when correctness permits, and any order of queries and merging of states is allowed.
* Every independent set must accept. No other word may ever accept. Rejection need never halt.

See [ReplicationHosts](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ReplicationHosts.lean), theorem `all_large`. For example, a run spending one million extra probes at one address uses only one unit of this budget. This strengthens the [multiplicity bound](../percent/README.md) for the [OpenGoat problem](https://opengoat.com/c/pnp/t/5b5c3592e3e30ced7114005a28ef0ba1bebac7d1849256c455e20b91875a29ab). The distinction between total probes and the number of retested variables is classical. The latter is called the replication number in [Expanders and time-restricted branching programs](https://doi.org/10.1016/j.tcs.2008.09.012), which proves lower bounds for quadratic functions associated with graphs. Here the function tests whether a chosen vertex set contains no edge.

The argument has two parts. The first is a bound using the private and shared addresses of arbitrary observations. The [second](#cut-a-run-at-first-probes) constructs those observations from a computation without a time bound.

## A charge on addresses

The [one-percent proof](../percent/README.md) bounds covers by short computations. A closer look gives a criterion on the addresses observed by each block. It distinguishes sites read in exactly two blocks from those read in three or more blocks. It also removes any time limit on the individual blocks.

Use the same graph, the same hard-core measure on independent sets and the same notion of a stable block. In particular, if all blocks pass on an input, that input must be an independent set. Write $n$ for the vertex count, $b$ for the number of blocks and $k$ for the local sparsity parameter. Call a site live when it and all its neighbors have input bit zero.

| Number of different blocks reading a site | Charge if live | Charge otherwise |
|---|---:|---:|
| Zero or one | 0 | 0 |
| Two | 7480000 | 7500400 |
| Three or more | 680000 | 0 |

The table measures what is lost to shared addresses in this particular two-block proof. A third reader removes the site from all exclusive overlaps. This can lower the charge even though it increases the number of probes.

For a fixed choice of blocks an input **fits** when it passes, each block has at most $k$ live sites private to it, and the total charge is at most $79200n$. An address is private if only this block probes it. These conditions follow if each block introduces at most $k$ new sites and at most $n/95$ sites occur in more than one block.

Here is why the table suffices. In the [edge census](../percent/README.md#a-single-sparsity-allowance-for-internal-and-skipped-edges) only the private live pools need the size bound. A repeated live site costs 680000 there. The additional charge for each ordered pair of blocks is 3400000 per live site and 3750200 per other site exclusive to that pair. Each site read in exactly two blocks occurs in two orders. The rest of the [surplus calculation](../percent/README.md#from-a-single-record-to-a-cover-bound) is unchanged. The strict inequality needed is $3400\cdot43>79200+66768+200$.

## How much of the distribution can fit?

Let $Y$ index any finite family of sound systems of $b$ blocks. On event $P$, require that each independent input has at least $43n+10A$ directed live arcs and fits some system, where $A$ counts ones in that input. Use $M,F$ from the [record bound](../percent/README.md#from-a-single-record-to-a-cover-bound). Then
$$
\Pr[P]\le |Y|(n+1)^F\exp(1-n/M).
$$
Indeed, the charge calculation rules out any record of positive mass $\delta$ with $n\ge M(1-\ln\delta)$ among such inputs. Sum over records and systems. The event, the chosen system and the sets of shared sites can all depend on the input. No disjointness of the cover is needed. When every plentiful input in the support fits, the left side is at least $1/200$.

[PercentInternal](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PercentInternal.lean), [PercentPruned](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PercentPruned.lean) and [PercentCensus](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PercentCensus.lean) isolate the private pool requirement. [PercentFiber](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PercentFiber.lean) derives the three local prices from the mass alone. [PercentCharge](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PercentCharge.lean) combines them. [PercentMass](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PercentMass.lean) proves the distributional bound, and [PercentCover](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PercentCover.lean) derives the state count when the control records are tuples of boundary states.

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.PercentCover
lake env python3 -B ../../tools/witness-rigidity/replay.py PercentCoverAudit PercentHundredAudit PercentCapacityAudit PercentTotalsAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/replication/charges.py
~~~

The control evaluates both the ordered-pair formula and the table over all 32,768 choices of four read sets and a live mask on three positions. These are formal counts, allowing even masks which could not arise on a particular graph. In 2,375 configurations there are repeated sites and the total charge is zero.

## Cut a run at first probes

Suppose an independent input is accepted. Take the run through the first accepting terminal. Its states are distinct, since a repeated state would allow the intervening steps to be deleted on this same input. Choose the [graph and parameters](../percent/README.md#branching-programs-and-the-exponential-bound) as before, with $bk>n$.

At boundary $j$ cut the run just after it reaches $jk$ distinct addresses. If this never happens, cut at the end. Use time zero for $j=0$. Multiple cuts can occur at the same time. Each interval introduces at most $k$ new sites, hence contains at most $k$ private sites. Each site shared by two intervals is retested. The table therefore bounds the total charge by $7500400\lfloor n/95\rfloor\le79200n$.

The choice of cut times uses the whole history. **Only the boundary states are stored.** Given two successive boundary states, start at the first and follow the computation to the first occurrence of the second, allowing an interval of length zero. If there is no such occurrence, let the block fail with observation set equal to the full input. In the successful case agreement on the read set reproduces the first arrival and all probes up to it. In the failure case agreement on the observations fixes the entire input, so the block is again stable. This defines a mathematical cover, with no algorithmic requirement to detect a loop.

On the chosen run the state at the right boundary cannot have occurred earlier in that interval, by distinctness. Thus the independently checked windows recover exactly those read sets. Conversely, for any tuple starting at the actual initial state and ending in an accepting terminal, passing windows concatenate into a genuine accepting run. No consistency check on the locations of the original cuts is necessary for soundness.

There are at most $q^{b+1}$ tuples for $q$ states. Thus the [mass bound](#how-much-of-the-distribution-can-fit) gives the same exponential lower bound as for short blocks. In fact it suffices that every plentiful independent word admit a fitting tuple. This allows other choices of cuts, even for programs with larger replication number.

### Lean dependencies

| Module | Result |
|---|---|
| [ReplicationExit](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ReplicationExit.lean) | Stable observations at a first arrival and soundness by concatenation |
| [ReplicationCuts](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ReplicationCuts.lean) | Exact recovery of intervals of a shortest accepting run |
| [ReplicationGrowth](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ReplicationGrowth.lean) | Monotone first-probe count and stops at successive multiples of $k$ |
| [ReplicationPrivate](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ReplicationPrivate.lean) | All private sites are new in their window |
| [ReplicationSites](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ReplicationSites.lean) | Shared sites are a subset of retested variables |
| [ReplicationProgram](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ReplicationProgram.lean) | Arbitrary fitting cuts and the replication-number specialization |
| [ReplicationHosts](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ReplicationHosts.lean) | Graph existence for every sufficiently large even size |

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.ReplicationHosts
lake env python3 -B ../../tools/witness-rigidity/replay.py ReplicationHostsAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/replication/windows.py
~~~

The control checks 65,536 endpoint experiments on two-variable programs, including 41,984 missing exits. Assigning the empty observation to a missing exit would fail in 10,400 ordered comparisons. On all three-symbol traces through length eight, 29,523 cut systems include 21,186 intervals with more than $k$ distinct sites. The private counts still satisfy the bound. Reconstructing 322,000 intervals on 148,000 accepting runs of programs with three query nodes recovers all probes in order.

## What must a history remember?

For a trace $h$ let $N_i(h)$ count its occurrences of address $i$. Suppose the observer returns only the **number** of addresses probed more than $r$ times. Two traces give the same answer after every possible suffix exactly when
$$
\min(r+1,N_i(h))=\min(r+1,N_i(h'))
\quad\text{for every }i .
$$
The forward direction needs only suffixes containing at most $r+1$ copies of one address. Compare the answers with $j$ and $j+1$ extra copies. An increase occurs exactly at $j=r-N_i(h)$ if the site has yet to cross the threshold. In the converse direction each entry adds the suffix count and saturates again. Thus on $m$ freely queryable addresses the exact number of equivalence classes is $(r+2)^m$. All capped vectors occur by concatenating runs of each address. This is a statement about retaining the answer for every continuation. It does not impose that memory cost on a particular decision program.

For replication, $r=1$. The minimal information consists of two sets, the support $S(h)$ and the set $R(h)$ retested at least once. Under concatenation,
$$
R(hu)=R(h)\cup R(u)\cup(S(h)\cap S(u)).
$$
The final term explains why a counter alone cannot compose.

## Exact transfer through copies and fixed addresses

Allow the [bit projections](../README.md) with arbitrary fixed addresses and optional polarity changes. Write $p(U)$ for the image of the active addresses of $U$. Let $A_p(U)$ consist of sites with two or more preimages in $U$. On a trace, $p$ erases fixed probes and maps each active one to its source site. Then
$$
R(p(h))=p(R(h))\cup A_p(S(h)),\qquad
A_{p\circ q}(U)=p(A_q(U))\cup A_p(q(U)).
$$
These are unions because the two sources of repeated use can overlap. An address occurring in a hundred separate copies adds at most one to replication.

Given an allowed physical support $U$ and a replication budget $r$, the **exact** worst value of $|R(p(h))|$ is
$$
\min\{|p(U)|,\; |A_p(U)|+r\}.
$$
The upper bound follows from the union. For equality probe every physical site once. Then probe one representative of each of up to $r$ further image sites outside $A_p(U)$, choosing as many as possible. As a result the optimal additive overhead, uniformly in $r$, is $|A_p(U)|$. A trace probing all sites once attains it.

[ReplicationTrace](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ReplicationTrace.lean) connects halting paths and finite lists. [ReplicationAlias](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ReplicationAlias.lean) and [ReplicationImage](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ReplicationImage.lean) prove the two transport identities. [ReplicationBudget](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ReplicationBudget.lean) proves the exact worst bound and [ReplicationObserve](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ReplicationObserve.lean) characterizes equivalence for all suffixes.

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.ReplicationObserve
lake env python3 -B ../../tools/witness-rigidity/replay.py ReplicationObserveAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/replication/observations.py
~~~

The control checks 1,260 capped profiles with thresholds zero through four, 65,536 word projections, 20,480 exact maxima and 13,824 compositions. The two sources of retesting overlap on 27,480 word projections, so adding their cardinalities can overstate the actual charge.

## Isolation selectors

Apply the [ordinary formula reduction](../README.md) with $v$ varying bits and $t=\lceil\log_2(100v)\rceil$. For every fixed $d$ and all sufficiently large even $v$, every arity $(8d+3)t\le N\le t^2$ admits a capacity of physical length $B\le6000vt^6$ with the following property.

Allow any list of up to $B^d$ filters fixed at those dimensions. Every deterministic selector returning any successful index on each satisfiable well-formed formula, with at most $\lfloor v/95\rfloor$ **different physical bit positions retested** on those inputs, requires more than $2^{\lfloor v/D\rfloor}$ states for an absolute positive integer $D$. A program may read the same header or data bit arbitrarily many times once that bit has been charged. The fraction refers to the number of varying bits, with a polylogarithmic loss compared with physical length.

For the proof use the formula template with dummy $d_0$ and edge labels. Each source bit controls one data address, so $A_p(U)$ is empty. Fixed probes disappear when pulling the selector back, and the set of retested input bits can only shrink. Every successful output on the template tells us the independence answer through membership of $d_0$ in the selected filter. Relabel terminals accordingly. All formula instances used in this argument contain the dummy solution. The [state-preserving simulation](../README.md) already handles cycles of fixed probes.

More generally, on any template admitting such a decoder, the exact charge on an accepting trace $h$ is $|p(R(h))\cup A_p(S(h))|$. Only the positive source words need the charge bound. Requiring a budget on all satisfiable formulas is one sufficient condition.

[ReplicationTransfer](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ReplicationTransfer.lean) proves the simulation bound, [ReplicationSelection](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ReplicationSelection.lean) instantiates the isolation relation, and [ReplicationPrefix](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ReplicationPrefix.lean) proves the physical length theorem for every polynomial list bound.

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.ReplicationPrefix
lake env python3 -B ../../tools/witness-rigidity/replay.py ReplicationPrefixAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/replication/selection.py
~~~

On the two-edge template the control uses a list containing the full set and every singleton except the dummy. It checks every nonempty row for coverage and executes selectors tailored to individual templates. It parses every physical formula on every possible assignment. Among 14,336 runs the number of retested positions drops strictly on 7,168, at least one source coordinate is skipped on 12,544, and 6,720 incur several extra probes while retesting just one source position.
