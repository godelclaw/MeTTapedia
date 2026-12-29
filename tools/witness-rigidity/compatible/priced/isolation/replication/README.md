# Repeated variables in accepting computations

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
