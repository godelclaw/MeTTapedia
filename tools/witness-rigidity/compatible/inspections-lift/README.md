# Which joint laws of successful checks are possible?

Suppose there are $m$ named witnesses and $0\le k<m$. Each input determines a binary vector of successful checks. The two populations may have different laws on these vectors.

The following conditions are equivalent.

1. The populations give identical joint laws on every set of at most $k$ names.
2. There is a representation by records with independent auxiliary randomness in which all one-position deletions have identical laws, successes are locally replayable, and on every record of different probability **no group of at most $k$ successful traces covers the record**.

The representation can always use exactly $\binom{m}{k}$ positions and $\binom{m-1}{k}$ reads per name. One position is an entire reading, which may contain several bits. These numbers measure neither bit complexity nor running time.

## From actual verifiers to joint laws

Fix a list of at most $k$ names. Restrict the verifier to that list. Its number of successes ranges from zero to the list size. The [cover identity](../moments) and interpolation force the same probability that **all** listed names succeed. Inclusion-exclusion recovers the probabilities of arbitrary patterns of successes and failures. This part allows adaptive checks and only requires replay on successful traces.

## From joint laws to a representation

Label each position by a $k$-subset of names. A name reads the positions whose labels omit it. Use a uniformly random binary string of the prescribed parity over those positions to encode its answer, independently for each name. The strings can be generated with an input-independent random tape. A group of at most $k$ names misses the position of any $k$-set containing the group. Deleting the position labelled by $S$ leaves precisely the names in $S$ completely readable.

The more general theorem permits **any nonempty set of positions for each name**. For a region of the record, total variation between the two laws of what one sees there is exactly total variation between the laws of the names wholly readable in that region. A completed string determines its answer. For each incomplete string with different answers one can pair random tapes by changing a missing bit, preserving everything visible.

## Why these prices can be necessary

Take an input of positive probability with $M>k$ successful names and suppose every positive-probability input on the other side has at most $k$ successes. For each position, the checks avoiding it all survive together on some input on the other side. There are at most $k$ such successful checks.

Every $k$-set of the $M$ names must avoid a common position, so it must be exactly the set of successes avoiding that position. This embeds the entire incidence matrix of the construction into the traces at this **one** input. In particular,

* at least $\binom{M}{k}$ positions are required,
* each of the $M$ checks reads at least $\binom{M-1}{k}$ positions,
* any $j$ of the successful traces share at least $\binom{M-j}{k}$ positions.

At equality in total length, a bijection identifies the entire incidence matrix up to renaming the positions. This holds even with adaptive choice of the next reading. It leaves the algorithms at other inputs and the alphabet of the readings unrestricted.

More generally, an opposing bound of $b$ gives $\binom{M}{k}\le n\binom{b}{k}$ on records of different probability. If every successful check reads at most $r$ out of $n$ positions, then $n(M-b)\le Mr$ even without the cover hypothesis. In particular, if $b=k\ge2$ and $kr<n$, one must have $M\le k+1$. Counting joint covers and counting raw reads therefore impose different restrictions.

## A sharp example

Use six names with $k=2$. On the left give each singleton success set probability $4/25$ and the full set probability $1/25$. On the right give each pair probability $1/25$ and the empty set probability $10/25$. Each single name has success probability $5/25$ and each pair joint probability $1/25$ on both sides. The probability of any success differs by $2/5$, attaining the [moment bound](../approximation). Both costs are necessary and sufficient, with fifteen positions and ten per check. Any two checks on the full-success record must share at least six positions.

The ingredients are elementary parity, inclusion-exclusion, and covering designs. The representation theorem ties the laws directly to the verifier traces. Auxiliary randomness can be large. In particular, the construction makes no assertion about efficient search from a succinct description of the laws.

The [independent check](checks.py) enumerates parity strings through four names, testing 12,302 assignment pairs with regions, and checks all 64 intersections in the six-name example.

The [audit](../../InspectionLiftAudit.lean) lists the [Lean results](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity) under `InspectionLift`. See `interchange`, `region`, `realize`, `small_iff`, `required`, `representation`, `capacity_bound`, `rigid`, `conjunction`, `prices`, `optimal` and `narrow_counts`. From the Lean project directory run

```sh
lake build Mettapedia.Combinatorics.WitnessRigidity.InspectionLiftTraffic
lake env python3 -B ../../tools/witness-rigidity/replay.py InspectionLiftAudit
python3 -B ../../tools/witness-rigidity/compatible/inspections-lift/checks.py
```
