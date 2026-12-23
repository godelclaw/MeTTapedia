# Three readings can force exponentially many repetitions

There are three readings on $6(n+1)$ states with the following properties.

* Every observation cell has size two or three. Any two readings determine the state.
* Individual observation laws agree across two disjoint populations. An observer-specific plan can always agree perfectly. A plan chosen in advance has minimum total disagreement **two**, the largest possible saving from learning the observer first.
* Up to exchanging sides, there is exactly one maximizing pair of populations. Each has $3(n+1)$ positive states. As a list of equally weighted entries each population needs at least

$$
D_n = 3(2^{n+1}-1)
$$

entries, counting repetitions. A length $m>0$ works exactly when $D_n$ divides $m$. No uniform subset works for $n>0$, even if the other population may use real weights.

For example, 120 states correspond to $n=19$. The maximizing lists each require 3,145,725 entries. The probabilities themselves have a short description. This is a lower bound for unweighted lists, with no exponential time or bit-complexity conclusion.

## Why the weights double

A state consists of a layer $l=0,\ldots,n$, a side and a slot $x=0,1,2$. The first two readings pair left slot $x$ with right slot $x+1$ and $x+2$ modulo three, respectively, in the same layer. Their six edges form a cycle. If the two populations have identical individual reading laws, their signed difference on this layer must be a constant $a_l$ on the left and $-a_l$ on the right.

The third reading groups slots zero and one of layer $l$ with slot two of the **opposite** side at layer $l+1$. Make such a cell in each direction for every adjacent pair of layers. Pair the unused bottom and top slots with their exact counterparts across the two sides. Agreement on a three-state cell now says

$$
2a_l-a_{l+1}=0.
$$

This describes the entire kernel, including for signed arrays. For probability laws, full saving forces disjoint supports by the [general equality criterion](../forest-transport). Normalization gives mass $2^l/D_n$ at each slot of the appropriate side. A bottom slot alone forces divisibility by $D_n$.

With [only pair cells](../paired-transport), whenever the full saving is possible, uniform subsets already realize it. Here the third reading introduces three-state cells and a change in the required precision.

## Exact price at shorter sample budgets

For laws $p,q$, let $P$ denote the minimum total disagreement of a common plan minus the sum of the three individual minima. For each $0\le k<n$,

$$
\max_{1\le m\le D_k}\ \max_{p,q\;\mathrm{from\ lists\ of\ length}\ m} P
= 2-\frac1{D_k}.
$$

Truncate the geometric progression to the upper $k+1$ layers and normalize it there. The first two readings still agree. Only one shipment has to disagree for the third reading, across the cut just below the retained layers.

The converse uses a more general statement. For **any** finite system of $h\ge2$ readings, even on different source and target spaces, a pair of empirical laws of common length $m$ either attains $h-1$ or loses at least $1/m$ from that bound. A nonzero marginal discrepancy costs at least one unit of the sample. If all individual laws agree but a positive pair agrees twice, reserve one shipment on that pair and match the remaining mass perfectly on one of those readings. This also loses at least one unit from the maximum. These two alternatives exhaust the obstructions.

## Checks and background

Three-way transportation tables can have rich arithmetic. See [De Loera and Onn](https://www.math.ucdavis.edu/~deloera/researchsummary/universalitytransportation.pdf#page=1) for universality with prescribed two-dimensional margins. The constraints here are equality of one-reading laws on an explicit sparse support. We prove the recurrence, uniqueness and finite sample bounds directly, without claiming priority for the general phenomenon.

The [independent check](checks.py) computes the exact rational rank of each incidence matrix through 21 layers. It checks every truncation, cell size and pairwise projection. For one through three layers it enumerates all unordered pairs of lists as multisets up to length three and prices common assignments by permutations. With three entries and more than one layer the peak is $5/3$.

See the [Lean audit](../../LayerTransportAudit.lean) and [LayerTransport modules](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity). Main results are `cells`, `identify`, `kernel`, `only`, `precision`, `realizable`, `no_uniform`, `top_gap` and `best_shorter`. From the Lean project run

```sh
lake build Mettapedia.Combinatorics.WitnessRigidity.LayerTransportCells
lake env python3 -B ../../tools/witness-rigidity/replay.py LayerTransportAudit
python3 -B ../../tools/witness-rigidity/compatible/layer-transport/checks.py
```
