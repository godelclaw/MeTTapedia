# Revising a maximal agreement

Keeping everything the two populations already share can give the **smallest** inclusion-maximal [agreement by deletion](../agreement-repair). Here the least and greatest maximal retentions are unique. There is also an exact cost for getting from one to the other while preserving agreement after every edit.

## The instance

Use the [three readings on layers](../layer-transport) with layers $0,\ldots,n$ for $n\ge1$. There are six states per layer, three on each side. Any two readings identify the state. Each label occurs on two or three states.

Set $D=3(2^{n+1}-1)$, $M=D+3$ and $c=1/M$. The first list contains $2^i$ copies of each state on side zero of layer $i$, plus one copy at each of the three opposite states on layer zero. Reverse the sides in the second list. Normalize each list by $M$.

A retention consists of two subpopulations of equal mass with equal distributions under **each** reading. They can use separate matchings. A retention is maximal when neither side can be enlarged without decreasing some entry or violating these conditions.

## The entire maximal set

For $0\le t\le c$, retain on each side

* $2^i t$ at each state on its own side in layer $i$,
* an additional $c-t$ at **all six** bottom states.

This segment consists of exactly the maximal retentions. Its mass per population is $Dt+6(c-t)$. Every feasible retention is dominated by a point of the segment.

| Choice | Mass retained | Mass discarded |
| --- | ---: | ---: |
| Keep the pointwise minimum, $t=0$ | $2^{-n}$ | $1-2^{-n}$ |
| Maximize the retained mass, $t=c$ | $1-2^{-(n+1)}$ | $2^{-(n+1)}$ |

The ratio of discarded masses is $2^{n+1}-2$. Both choices are maximal even if fractional additions are allowed.

To see why, subtract the two retentions. The signed difference has zero sum on each label. The first two readings force a constant magnitude with opposite signs in each layer. The third doubles the signed coefficient between layers. The upper layers have disjoint support, so the coefficient $t$ at the bottom is nonnegative. At any state with room on both sides, adding the same amount to both preserves agreement. Filling every such state gives exactly the point of the segment at $t$.

## Exact edit budget

Replicate each input list $k\ge1$ times. Keep integer numbers of entries. One step may add or remove a total of at most $B$ entries across both populations, within the original inventories. Replacing an entry costs two. Each intermediate pair must agree exactly, even if it is **not maximal**. Idle steps are allowed.

There is a history of $h$ steps from the pointwise minimum to the optimum precisely when

$$
k \le h\left\lfloor\frac{B}{2D}\right\rfloor.
$$

In integer units the bottom coefficient goes from zero to $k$. Any change by $j$ forces at least $2D|j|$ edits by the triangle inequality on signed differences. Moving along the segment attains this bound at every scale. Detours and backtracking cannot improve the deadline.

On 120 states, $n=19$. The pointwise minimum retains six entries out of 3,145,728. The optimum discards only three. Even after arbitrary replication, some step must touch at least 6,291,450 entries. This counts changed occurrences. A compressed representation can describe a large move in few bits. The theorem gives no running time lower bound for such a representation.

## Checks and precedents

[Diaconis and Sturmfels](https://www.math.ucdavis.edu/~deloera/MISC/LA-BIBLIO/trunk/Diaconis/Diaconis8.pdf#page=16) relate connectivity under integer moves to Markov bases. [De Loera and Onn](https://www.math.ucdavis.edu/~deloera/researchsummary/markovarecomplicated.pdf#page=3) give complicated moves in three-way tables. Here the constraints equate the readings of two variable sublists within upper bounds. The calculation identifies the entire maximal segment and the sharp deadline between its endpoints.

The [independent check](checks.py) enumerates retained count vectors directly and matches their label histograms. It finds 65, 794 and 65 feasible pairs for $(n,k)=(1,1),(1,2),(2,1)$ and checks shortest paths at all distinct edge costs. It also checks segment distances through 21 layers.

The [Lean audit](../../DiagonalRepairAudit.lean) covers the [DiagonalRepair modules](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity). Main results are `greedy`, `maximal_iff`, `dominates`, `optimum`, `ratio`, `movement_lower`, `on_segment`, `binary`, `run_iff` and `possible`. From the Lean project run

```sh
lake build Mettapedia.Combinatorics.WitnessRigidity.DiagonalRepairHistory
lake env python3 -B ../../tools/witness-rigidity/replay.py DiagonalRepairAudit
python3 -B ../../tools/witness-rigidity/compatible/diagonal-repair/checks.py
```
