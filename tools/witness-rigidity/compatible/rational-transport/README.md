# Which population pairs are indispensable?

Fix finite left and right state spaces $X,Y$ and $k\ge1$ observers. Each test supplies two probability laws $p,q$. For a real array $a$, let $W_a(p,q)$ be the minimum cost of a joint distribution with these marginals. Consider the score

$$
G(p,q)=W_c(p,q)-\sum_{i=1}^k W_{d_i}(p,q).
$$

A **complete** suite includes a test at least as good as any proposed test, for every choice of the $k+1$ arrays. Setting $c=\sum_i d_i$ measures the cost of committing to a single plan before learning which observer will judge it. The theorem allows the common price $c$ to vary independently, and even allows negative entries.

A pair is **pinned** if there exist $k$ categorical readings of the disjoint union of the two spaces such that this is the unique pair of laws giving the same distribution of each reading on both sides. A reading can have many labels. The comparison of two labels has just two outcomes.

## Exact characterization

The following properties of a suite are equivalent.

1. It is complete for all real arrays.
2. Whenever some pair of laws agrees on each of $k$ readings, some test in the suite agrees on each of those same readings.
3. It contains every pinned pair.

Thus there is a unique least complete suite among pairs of probability laws. It is finite. Every score attains its maximum there. Necessity uses only $c=0$ and $d_i$ charging one unit for distinct labels and zero for equal labels. For a pinned pair these prices give a unique maximizer of value zero. When the common price is constrained to be the sum of the others, sufficiency still follows. The necessity argument uses the freedom to set it independently.

### Precision and support

Let $N=|X|+|Y|$. Every pinned pair can be written as two equally weighted lists of the same length

$$
1\le m\le \min(k+1,N)^N.
$$

Moreover, start with any test and any chosen optimal plan for each $d_i$. One can find a pinned test with at least the same score and no new positive states. It admits optimal individual plans using **only edges of the respective original plans**, with probabilities in multiples of $1/m$ for a common $m$ within the same bound. Each new plan remains optimal for every price the corresponding old plan optimized.

For three observers the [geometric family](../layer-transport) requires $3(2^{n+1}-1)$ entries on each side for spaces of $6(n+1)$ states each. Both orientations of the maximizing pair are mandatory. Exponential list length can therefore be necessary, and a single exponential suffices at fixed $k$. The bases need not coincide. The length of an unweighted list can be exponentially larger than the bit length of its multiplicities.

## How the proof works

1. **Keep the plans.** Along with the laws, retain $k$ plans with those marginals. The optimized common cost is convex under mixing because two optimal common plans can be mixed. Subtract the *realized* costs of the retained plans, which are linear. This auxiliary score agrees with $G$ at individually optimal plans and is always at most $G$.
2. **Remove freedom.** Any nonzero signed motion through the positive edges preserving normalization and common marginals across plans can be followed both ways until an edge vanishes. The common marginals may move together. The original family is a convex combination of the two smaller families, so one endpoint preserves or improves the score. Support decreases strictly. A plan with smaller support inherits optimality, since an improvement could otherwise be inserted at small positive scale in the original plan.
3. **Read the components.** Orient edges from left to right. In one plan the possible signed changes of its boundary are exactly the vectors summing to zero on every connected component, including isolated vertices. To see the reverse implication, transfer each vertex's discrepancy to a representative of its component. If two normalized population pairs agree on all component labels, their difference therefore lifts to a motion simultaneously in all plans. Rigidity forces equality.
4. **Clear denominators.** Apply one equation per component to the vector $(p,-q)$, plus one normalization row. The columns have full rank, entries are zero or one, and each column has at most $k+1$ ones. Select a nonsingular square subsystem. The absolute determinant is bounded by the product of column sums by expanding over permutations and then all functions. The adjugate clears all coordinates at once. Each active edge is a bridge, since routing around it would yield a motion with fixed boundary. Its weight is the imbalance across the cut exposed by its removal, so no additional denominator is needed for plans.

The support-forest criterion for a single transportation polytope is classical. See [De Loera and Kim on transportation polytopes](https://juillet.perso.math.cnrs.fr/gtto/PolyTrans.pdf#page=5). The simultaneous statement uses one family of component partitions and one shared denominator. No priority claim is intended.

## Independent checks

The [integer check](checks.py) compares two enumerations. One lists systems of categorical partitions and solves their balance equations. The other works directly in the plan entries, imposing only equality of marginals and testing whether the positive solution is unique up to scale. It drops supports that already have too many columns for the available rank. Both methods give the same suites.

| Spaces | Observers | Least suite size | Counts by least list length $1,2,3,4$ |
|---|---:|---:|---|
| 2 by 3 | 1 | 6 | 6, 0, 0, 0 |
| 2 by 3 | 2 | 9 | 6, 3, 0, 0 |
| 2 by 3 | 3 | 11 | 6, 3, 2, 0 |
| 3 by 3 | 1 | 9 | 9, 0, 0, 0 |
| 3 by 3 | 2 | 19 | 9, 9, 1, 0 |
| 3 by 3 | 3 | 40 | 9, 9, 13, 9 |

For 200 signed price families on 2 by 3 states, the 11 tests also give exactly the same maximum as all 749 pairs of count vectors of common length one through seven.

See the [Lean audit](../../RationalTransportAudit.lean) and [RationalTransport modules](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity). Main results are `family_induction`, `routes_iff`, `Rigid.precision`, `witnesses`, `complete_iff`, `categorical_iff`, `finite_suite`, `maximum`, `mandatory` and `exponential`. From the Lean project run

```sh
lake build Mettapedia.Combinatorics.WitnessRigidity.RationalTransportLayers
lake env python3 -B ../../tools/witness-rigidity/replay.py RationalTransportAudit
python3 -B ../../tools/witness-rigidity/compatible/rational-transport/checks.py
```
