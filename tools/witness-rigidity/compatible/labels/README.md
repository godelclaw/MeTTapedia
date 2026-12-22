# When do the labels have enough room?

Take all sign words of length $m$. Assign a public label to each word, before knowing the data to be recovered. Within label $j$ the decoder may use a polynomial over $\mathbb F_3$ of degree at most $d_j$ in the signs. The decoder must be able to reproduce **every** table of trit values on the words bearing that label. How many words can the labels serve together?

**The sum of their individual capacities is the exact test.** With at most $q_j$ words allowed in label $j$, the required assignment exists exactly when
$$
2^m \le \sum_j \min\left(q_j,\ \sum_{i=0}^{d_j}\binom mi\right).
$$
If the quotas add to $2^m$, they are all attained. With $a$ additional unrestricted trits, replace $2^m$ by $2^m3^a$ and each binomial sum by
$$
V(m,a,d_j)=\sum_{i=0}^{d_j}[T^i]\,(1+T)^m(1+T+T^2)^a.
$$

For example, the 16 sign words on four sites can be partitioned into classes of sizes 11 and 5, with quadratic interpolation in the first and affine interpolation in the second. It matters that we get to choose the classes. The data can then change arbitrarily without moving a single word.

The statements in Lean are [Complete.quotas and Complete.prescribe](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/RadoBox.lean), applied to [signs and box](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/RadoMixed.lean). The one-degree case is `sign_cost`.

## What this tells us about quadratic equations

The [measurement bound](../measure) turns $r$ linear readings at an accepted point into its point indicator, a polynomial of degree at most $2r$ within its class. Sums of indicators interpolate arbitrary data. The theorem above proves that **degree and class size alone lose no further factor** on a complete grid. A stronger measurement inequality must use some additional property. Candidate properties include the factorization of these indicators and the common equations from which all their readings arise. A particular graph of witness choices can also be a proper subset of the full mixed grid.

Here is a strict separation. Any seven of the eight sign words on three sites admit arbitrary quadratic interpolation. The seven squarefree monomials of degree at most two are independent. The only constraint on the eight values is that their alternating sum vanishes. Its coefficients are all nonzero, so the omitted value can enforce the constraint.

One ternary linear reading per point cannot isolate seven words, even if each point gets a different reading. Let $y$ be the missing word and $x$ differ from it in two positions. A putative indicator for $x$ is $1-L(s-x)^2$. It vanishes on all six other present words. But $x$ and $y$ have the same sign in the alternating sum. The value at $y$ must be $-1$, whereas the displayed indicator only takes values zero and one. The independent enumeration gives the following maxima.

| Sites | One linear reading per point | Arbitrary quadratic indicators |
|---:|---:|---:|
| 1 | 2 | 2 |
| 2 | 4 | 4 |
| 3 | 6 | 7 |
| 4 | 10 | 11 |

This distinction concerns local isolation. An interpolating partition need not arise from any quadratic projection. In particular it does not construct witnesses for the [OpenGoat problem](https://opengoat.com/c/pnp/t/bc4708d0085543ff8b643573a64009fc47355fb1824a7334ad85d9600a9d9f58).

## The general law

There are finitely many items and labels. For each item $i$ and label $j$, the available vectors form an arbitrary set $A_j(i)$ in a finite-dimensional vector space for that label. All spaces use the same field. We must choose one label and one available vector per item, with the selected vectors independent within each label.

For a set $S$ of items let $r_j(S)$ be the dimension spanned by the offers of label $j$ over $S$. The [exact quota criterion](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/RadoQuota.lean) is
$$
|S| \le \sum_j \min(q_j,r_j(S)) \qquad\text{for every } S.
$$

The proof specializes classical independent transversal and matroid partition theory. See [Rado, A theorem on independence relations](https://doi.org/10.1093/qmath/os-13.1.83) and [Edmonds, Minimum partition of a matroid into independent subsets](https://www.nist.gov/nist-research-library/journal-research-volume-69b). The Lean development derives the required results directly from finite-dimensional linear algebra.

1. With one label and no quota, suppose every set has rank at least its size. Call a set tight if equality holds. Submodularity makes tight sets closed under union. For any item $i$, take the largest tight set $S$ omitting it. [An offered vector for $i$ extends to a full solution precisely when it lies outside the span of $S$.](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/RadoSelection.lean) Freezing such a vector preserves all rank inequalities. Repeating proves existence.
2. Embed each label in a separate summand. To cap the number of items at $q_j$ in a space of dimension $D_j$, reserve $\max(0,D_j-q_j)$ auxiliary items restricted to that label. Each can choose any vector there. A subset containing any auxiliary item of that label already spans its entire summand. Applying the first step yields sufficiency. Necessity follows by counting the independent choices in each class.
3. Suppose for each $j$ the symmetries preserving its rank function act transitively on the items. The symmetries can differ from label to label. Writing $X$ for all items, we have $|X|r_j(S)\ge |S|r_j(X)$. To see this, maximize $|S|r_j(X)-|X|r_j(S)$. The maximizers are closed under union by submodularity. Their union is invariant, so is empty or full, and both give zero. This [density inequality](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/RadoDensity.lean) survives capping each rank and summing. The single test at $X$ suffices.
4. For a space of functions use the evaluation at $i$ as the only offer. Independent evaluations mean arbitrary data extend, by linear duality. On a complete grid, all reduced monomials together span every function and their count equals the grid size. Hence every degree truncation has the stated dimension. Sign changes and trit translations preserve degree and act transitively. The proof uses coordinate reflections on the trit factors.

The subset conditions matter outside the symmetric case. Give every label the same four rows, either $(e_1,e_1,e_2,e_2)$ or $(e_1,e_1,e_1,e_2)$ with $e_1,e_2$ independent. Both have total rank two. The first takes two labels, the second takes three. An observer retaining only the total rank loses the obstruction on the first three items. For a single prescribed choice the smallest example is two items with offers $\{e_1,e_2\}$ and $\{e_1\}$. Only the choice $e_2$ at the first item can be completed.

## Checks

[The Lean audit](../../RadoAudit.lean) covers the general proofs. From `lean/mettapedia` run

```sh
lake env python3 -B ../../tools/witness-rigidity/replay.py RadoAudit
```

From this directory run

```sh
python3 -B checks.py
python3 -B ../kernels/export.py labels > Labels.lean
```

[The independent calculation](checks.py) enumerates 50,653 families of three offers of at most two vectors in $\mathbb F_2^3$, including zero and empty offers. It checks all 201,474 prescribed choices in the feasible families, 6,400 small quota cases, 506 exact interpolation splits on binary and ternary grids, and all one-reading subsets through four sites. The Mathlib-only export passed Lean 4.36.0 with Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
