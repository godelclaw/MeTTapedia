# Capped binary arrays from a schedule of groups

A binary array has strength two if each pair of distinct columns displays all four patterns. Its rows have cap $u$ if each row has at most $u$ ones. Write $M(n,u)$ for the minimum number of rows on $n$ columns and $C(n,u)$ for the minimum when only pattern $11$ is required.

## A finite bound

Use a [schedule](../design/README.md#a-schedule-of-two-roles) with $P$ groups and $J$ blocks. Each block contains $b$ core groups and $r$ outer groups. Each group is outer in $rL$ blocks. Choose a [grid](../plane/README.md) of order $s$ with $b$ slopes whose pairwise differences are units. Write $A$ for the number of $m$-point sets meeting all $bs$ lines. Suppose

$$
2\le n\le PT,\quad 2\le T\le sw,\quad
2\le t,\quad T\le t\lfloor u/2\rfloor,\quad T\le A^{rL},
$$
$$
s^2bw+r(T+s^2)m\le s^2 u.
$$

Then
$$
M(n,u)\ \le\ Js^2+P\binom t2+1.
$$

When $r=0$, one can instead omit the point sets, drop the condition $T\le A^{rL}$, require only $bw\le u$ for the load and get $C(n,u)\le Js^2+P\binom t2$. The pair-only result allows $T<2$.

## Why the same rows suffice

Start with $T$ columns per group. Give each block a grid of $s^2$ rows, indexed by points.

* **Core groups.** Assign the $b$ groups distinct slopes in that block. Each column selects the points on one line of its group's slope. Distribute the intercepts with at most $w$ copies of any value. Only one line of a given slope passes through a point, so these columns contribute at most $bw$ ones there.
* **Outer groups.** For each group take $T$ distinct [balanced tuples](../plane/README.md#balancing-every-coordinate-at-once) of covers, indexed by the blocks in which the group is outer. A column selects the points in the corresponding coordinate. The contribution at a point is at most $(T+s^2)m/s^2$ per outer group.
* **Internal pairs.** Inside each group take $t$ chunks of size at most $\lfloor u/2\rfloor$, allowing empty chunks. Add the unions of every pair of chunks as rows supported on that group alone.

Every two groups meet in a block with at least one core role. Distinct slopes intersect, and a point cover meets every line. This supplies $11$ across groups. The internal rows give $11$ inside each group. When $T\ge2$ they also put each column in a row containing no column of another group. Within a group two different tuples have a differing coordinate. Equal cardinality of its two covers gives both directed differences. Finally add one empty row for $00$ and restrict to any $n$ columns, merging duplicate rows.

## Verification

* [ArrayAssemblyLayer](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayAssemblyLayer.lean) and [ArrayAssemblyRows](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayAssemblyRows.lean) prove `layer_cap`, `intercepts` and `Data.row_cap`.
* [ArrayAssemblyEntries](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayAssemblyEntries.lean) and [ArrayAssemblyPlanes](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayAssemblyPlanes.lean) prove `Data.intersection`, `Data.cross` and `Data.diff`.
* [ArrayAssemblyInternal](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayAssemblyInternal.lean) and [ArrayAssemblyCover](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayAssemblyCover.lean) combine the internal and plane tests in `Data.combine`.
* [ArrayAssemblyTrim](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayAssemblyTrim.lean), [ArrayAssemblyPrepare](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayAssemblyPrepare.lean) and [ArrayAssemblyFinite](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayAssemblyFinite.lean) give `trimmed`, `prepare`, `finite_array` and `finite_pairs`.

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.ArrayAssemblyFinite
lake env python3 -B ../../tools/witness-rigidity/replay.py ArrayAssemblyFiniteAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/assembly/compile.py
~~~

[Declaration audit](../../../../ArrayAssemblyFiniteAudit.lean) · [Independent construction](compile.py)

Two triangle starters on 13 groups give a test with two core roles and one outer role per block. The test checks all four patterns on 2,001,623 column pairs across three arrays. The largest uses 1,703 columns and 729 rows with cap 86. Giving both core groups the same direction loses a specific $11$. Duplicating a tuple at the same intercept and in the same chunk loses the directed differences.
