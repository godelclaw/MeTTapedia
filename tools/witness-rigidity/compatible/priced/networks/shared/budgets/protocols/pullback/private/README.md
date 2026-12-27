# Counting private witnesses across a shared proof

For the [permutation query](../) on $k\ge3$ letters, any binary one-comparison refutation has at least
$$
2k^2-1+\lfloor k/2\rfloor
$$
lines, counting the $k^2$ initial constraints. Earlier lines can be reused without restriction. The exact support threshold for a single comparison to cover two complete answers is $k+1$. The full length optimum remains open. See [the Lean lower bound](../../../../../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PrivateCutQuery.lean) and [the sharp support threshold](../../../../../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PrivateCutExact.lean).

## A general penalty

Let there be $m$ initial constraints, each having at least one private input, meaning an input violating just this constraint. The private inputs of each constraint form its private set. The region of a proof line consists of the inputs violating it. A binary inference means the new region lies inside the union of two earlier regions. A proof with $n$ lines ends in the entire board.

Suppose that no region expressible by one comparison and covered by at most $w$ initial regions contains two complete private sets, where $1\le w\le m$. Then
$$
n\ge 2m-1+\lfloor w/2\rfloor.
$$
This uses only the restriction on the individual regions and binary entailment. Arbitrary local computation and overlapping intermediate regions are allowed.

To prove this, first expand the last line backwards until all remaining indices are less than $r=m+w-1$. Use one copy of each live index. This frontier $S$ covers the board and has at most $1+n-r$ members. The [ordinary counting bound](../) gives $n\ge2m-1$, so $r\le n$. Every line before $r$ can be covered by at most $w$ source violations by the same expansion applied to its own prefix.

For any covering frontier before $r$, let $U(S)$ be the set of constraints whose private inputs meet just **one** live region. That region must contain the entire private set. Therefore $|U(S)|\le|S|$. Consider the potential
$$
|S|+|U(S)|.
$$
Expand one live index into its set of parents $P$. Let $d$ parents already be present among the other live indices. The frontier size rises by $|P|-1-d$. Any newly unique owner must be one of those $d$ parents. Indeed, if the sole owner is a new parent, all other old indices miss the private set, so the expanded index was already its sole owner. If it is an unchanged nonparent, both parents miss the private set, hence so did the expanded region. Each already present parent can account for at most one new unique ownership.

Thus the potential increases by at most $|P|-1\le1$ per expansion. This is the step that handles sharing. At the initial constraints the potential is $2m$ since all are required and all have private inputs. The remaining $r-m$ available expansions give
$$
2m\le 2(1+n-r)+r-m.
$$
Rearranging gives the claim. In Lean, `alone.promote`, `lost` and `potential` handle an expansion, `delay` counts across the cut, and `resist.bound` applies the support hypothesis.

## Why the query requires exactly $k+1$ initial regions

A row is a permutation, a column an endpoint on either side, and the answer is the matching edge at the endpoint. Write $T_i$ for the answer rectangle of edge $i$. They partition the board.

Let $S$ be a set of at most $k$ edges containing $i,j$ distinct. We can choose a row matching $i$ and an endpoint of $j$ where the answer is outside $S$. To see this, write $i=(a,b)$ and $j=(c,d)$.

* If the edges share their left endpoint, at the right endpoint $d$ there are $k-1$ possible edges compatible with $i$, in addition to the two distinct edges $i,j$ in $S$. One possible edge must be absent. Shared right endpoints work symmetrically.
* If the endpoints are disjoint, at left endpoint $c$ there are $k-1$ possible edges compatible with $i$. These, $i$ itself, and an edge $(u,d)$ with $u\notin\{a,c\}$ make $k+1$ distinct edges. A missing one among the possible edges yields the required row and column. Two assignments with distinct left and right endpoints extend to a permutation by swaps.

Exchange $i,j$ and repeat. This gives a pair of rows and a pair of columns with one diagonal in $T_i,T_j$ and the other outside the whole union over $S$. A single comparison rejecting both rectangles and accepting outside the union would contradict the nested-row property. This proves resistance for $w=k$.

Conversely choose $i=(a,b),j=(a,d)$ with $b\ne d$. Use all $k$ edges ending at $b$ and also $j$. For rows matching $i$, reject just the endpoints of $i$. For rows matching $j$, reject both endpoints of $j$ and the right endpoint $b$. Reject nothing on the other rows. These three row sets are nested, and every rejection belongs to one of the $k+1$ source rectangles. This is one comparison containing both whole answer sets.

## Checks and scope

The region model is the complement of the semantic comparison proof of [Fleming et al.](https://arxiv.org/pdf/1703.02469), with an arbitrary finite product board. The private sets are the witnesses to irredundancy in a cover. Here their unique ownership on an intermediate frontier supplies an additional charge even when the proof is a directed acyclic graph. The bound is additive above the binary counting bound. It gives no unrestricted circuit lower bound.

From the Lean project directory run

```sh
lake build Mettapedia.Combinatorics.WitnessRigidity.PrivateCutExact
lake env python3 -B ../../tools/witness-rigidity/replay.py PrivateCutAudit
```

From this directory run `python3 -B check.py`. The control fixes an order on the required columns and takes the shortest prefix covering each row's required cells. Enumerating all such orders minimizes support because nested rows are prefixes in a common order, and columns outside the required ones can be deleted. All pairs are checked for $k=3,4$, then the three incidence types through $k=7$. The measured minima are $k+1$ with a shared endpoint and $2k-2$ with disjoint endpoints. The latter is a finite observation here. The potential check includes 46,484 valid transitions and finds 18 violations after dropping the restriction on whole private sets.
