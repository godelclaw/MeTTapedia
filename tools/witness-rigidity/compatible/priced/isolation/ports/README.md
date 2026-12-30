# Private continuations in overlapping coordinate systems

A filter can isolate a center on many different inputs. Counting those inputs separately can cost an exponential factor. Here the number of inputs disappears from the estimate. The charge is for a collection of coordinate systems in which a large subset of the solutions can be varied freely.

## A bound for translated faces

A finite set $Y$ contains the possible centers. A chart has columns indexed by words $z\in L^A$ and rows indexed by $y\in Y$. The entry in position $(y,z)$ is $\phi_z(y)\in Y$. Each column must be a permutation. Rows may overlap or even coincide.

Fix a family $H$ of free coordinate sets and a reference symbol. Let $B$ be the number of words equal to the reference on some $S\in H$. Suppose that in each row, each occurrence of a point in $D\subseteq Y$ lies in a face with free coordinates in $H$ containing at most $r$ occurrences of points in $D$. The face may vary with the occurrence. Then

$$
|D|/|Y| \le r B/|L|^{|A|}
$$

for nonempty $Y,L$. The integer version `spread` allows any multiplier $m$ with $mB\le |L|^{|A|}$ and gives $m|D|\le r|Y|$.

* In one row, choose an occurrence and its face, and remove all remaining occurrences on that face. Repeat to exhaustion. Price the first chosen occurrence highest, the next lower, and so on. Its chosen face is private against all cheaper occurrences. This works for arbitrary relations and additive nonnegative masses in [PortLinePeeling](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PortLinePeeling.lean).
* The [ordered width theorem](../faces/README.md) in [PrivateWidth](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PrivateWidth.lean) bounds the number chosen by $B$. Each row has at most $r B$ occurrences.
* Each point occurs once per column. Summing by columns in [PortLineCharts](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PortLineCharts.lean) proves the estimate. Repeating the same injective row without covering each column uniformly can violate it.

## One center for the whole menu

Write $R(d,x,y)$ if $y$ is a solution on input $x$ at center $d$. For every input outside an allowed set, suppose some chart and some free set $S$ have this property for every row and column. The entire $S$-face through that entry consists of solutions when the entry itself is used as center. Here we also require each row to be injective.

Column $j$ of a fixed menu observes solutions via $e_j$, applies a filter $F_j$, and succeeds if the number of **distinct** passing observations lies in $[1,r_j]$. Suppose each observation in $F_j$ has at most $b_j$ preimages. For a fixed chart and filter take $D$ to be the centers that pass and admit some input certified by this chart with at most $b_j r_j$ passing solutions. Face occurrences in $D$ are distinct passing solutions, so the estimate applies. [PortLineExceptional](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PortLineExceptional.lean) and [PortLineMenu](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PortLineMenu.lean) implement the union bound.

Specifically take $|L|=256$. A free set of size $n$ on $a$ axes is large at level $\ell$ if $512n>3a+1536\ell$. For all such sets together $2^\ell B<256^a$. Indeed a uniform word matches the reference in a count $Z$ of mean $a/256$. Conditional on a set of density at least $2^{-\ell}$ the exponential moment at $\log(3/2)$ gives

$$
\frac13 \mathbb E[Z\mid\text{set}]\le \ell\log 2 + a/512 .
$$

This rules out a set of that density consisting entirely of words with $512Z>3a+1536\ell$. See [PortLineCost](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PortLineCost.lean) and [ReadProductLoss](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ReadProductLoss.lean).

With $c$ charts, $c\sum_j b_j r_j<2^\ell$ guarantees a common center. Every successful filter must contain its observation when it is the only solution. Every successful filter must exclude its observation on every input outside the allowed set. No restriction is imposed on the filter descriptions or on how many inputs each chart certifies.

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.PortLineMenu
lake env python3 -B ../../tools/witness-rigidity/replay.py PortLineMenuAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/ports/slices.py
~~~

The independent control enumerates 23,877 weighted instances on three rows and three tests. The ordered bound is attained 7,209 times. It checks 14,880 chart and face configurations and gives a counterexample without the column condition. [Declaration audit](../../../../PortLineMenuAudit.lean)
