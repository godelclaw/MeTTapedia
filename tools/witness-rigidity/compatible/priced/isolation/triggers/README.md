# Singleton intersections and local tests

We want a common satisfying assignment $d$ and a separate group of assignment bits for each edge of a graph. On a given input some edges are enabled. A single intersection on an enabled edge will certify the presence of a second satisfying assignment. The question is how often an arbitrary filter containing $d$ can miss such certificates.

## Settings and missed labels

Let $E$ be any finite set of labels. Give each label $r$ sites, so $n=r|E|$. A setting assigns one of three values to each site, designating membership in $A$, membership in $d$, or neither. Identify words with subsets. For a fixed column $F\subseteq 2^{[n]}$, put $B_F=\varnothing$ if $d\notin F$. Otherwise a label $e$ belongs to $B_F$ exactly when there is no $y\in F$ with $A\cap y$ consisting of a single site belonging to $e$. Any such $y$ differs from $d$.

For a uniform setting and every $U\subseteq E$,
$$
\Pr[U\subseteq B_F]\le (2/3)^{r|U|}.
$$
For the full column this is equality simultaneously for all $U$. A label is then missed precisely when none of its sites is in $A$.

### Disjoint pairs

Use the [Kaibel–Weltge argument](https://arxiv.org/abs/1307.3543) on the $r|U|$ tested sites. For nonempty $U$, take any two settings $(A,d),(A',d')$ counted by the event. Since $d'\in F$, the intersection $A\cap d'$ cannot be a singleton at a tested site. There is no requirement on singletons elsewhere.

For clarity, fix a tested coordinate. Drop it and cover the original family by two parts, one for each color. A part keeps every word of that color and every neutral word whose lift to that color is absent. Dropping is injective on each part. Every neutral word belongs to at least one part since the two colored lifts together would give a forbidden singleton. Inside a part no cross can meet at the dropped site, so the remaining restrictions survive. Iteration gives at most $2^{r|U|}3^{n-r|U|}$ settings. [CSLib Frontier](https://www.cslib.io/cslib-frontier/CslibFrontier/Computability/Communication/Nondeterministic/UniqueDisjointness.html) also formalizes unique disjointness. Here the subset of tested sites matters for combining costs.

### Simultaneous choice

At arbitrary nonnegative integer weights $w_e$, expansion over $U$ gives
$$
\sum_{(A,d)}\prod_{e\in B_F}(1+w_e)
\le \prod_{e\in E}(3^r+w_e2^r).
$$
Hence for any $K$ preassigned columns there is a **single setting** with fewer than $g$ misses per column if
$$
K(3^r+w2^r)^{|E|}<3^n(1+w)^g.
$$
This follows by summing the inequality over columns. One use is $m,L\ge1$, $|E|\le 2Lm$, $K\le 2^{2m}$. With $w=1$ it suffices to take
$$
r=2\lceil\log_2(4L)\rceil,\qquad g=4m.
$$
Indeed $(2/3)^r\le1/(4L)$ and $(1+1/(4L))^{2L}\le2$. Thus when $m$ is a fixed fraction of the label count the number of copies can be constant. The mask and center can be chosen after all columns, and **the missed labels can be different in every column**.

There is also a limitation with the groups fixed in advance. For any prescribed $g$ labels use all $2^{rg}$ columns fixing the bits in their groups. Every $d$ belongs to one of these columns. No word in that column can meet $A$ at any of the prescribed sites. This obstructs even a test permitting multiple hits inside those groups.

### Verification

* [TriggerParts](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TriggerParts.lean) and [TriggerAvoid](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TriggerAvoid.lean) prove the two-part count. [TriggerMasks](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TriggerMasks.lean) applies it to selected groups.
* [TriggerMoment](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TriggerMoment.lean) proves `weighted` and `room`. [TriggerCopies](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TriggerCopies.lean) gives `simultaneous`, and [TriggerObstruction](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TriggerObstruction.lean) proves the fixed-group limitation.

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.TriggerObstruction
lake env python3 -B ../../tools/witness-rigidity/replay.py TriggerObstructionAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/triggers/census.py
~~~

[Declaration audit](../../../../TriggerObstructionAudit.lean) · [Independent check](census.py)

The control exhausts all columns and all settings for $(|E|,r)=(1,4),(2,2),(3,1),(4,1)$. It compares every subset bound, evaluates the weighted sum for weights $1,\ldots,|E|$, and records the largest counts with at least $g$ misses. For four singleton groups these maxima are $80,72,48,16$ out of 81, respectively for $g=1,2,3,4$.
