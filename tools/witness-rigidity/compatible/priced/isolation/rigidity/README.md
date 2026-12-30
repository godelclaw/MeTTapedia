# Extremal families of disjoint pairs

A ternary word is a pair $(A,D)$ of disjoint subsets of an $n$-site ground set $S$. A site can be positive, negative or neutral. The [intersection bound](../triggers/README.md) concerns families of words in which the forward intersection $A\cap D'$ avoids specified exact patterns whenever the reverse intersection $A'\cap D$ is empty.

## A sharp cost of inconsistent signs

Let $P,Q$ be downward-closed tests on subsets of $S$. Count the words satisfying $P(A),Q(D)$ and compare with the count satisfying $P(A),Q(A)$. Then
$$
\#\{P(A),Q(D)\}\ \le\ \#\{P(A),Q(A)\}.
$$
Equality holds precisely when no coordinate can influence both tests. More sharply, suppose $E,F\subseteq S$ have a common site $i$ and
$$
P(E\setminus\{i\}),\quad \neg P(E),\qquad
Q(F\setminus\{i\}),\quad \neg Q(F).
$$
Then the **loss is at least $2^{n-|E\cup F|}$**. For every choice of such supports and a shared site this bound is attained by some pair of tests.

### Proof

Start with $Q$ reading the negative sites. On a growing subset $U$ switch it to the positive sites. For fixed other coordinates, the two membership bits at a new site $i$ change from the three choices $(0,0),(1,0),(0,1)$ to $(0,0),(1,1),(0,0)$. Write $p_0,p_1$ and $q_0,q_1$ for the indicators of passing the two tests with the respective bit absent and present. The gain is
$$
(p_0-p_1)(q_0-q_1).
$$
Thus the exact gain counts lines where both tests change. This is a finite correlation comparison, related to the treatment of noise and monotone events in [Kalai, Keller and Mossel](https://arxiv.org/abs/1511.04600). Here the starting pair of bits cannot both be one.

For the stated lower bound, switch all sites outside $E\cup F$ and all shared sites other than $i$ first. Place positives on $E\setminus\{i\}$ and negatives on $F\setminus E$. Outside the union, choose independently between neutral and negative. These $2^{n-|E\cup F|}$ lines all contribute when $i$ switches. This also proves strictness whenever both tests depend on $i$.

For sharpness let $P$ require that its argument be contained in $E\cup F$ and avoid containing $E$. Let $Q$ prohibit containing $F$. Among words with positives contained in the union, the two signs cover $F$ equally often by flipping the sign on $F$. The two forbidden events can occur together only when tested on the same sign. That intersection contributes precisely the words with $A=E\cup F$.

### Application to minimal forbidden patterns

For an arbitrary family $\Gamma$ of forbidden sets, choose a sign on each inclusion-minimal member. Allow every word avoiding each minimal member in its chosen sign. These words automatically avoid **all** the forbidden forward intersections, regardless of the reverse. Indeed a forbidden intersection would include a minimal member, witnessed on one side in each sign.

The count agrees with the canonical choice of all positive signs exactly when intersecting minimal members always have the same sign. Inconsistent signs on $E,F$ cost at least $2^{n-|E\cup F|}$ words by the preceding theorem. The canonical count is
$$
M(S,\Gamma)=\sum_{A\subseteq S,\ \forall T\subseteq A,\ T\notin\Gamma}2^{n-|A|}.
$$

### Verification

* [TriggerLines](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TriggerLines.lean) and [TriggerSigns](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TriggerSigns.lean) give the coordinate counts. [TriggerPivotal](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TriggerPivotal.lean) and [TriggerStrict](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TriggerStrict.lean) give `gain`, `comparison` and `comparison_eq`.
* [TriggerEdges](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TriggerEdges.lean) and [TriggerOriented](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TriggerOriented.lean) translate essential coordinates into minimal sets. See `oriented_size` and `Consistent.sharp`.
* [TriggerLoss](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TriggerLoss.lean) and [TriggerDeficit](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TriggerDeficit.lean) prove `deficit` and `orientation_loss`. [TriggerSwitch](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TriggerSwitch.lean) and [TriggerTight](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TriggerTight.lean) give `test_support` and `tight`.

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.TriggerTight
lake env python3 -B ../../tools/witness-rigidity/replay.py TriggerTightAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/rigidity/compare.py
~~~

[Declaration audit](../../../../TriggerTightAudit.lean) · [Independent check](compare.py)

The control exhausts all pairs of hereditary tests through four sites. On four sites there are 28,224 pairs, 824 equalities, 903,168 coordinate switches and 712,336 comparisons using a specified common pivotal site and two supports. Of these comparisons 7,772 attain the support bound. All 175 ordered pairs of intersecting supports admit the displayed sharp example.
