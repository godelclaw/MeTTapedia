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

## Classification for arbitrary forbidden intersections

Fix any family $\Gamma\subseteq 2^S$ with $\varnothing\notin\Gamma$. Let $X$ be **any** family of ternary words. Assume that for each ordered pair $(A,D),(A',D')$ in $X$,
$$
A'\cap D=\varnothing\quad\Longrightarrow\quad A\cap D'\notin\Gamma .
$$
Coincident words are allowed. The maximum size is $M(S,\Gamma)$ above. The theorem `extremizers` determines all the families of that size.

1. Make a graph whose vertices are the inclusion-minimal members of $\Gamma$. Join two when they intersect.
2. Choose a sign independently for each connected component.
3. Include exactly those words in which no minimal member is contained in the set of sites bearing its chosen sign.

There are exactly $2^c$ maximizers for $c$ components, including one when $\Gamma$ is empty. Sites outside all minimal members are free. If the empty set is forbidden, the diagonal test forces $X=\varnothing$.

**At equality a stronger law follows.** Every forward intersection avoids containing any forbidden set, even when the reverse intersection is nonempty. Thus replacing $\Gamma$ by its upward closure, or dropping the reverse condition, leaves the entire set of maximizers unchanged. These changes can affect smaller feasible families.

For instance, on four sites forbid $\{1,2\}$ and $\{3,4\}$. There are four maximum families of $8^2=64$ words. Adding $\{1,2,3\}$ leaves all four intact. Adding $\{2,3\}$ instead connects the components and leaves two maximizers.

### A proof by sections

Fix a site $i$ and remove it from the ground set. Let $A,D,O$ now denote the three families of suffixes with a positive, negative or neutral lift, respectively. Define
$$
U=A\cup O,\qquad V=D\cup O,\qquad W=A\cap D .
$$
Both $U,V$ satisfy the deletion constraints. The family $W$ satisfies the contracted constraints $\Gamma_i(T)=\Gamma(T)\lor\Gamma(T\cup\{i\})$. Indeed one can choose equal lifts or a positive and a negative lift in the desired order. Keep all forbidden sets in this step.

The canonical bound splits into twice the deletion bound plus the contraction bound. In the actual family,
$$
|U|+|V|+|W|-|X|
$$
is exactly the number of suffixes having only the neutral lift or having both signs without neutral. Therefore equality forces equality for all three smaller problems, with $A\cap D\subseteq O\subseteq A\cup D$.

**The two projections agree.** Induct on the ground set. If $\{i\}$ is forbidden, the neutral suffix belongs to each projection and has a nonneutral lift. This excludes the opposite sign everywhere at $i$. One projection is then contained in the other, so equality of their sizes suffices.

Otherwise suppose $U\ne V$. By induction their orientations disagree on some minimal edge $T$ of the deletion. Neither pure word on $T$ belongs to their intersection, hence neither belongs to $W$. Apply the classification of $W$. There exist minimal contracted edges $E,F\subseteq T$ with opposite forbidden signs, say positive on $E$ and negative on $F$. They are disjoint by consistency, nonempty, and consequently proper subsets of $T$. By minimality of $T$, both $E\cup\{i\}$ and $F\cup\{i\}$ must be forbidden.

The pure negative word on $E$ and the pure positive word on $F$ belong to $W$, by minimality in the contraction. Each has both nonneutral lifts. Consider the mixed suffix positive on $E$ and negative on $F$. It belongs to both projections, since neither sign contains a deletion edge. A positive lift would meet the negative lift of the first pure word exactly on $E\cup\{i\}$ with empty reverse. A negative lift would similarly violate $F\cup\{i\}$. This leaves a neutral-only line, a contradiction.

**Finish.** Since $U=V$ at every site and both signs without neutral are impossible, every word remains in $X$ after neutralizing any one site. For each minimal edge the two opposite pure words cannot both occur. Choose an absent sign. Neutralization forces every member of $X$ to avoid that sign on the edge. The resulting signed family contains $X$. By the [comparison theorem](#a-sharp-cost-of-inconsistent-signs) equality forces consistent signs and equality of the families. Conversely every consistent choice works. Reading the missing pure words distinguishes all component choices.

### One forbidden size

Forbidding intersections of size $t$ gives maximum
$$
\sum_{j=0}^{t-1}\binom nj2^{n-j}.
$$
For $t=1$ the maximizers allow neutral and one chosen sign at each coordinate independently. For $2\le t\le n$ the only maximizers are $|A|<t$ and $|D|<t$. Any two $t$-sets are linked through a $t$-set containing one point of each. If $t>n$ both descriptions give the full cube.

[Girão and Snyder, Theorem 1.2 and Section 2.1](https://arxiv.org/pdf/1706.06994#page=3) give this value and classify equality for disjoint pairs from two set families avoiding all cross-intersections of size $t$. Here $X$ may be a nonrectangular family, the prohibition can depend on the exact subset, and a nonempty reverse intersection exempts the pair. The two-family result follows by taking the disjoint pairs from the two families. At equality the blank word belongs to $X$, so both families contain the empty set. Their members can then all be read off from the pure words.

### Verification

* [TriggerSlices](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TriggerSlices.lean), [TriggerRecurrence](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TriggerRecurrence.lean) and [TriggerSharp](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TriggerSharp.lean) prove `census`, `recurrence` and `Sharp.sections`.
* [TriggerPure](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TriggerPure.lean), [TriggerDifference](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TriggerDifference.lean) and [TriggerSingleton](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TriggerSingleton.lean) read orientations from pure words. [TriggerMixed](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TriggerMixed.lean) and [TriggerAgreement](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TriggerAgreement.lean) prove `agree`.
* [TriggerClosure](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TriggerClosure.lean) proves `classify`. [TriggerComponents](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TriggerComponents.lean) proves the bijection and `number`. [TriggerClassification](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TriggerClassification.lean) gives `extremizers` and `Sharp.hereditary`.
* [TriggerUniform](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TriggerUniform.lean) and [TriggerExactSize](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TriggerExactSize.lean) give `singleton_equality` and `uniform_equality`.

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.TriggerExactSize
lake env python3 -B ../../tools/witness-rigidity/replay.py TriggerExactSizeAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/rigidity/classify.py
~~~

[Declaration audit](../../../../TriggerExactSizeAudit.lean) · [Independent check](classify.py)

The control builds a conflict graph and enumerates every maximum independent set without imposing signs or closure. It exhausts the 139 forbidden families without the empty pattern on ground sets of zero through three sites. On four sites it checks all 167 antichains of nonempty patterns, finding 489 maximizers in total. For each maximizer it also checks the stronger avoidance condition. This brackets every family having the same minimal edges between the antichain and its upward closure.
