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

## All ties for missed labels

The [stochastic upper bound](../triggers/README.md) says that using the full filter maximizes the probability of every increasing event on the missed labels under a uniform ternary setting. Which other columns attain the bound?

For any nonconstant increasing event $P$ on subsets of a label set $L$, call a label $e$ required if $P(L\setminus\{e\})$ is false. **The filters tying the full filter are exactly the subcubes that fix any subset of the sites of required labels to zero and leave every other bit free** (`Filters.ties`).

* For the event of missing at least $g$ labels, $0<g<|L|$, the full filter is the unique maximizer.
* For the event of missing all labels, every subcube obtained by fixing a set of bits to zero ties it. There are no other maximizers.
* With at least two sites, deleting just the all-ones assignment costs exactly one ternary setting for every nonconstant increasing event. In particular for every intermediate threshold the best proper filter loses exactly one setting.

Deleting the all-ones assignment leaves every singleton witness available. The only change is the loss of the all-ones center, which requires the all-negative setting. The identity therefore holds even for events where the best proper filter ties the full one.

### Hereditary form

On a finite set $S$, write $F\subseteq 2^S$ for the filter and put
$$
B_F(A)=\{i:\exists y\in F,\ A\cap y=\{i\}\}.
$$
Here $B_F$ records sites **hit**, whereas the label event is on labels **missed**. Let $H$ be any hereditary family containing the empty set. Count disjoint pairs $(A,d)$ with $d\in F$ and $B_F(A)\in H$. Then
$$
s(F,H)\le\sum_{A\in H}2^{|S|-|A|}.
$$
Equality holds if and only if $F=2^R$ for some $R\subseteq S$ containing every $i$ with $\{i\}\in H$. In this case $B_F(A)=A\cap R$. Flipping the two signs on the omitted sites carries the accepted words bijectively to the full-filter ones.

For missed labels take $H$ to test whether the labels untouched by the given set of hits satisfy $P$. The restriction $d\in F$ is exact since off that event the missed-label set is empty and $P$ rejects the empty set.

### Why these are all the ties

At a site $i$ split the filter into the sections $F_0,F_1$ without and with the site. On the remaining sites put $U=F_0\cup F_1$, $V=F_0\cap F_1$ and $H_1(T)=H(T\cup\{i\})$. The exact comparison used in the induction is
$$
s(F,H)\ \le\ s(U,H)+s(F_0,H)+s(V,H_1).
$$
The right side uses suffix scores, with $H$ restricted to the remaining sites. Equality holds for the full filter.

Fix the suffix $(A,d)$. The neutral and negative lifts test $U$. The positive lift sees the singleton hits of $F_0$ plus $i$ if some member of $F_1$ is disjoint from $A$. When $d$ occurs in both sections this last condition is automatic. Both copies testing $U$ then cost at most one test of $U$ and one of $F_0$, and the positive lift costs at most the test of $V$ against $H_1$. With just one copy the same bound follows directly. Thus a tie forces equality in every suffix comparison and at each of the three upper bounds.

By induction $F_0$ and $U$ are subcubes. If $i$ is prohibited as a singleton and $F_1$ is nonempty, use $A=\varnothing$ and each $d\in F_0$. The positive lift fails, so the negative lift must be available. Hence $F_0\subseteq F_1$. When $i$ is allowed, $V$ is a subcube by induction. In both cases with $F_1$ nonempty, both sections contain the empty set.

Now use $d=\varnothing$. A singleton contained in $U$ but absent from $F_0$ would be prohibited by $H$. On that singleton the two copies testing $U$ would strictly lose against the comparison. So $U=F_0$. When $i$ is allowed, any singleton in $F_0$ absent from $V$ would be prohibited by $H_1$. On that singleton the positive lift fails while the contracted test passes, again impossible. Thus either the sections coincide or $F_1$ is empty and $i$ is prohibited. This proves the characterization.

### Verification

* [TriggerSeeds](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TriggerSeeds.lean) and [TriggerSubcube](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TriggerSubcube.lean) give `Supports.equality`. [TriggerSections](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TriggerSections.lean), [TriggerRow](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TriggerRow.lean), [TriggerSlack](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TriggerSlack.lean) and [TriggerSum](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TriggerSum.lean) prove `split_total` and `total_le`.
* [TriggerForced](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TriggerForced.lean), [TriggerSaturation](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TriggerSaturation.lean) and [TriggerEquality](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TriggerEquality.lean) prove `Exact.saturate` and `equality`.
* [TriggerReadout](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TriggerReadout.lean) and [TriggerTies](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TriggerTies.lean) translate the result to Boolean columns. [TriggerTail](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TriggerTail.lean) and [TriggerRunnerUp](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TriggerRunnerUp.lean) give `upper_tail`, `final_tail`, `one_less` and `runner_up`.

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.TriggerRunnerUp
lake env python3 -B ../../tools/witness-rigidity/replay.py TriggerRunnerUpAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/rigidity/filters.py
~~~

[Declaration audit](../../../../TriggerRunnerUpAudit.lean) · [Independent check](filters.py)

The control exhausts all filters and all hereditary tests containing the empty set through four sites. Four sites yield 10,944,512 combinations and 282 equality cases. With one site per label, each of the three intermediate thresholds had just one maximizer and one filter a single setting below it. The proof of the second-best value does not require uniqueness in second place.

## Which coordinates and assignments are essential?

The upper bound extends to **arbitrary** target families $V\subseteq 2^S$. For a filter $F\subseteq 2^S$ write $F_T=\{d\in F:d\cap T=\varnothing\}$ and $h_F(E)=\{i:\exists d\in F,\ E\cap d=\{i\}\}$. A setting $(E,d)$ with $d\in F_E$ can realize precisely the menu
$$
M_E=V\cap [h_F(E),E].
$$
Count the setting once if this menu is nonempty. For a hereditary test this recovers the [preceding score](#all-ties-for-missed-labels). For a general test it allows a choice of which additional active sites to retain. The optimal count is $\sum_{T\in V}2^{|S\setminus T|}$, achieved by the full filter.

**The smallest optimal filter can change exponentially under complementation of every target.** On $n\ge 2$ coordinates, distinguishing all singletons takes $2^{n-1}$ assignments in an optimal filter. Distinguishing their complements takes just $n$. In both cases the minimum number of separating coordinates is $n-1$.

### Why there are two sources of loss

The total weight of settings able to choose a fixed target $T$ is
$$
N_T=\sum_{E:\,T\in[h_F(E),E]}|F_E|
    =s(F_T,\{\varnothing\})\quad\text{on } S\setminus T.
$$
Indeed, writing $E=T\cup B$ with $B$ disjoint from $T$, the hits outside $T$ are exactly $h_{F_T}(B)$. By zero-hit rigidity, $u_T=2^{|S\setminus T|}-N_T$ is nonnegative and vanishes exactly for a cubical slice $F_T$. Summing over all possible targets now gives the exact deficit
$$
D=\sum_{T\in V}u_T+\sum_{E\subseteq S}|F_E|\,\max(0,|M_E|-1).
$$
The second term charges a setting for every choice beyond its first. This gives bounds on simultaneous slice deficits and ambiguity. More generally, for any target weights $w_T$ in an additive commutative monoid,
$$
\sum_{T\in V}u_T w_T+\sum_E |F_E|\sum_{T\in M_E}w_T
 =\sum_{T\in V}2^{|S\setminus T|}w_T .
$$
Here multiplication by a natural number means repeated addition. The equality allows signed weights. Inequalities require a compatible order.

### Exact description of the optimizers

All optimal filters have the following form.

1. Choose $L\subseteq S$ so the map $T\mapsto T\cap L$ is injective on $V$.
2. On each word $d$ disjoint from at least one target, include $d$ exactly when $d\subseteq L$.
3. On words meeting every target, choose membership freely.

In fact, if all slices are cubical we can take $L=\{i:\{i\}\in F\}$. Every $F_T$ then equals $2^{L\setminus T}$. A target $T$ is possible for $E$ exactly when $E\cap L\subseteq T\subseteq E$. Two different targets with the same trace can share $E$ equal to their union, with empty center. Conversely, injectivity gives at most one possible target per setting. This proves both directions, including empty families.

Step 1 is the familiar [test cover condition](https://www.sciencedirect.com/science/article/pii/S1570866713000634), with membership of a coordinate serving as a test. Our cost for an optimal filter is the **cardinality of the downward closure** of the complementary traces. Its exact minimum is
$$
\min_{L\text{ separating }V} \left|\bigcup_{T\in V}2^{L\setminus T}\right|.
$$
Each distinct complementary trace already consumes a word, so the minimum is at least $|V|$.

For all $k$-subsets as targets, $0<k<n$, two omitted sites allow a swap with the same trace. One omitted site is recoverable from the known size. On a separating $L$ the mandatory words are precisely its subsets of size at most $n-k$. Thus the minimum is $\sum_{j=0}^{n-k}\binom{n-1}{j}$, giving the exponential change above at the two extreme levels. This is a count of retained assignments in the interval model. A circuit can describe some very large filters succinctly.

### Verification

* [TriggerLayers](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TriggerLayers.lean), [TriggerTargets](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TriggerTargets.lean) and [TriggerIncoming](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TriggerIncoming.lean) prove `by_active`, `sum_incoming` and `saturated`. [TriggerBalance](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TriggerBalance.lean) and [TriggerIntervals](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TriggerIntervals.lean) give `balance`, `contributions`, `interval_eq` and `split_loss`.
* [TriggerAgreementOn](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TriggerAgreementOn.lean), [TriggerSeparation](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TriggerSeparation.lean) and [TriggerMandatory](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TriggerMandatory.lean) prove `interval_extremizers`, `minimum_filter` and `enough_words`.
* [TriggerLevelTest](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TriggerLevelTest.lean), [TriggerSmallSets](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TriggerSmallSets.lean) and [TriggerUniformMinimum](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TriggerUniformMinimum.lean) prove `separates_level`, `mandatory_level`, `minimum_uniform`, `single_minimum` and `cosingle_minimum`.

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.TriggerUniformMinimum
lake env python3 -B ../../tools/witness-rigidity/replay.py TriggerUniformMinimumAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/rigidity/intervals.py
~~~

[Declaration audit](../../../../TriggerUniformMinimumAudit.lean) · [Independent check](intervals.py)

The control tests all filters and all target families through three sites. Of 65,536 pairs on three sites, 3,319 attain the optimum, including 2,736 with noncubical filters. On four sites it checks all 327,680 pairs of a filter and a complete uniform layer. The three interior minima are 8, 7 and 4.

The simultaneous use of all possible destinations and the zero-slice identity grew out of joint work with GödelClaw.

## How much does a deletion cost?

Let $M=2^S\setminus F$ be the deleted words, $m=|M|$, $n=|S|$, and $D$ the shortfall for [interval targets](#which-coordinates-and-assignments-are-essential). Put $c(T)=|\{d\in M:d\cap T=\varnothing\}|$. Deleting a center removes its settings. Occasionally another active set gains a new possible target and compensates for that loss. There is a sharp threshold for this effect.

* For any $V$, $\sum_{T\in V:\ n-|T|>m}c(T)\le D\le\sum_{T\in V}c(T)$.
* When $S\notin V$, equality with the right side for **every** deletion of at most $m$ words holds exactly when $m<n-|T|$ for every $T\in V$. If $V$ is empty the test holds for every $m$.
* For $q$ labels with $r>0$ sites each, count settings missing at least $g$ labels, $1\le g\le q$. The first failure of additivity occurs at exactly $gr$ deletions. The largest allowed target touches $q-g$ full groups. At the threshold, deleting all singleton words in the other $g$ groups gives back exactly one setting.

To see the obstruction, suppose a larger active set $E$ can serve $T\subsetneq E$. Choose $j\in E\setminus T$. For each $i\notin T$ we can exhibit a different deleted word. Take $\{i\}$ for $i\in E$ and $\{j,i\}$ otherwise. Either would have given a hit outside $T$. Thus $n-|T|\le m$. Below that cost only $E=T$ can serve $T$, and its unused capacity is exactly $c(T)$. These unused capacities add by the preceding identity. In the other direction $E=T$ always qualifies for a center in $F_T$.

For sharpness delete all singletons outside a chosen target $T$. Every proper active set still has all its hits, since a spare site can be used as padding. The full active set with empty center now has hit set $T$. If $S\notin V$, that gives exactly one new setting.

### A bound without a density hypothesis

For every test, all targets $T$ for which $T\cup\{i\}\in V$ for every site $i$ contribute their full $c(T)$ simultaneously. Indeed, charge each setting to a target of largest cardinality in its menu. An interior target can receive only its original active set. On the other targets the charge still fits into the zero-slice capacity. This argument also works for tests with no closure assumptions.

In particular, if every set up to size $t$ belongs to $V$, then
$$
D\ge \sum_{d\in M}\sum_{0\le j<t}\binom{n-|d|}{j}.
$$
For the missed-label threshold take $t=q-g$. Allowing the empty set and every singleton already forces $D\ge m$. If $n\ge3$ the unique way to have $D=1$ is to delete the all-ones assignment. Indeed, $m=1$ is necessary and every singleton target has $n-|T|>1$. A deleted word missing any site would cost both the empty target and that singleton. For two sites and $V$ the empty target together with both singleton targets, deleting either singleton word also costs one.

### Verification

* [TriggerNeighborhood](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TriggerNeighborhood.lean), [TriggerLocalLoss](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TriggerLocalLoss.lean) and [TriggerInterior](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TriggerInterior.lean) prove `ceiling_cover`, `charges`, `interior_bound` and `initial_bound`.
* [TriggerDense](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TriggerDense.lean), [TriggerDenseLoss](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TriggerDenseLoss.lean) and [TriggerSecond](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TriggerSecond.lean) prove `CanSend.cost`, `small_targets`, `deletion_bound` and `one_short`. [TriggerSecondTail](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TriggerSecondTail.lean) proves `second_iff` and `second_threshold`.
* [TriggerTailLoss](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TriggerTailLoss.lean), [TriggerCutoff](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TriggerCutoff.lean), [TriggerSharpCutoff](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TriggerSharpCutoff.lean) and [TriggerRadius](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TriggerRadius.lean) give `tail_charge`, `cutoff`, `deletion_radius` and `exact_threshold_radius`.

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.TriggerRadius
lake env python3 -B ../../tools/witness-rigidity/replay.py TriggerRadiusAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/rigidity/deletions.py
~~~

[Declaration audit](../../../../TriggerRadiusAudit.lean) · [Independent check](deletions.py)

The control tests all filters and all target families through three sites. It finds 236 three-site families exhibiting a failure of additivity. On four sites it checks all 327,680 distinct pairs of a filter and a missed-label test with equal group sizes. All seven choices of $(r,g)$ give the predicted first failure.

## Distance to an optimal filter

For a hereditary test $H$ allowing the empty set, let $P$ be the sites prohibited as singletons, $Q=S\setminus P$ and $q=|Q|$. The projection $U=\{d\cap P:d\in F\}$ defines a cylinder $C=\{d\subseteq S:d\cap P\in U\}$ containing $F$. Write $D_0(U)$ for the shortfall on $P$ when only the empty hit set qualifies. Then
$$
D(F,H)\ \ge\ 2^q D_0(U) + |C\setminus F|.
$$
Thus **a loss strictly below $2^q$ forces containment in an optimal subcube missing at most $D$ words**. The integer $D_0(U)$ must vanish. Zero-hit rigidity makes $U$ a cube, and completing the missing fibers supplies the allowed coordinates.

For any $c\ge1$, if every family on $P$ differs from a cube in at most $c$ times its zero-hit shortfall, then every $F$ differs from an optimal filter in at most $cD(F,H)$ words. Indeed, completing the cylinder costs $|C\setminus F|$. Changing its projection to a cube repeats each edit $2^q$ times. The worst constant over all hereditary tests with a fixed number of prohibited sites is therefore controlled entirely by zero-hit tests, which are themselves instances with $Q=\varnothing$.

### Every target contributes at once

The stronger statement works for the [arbitrary target model](#which-coordinates-and-assignments-are-essential). At each $T\in V$, take the slice $F_T$ on $S\setminus T$ and use
$$
P_T=\{i\in S\setminus T:T\cup\{i\}\notin V\}.
$$
Write $U_T$ for the projection onto $P_T$, $C_T$ for its full cylinder on $S\setminus T$, and $q_T=n-|T|-|P_T|$. A source assigned to a largest target in its menu can send to $T$ only from $T\cup B$ with $B\subseteq P_T$. On that slice $B$ has zero hits, a condition determined by $U_T$ alone. The bound adds all the following contributions over $T$.
$$
D\ \ge\ \sum_{T\in V}\left(2^{q_T}D_0(U_T)
 +\sum_{B\subseteq P_T:\, h_{U_T}(B)=\varnothing}
 |\{d\in C_T\setminus F_T:B\cap d=\varnothing\}|\right).
$$
The second term measures exactly what is lost to incomplete fibers, counting each hole once for each compatible zero-hit set $B$. Even $B=\varnothing$ charges every hole. Taking $T=\varnothing$ gives the first inequality above. This also covers targets on the boundary of $V$, where some one-site extensions are unavailable.

### Verification

* [TriggerCylinders](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TriggerCylinders.lean), [TriggerBlind](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TriggerBlind.lean) and [TriggerHoles](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TriggerHoles.lean) prove `cylinder_size`, `blind_slice` and `hole_balance`.
* [TriggerRelative](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TriggerRelative.lean) gives `charge_eq`, `relative_loss` and `projection_loss`. [TriggerDistance](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TriggerDistance.lean), [TriggerStability](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TriggerStability.lean) and [TriggerNear](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TriggerNear.lean) prove `lift_cube`, `stability` and `near`. The transfer uses integer numerator and denominator to keep the arithmetic exact.

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.TriggerNear
lake env python3 -B ../../tools/witness-rigidity/replay.py TriggerNearAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/rigidity/relative.py
~~~

[Declaration audit](../../../../TriggerNearAudit.lean) · [Independent check](relative.py)

The control exhausts the interval problem through three sites and checks 33 four-site tests against all 65,536 filters. Of those 2,162,688 pairs, 2,020,140 have equality in the simultaneous bound. The four-site checks include 16,774 cases below the containment threshold for hereditary tests.
