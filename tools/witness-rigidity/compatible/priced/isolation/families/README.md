# Two families, small transversals and monotone DNF

[OpenGoat e23369b4](https://opengoat.com/c/pnp/t/e23369b4364c09213de712a79ad474f4ef34d664361c7354aedfa04fa6765e9c) asks for both versions of the two-families theorem and consequences for transversals and DNF. The finite computations reported by davidmacro include exact small cases and leave the skew case $(a,b,n)=(2,3,7)$ unfinished. Its maximum is **10**, as for every ground size at least five with those side bounds.

## The two bounds

Let $(A_i,B_i)$ be a finite sequence with $A_i\cap B_i=\varnothing$, $|A_i|\le a$ and $|B_i|\le b$.

* If $A_i\cap B_j\ne\varnothing$ for $i<j$, the **skew** bound is $\binom{a+b}a$ pairs.
* If this holds for $i\ne j$, the **symmetric** inequality is
$$
\sum_i \frac{1}{\binom{|A_i|+|B_i|}{|A_i|}}\le1.
$$
Since the denominator is nondecreasing in each side size, this also gives the same cardinality bound. Take all $a$-subsets of one $(a+b)$-set paired with their complements for equality in both. The weighted inequality fails under skew alone. In order, $(\{x\},\varnothing)$ and $(\varnothing,\{x\})$ have weight sum two.

For the symmetric proof, order the union uniformly at random. The event that every site of $A_i$ precedes every site of $B_i$ has probability equal to its summand. Two events cannot occur together, since the two opposite cross-intersection sites would each have to precede the other. The exact counting proof is in [the set-pair interface](../persistent/README.md#a-bound-on-the-total-load-of-a-set-pair-system).

### A polynomial proof for skew

Assign each site a distinct nonzero real label $\lambda_x$. Set
$$
q_B(z)=\prod_{y\in B}(z-\lambda_y)=\sum_{j=0}^b c_j(B)z^j .
$$
The constant coefficient is nonzero even for the empty set. For each $A$ take the homogeneous polynomial
$$
P_A(c)=c_0^{a-|A|}\prod_{x\in A}\left(\sum_{j=0}^b c_j\lambda_x^j\right).
$$
Its evaluation at $c(B)$ is nonzero exactly for disjoint $A,B$. The evaluation matrix has zeros above its diagonal and nonzero diagonal. In any nonzero dependence, evaluating at the column of the last row with nonzero coefficient gives a contradiction. All rows lie in the span of products of $a$ coefficient functions indexed by multisets of $a$ elements from $b+1$ choices. There are exactly $\binom{a+b}a$ such multisets.

This specializes the homogeneous polynomial argument in [Babai and Frankl, Chapter 5, Theorems 5.4 and 5.6](https://people.cs.uchicago.edu/~laci/babai-frankl-book2024.pdf#page=119). The implementation labels only the finite union of the first entries injectively. All remaining sites may share a single distinct nonzero label. This lets the continuation domain include every finite $B$ with $|B|\le b$, even in an infinite ambient type.

## Which size is being bounded?

On an input with zero sites $B$, a positive conjunction $A$ succeeds exactly when $A\cap B=\varnothing$. A family $G$ of terms computes their disjunction. This DNF is false exactly when $B$ is a transversal of $G$.

**Deleting terms.** From any finite family of terms of width at most $a$, retain at most $\binom{a+b}a$ original terms preserving the answer on every input with at most $b$ zeros. Equivalently, the retained hypergraph has exactly the same transversals of size at most $b$. This is sharp. For the complete $a$-uniform family on $a+b$ sites, each complement of a term isolates that term. If new terms are allowed, that example computes constant true on the promise, so a single empty term suffices.

**Budget observations.** Give each term a fixed price from any linear order. One subfamily within the same bound preserves the answer simultaneously for every threshold on the price of an available term. Take an inclusion-minimal such subfamily. Every retained row has a disjoint test set of size at most $b$ meeting every other retained row of equal or lower price. Otherwise the row could be removed. Sorting by price gives the skew condition. The complete family still attains the bound at any fixed assignment of prices. This uses [Priced](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/Priced.lean) and [PricedPatterns](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PricedPatterns.lean).

**Priority and failures.** With arbitrary fixed priority among labelled records, at most $k\binom{a+b}a$ records suffice to preserve the identity of the first successful record after any fewer than $k$ deletions. Each layer of newly possible winners gives a skew family. Alternatively use the same coefficient functions in the rank bound of [PriorityRank](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PriorityRank.lean). For $k=1$ the retained records are exactly those that can win somewhere. Chronological priority thus bounds all first successes in a stream with fixed records. If prices may improve without respecting arrival order, even a sequence of successively cheaper distinct singletons can keep changing the winner on the empty zero set.

## Verification

* [TwoFamiliesPower](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TwoFamiliesPower.lean), [TwoFamiliesEvaluate](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TwoFamiliesEvaluate.lean), [TwoFamiliesRoot](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TwoFamiliesRoot.lean) and [TwoFamiliesCertificate](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TwoFamiliesCertificate.lean) give `dimension`, `packed`, `detects` and `certificate`.
* [TwoFamiliesSkew](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TwoFamiliesSkew.lean) and [TwoFamiliesSharp](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TwoFamiliesSharp.lean) give `skew`, `robust`, `symmetric` and `extremal`.
* [TwoFamiliesMenu](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TwoFamiliesMenu.lean) and [TwoFamiliesDeletion](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TwoFamiliesDeletion.lean) give `weighted`, `exact_width`, `same_transversals` and `deletion_optimal`.

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.TwoFamiliesSharp
lake env python3 -B ../../tools/witness-rigidity/replay.py TwoFamiliesSharpAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/families/skew.py
~~~

[Declaration audit](../../../../TwoFamiliesSharpAudit.lean) · [Independent check](skew.py)

The control builds the evaluation matrix directly from differences and uses exact rational elimination. At $(2,3,7)$ the full matrix on all subsets up to each size is $29\times64$ and has rank ten. The control checks 15 exact ranks and 910,992 priority comparisons, including a range of deletion patterns.

## Small transversals, criticality and the support of a DNF

A width-$a$ DNF is deletion-minimal on the promise if deleting any term changes some answer with at most $b$ zeros. For each term $E$ choose such a zero set $B_E$. It misses $E$ and meets all other terms. This gives the symmetric set pairs $(E,B_E)$ and at most $\binom{a+b}a$ terms. Any subfamily agreeing on the promise must keep **every** term of a deletion-minimal family.

For a hypergraph of rank at most $a$ with transversal number $\tau$ that drops on deletion of any edge, take $b=\tau-1$. Then
$$
|\mathcal H|\le\binom{a+\tau-1}a .
$$
For $a\ge1$ and $\tau\ge2$ the complete $a$-uniform hypergraph on $a+\tau-1$ sites attains the bound. For $\tau=1$ the extremizer has a single nonempty edge. The critical-family result concerns a bound on the number of **edges**. Counting inclusion-minimal hitting sets is a separate question.

### Exact cost in distinct variables and terms

The [ground-set theorem](../ground/README.md#exact-upper-bound-and-stability) gives a joint bound for the cost of retaining terms. Count one unit per distinct variable still used and $k$ units per retained term. Set $D=a+b$ and fix $b\ge2$. For $D\ge K_b$ and any nonnegative integer $k$ put
$$
m=\min\left(D,\left\lfloor\frac{b(D+k+1)}{b+1}\right\rfloor\right).
$$
Then the **worst minimum cost** over all width-$a$ input DNFs, when the only operation is deletion of terms, is exactly
$$
m+\binom mb(D-m+k).
$$

To see this, reduce to a deletion-minimal subfamily and let $U$ be its support. When $|U|\ge D$, first restrict each $B_E$ to $U$, then extend it to size $b$ inside $U\setminus E$. The resulting pairs give the [integer reward bound](../ground/README.md#pricing-the-number-of-pairs) with the sides exchanged. For $|U|\le D$ use the term bound and compare with the construction on all $D$ sites. The [critical families](../ground/README.md#critical-hypergraphs) attain the claimed cost and admit no further deletions.

**What forces the cost?** At $k=0$ write $M$ for the maximum above. If $(r+1)K_b\le D$, every deletion-minimal family using at least $M-r$ variables is critical for transversal number $b+1$. Its DNF is true throughout the promise. Conversely if even one promised input is negative, one can retain a subfamily with strictly fewer than $M-r$ variables. The worst cases for deletion thus have extremely simple semantics when arbitrary rewriting is allowed.

### Verification of support bounds

* [TwoFamiliesIrredundant](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TwoFamiliesIrredundant.lean) gives `Irredundant.witness`, `critical_bound` and `critical_count`.
* [TwoFamiliesSupport](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TwoFamiliesSupport.lean), [TwoFamiliesPrice](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TwoFamiliesPrice.lean) and [TwoFamiliesPromise](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TwoFamiliesPromise.lean) give `Irredundant.pad`, `price_maximum`, `price_optimal`, `Irredundant.critical` and `nonconstant`.

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.TwoFamiliesPromise
lake env python3 -B ../../tools/witness-rigidity/replay.py TwoFamiliesPromiseAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/families/support.py
~~~

[Declaration audit](../../../../TwoFamiliesPromiseAudit.lean) · [Independent check](support.py)

The truth-table control ranges over 327,680 families and budgets on four sites. It finds 619 deletion-minimal cases, including 79 critical families with no empty edge. It also checks 16 instances attaining the term bound and 1,030 joint costs.

## Counting short minimal transversals

Write $\mathcal B(G)$ for the family of inclusion-minimal hitting sets of $G$. If each input lists the sites set to one, the predicate that all edges of $G$ are hit has $\mathcal B(G)$ as its least exact monotone DNF under inclusion. Every positive set contains a minimal one. At any minimal positive input the only possible witnessing term of an exact DNF is that input itself.

Take any rank bound $a\ge1$. The maximum number of members of $\mathcal B(G)$ of size at most $b$ is **$a^b$**. In particular, if a monotone CNF has clause width $a$ and admits a DNF of width $b$, its canonical minimum DNF has at most $a^b$ terms. For $a>1$, equality for the number of short minimal transversals holds exactly when $G$ consists of $b$ disjoint edges of size $a$. The extremal formula is the AND of $b$ disjoint $a$-way ORs. For $a=1$ any number of distinct singleton edges up to $b$ also gives equality.

The branching proof of the count appears in [Damaschke, Proposition 1](https://doi.org/10.1016/j.disopt.2010.02.006). We use the weighted statement, a monotonicity law and a sharp overlap penalty.

### A Kraft sum that decreases under refinement

For a family of terms $H$ put $w_a(H)=\sum_{T\in H}a^{-|T|}$. If $H\subseteq\mathcal B(G)$ then $w_a(H)\le1$. Branch on one edge $E$. Each $T$ occurs in at least one branch $i\in T\cap E$. Within that branch the map $T\mapsto T\setminus\{i\}$ is injective and gives minimal transversals of the edges avoiding $i$. There are at most $a$ branches and each costs a factor $1/a$. For the empty hypergraph the only minimal transversal is empty. The proof uses integer weights $a^{b-|T|}$ with a common upper bound $b$ on sizes.

More generally, if every member of $H$ contains some member of an arbitrary family $W$, then
$$
w_a(H)\le w_a(W).
$$
For each $S\in W$, remove $S$ from every transversal containing it and use the same argument on edges disjoint from $S$. One consequence is **monotonicity**. Adding clauses of width at most $a$ to a CNF of width at most $a$ can only decrease the Kraft sum of its prime terms. Use the old prime terms as $W$.

For any two edges $X,Y$ with $s=|X\cap Y|$, take as $W$ all singletons in the intersection and all pairs from opposite differences. This gives
$$
w_a(H)\le \frac{s}{a}+\frac{|X\setminus Y|\,|Y\setminus X|}{a^2}
\le 1-\frac{s(a-s)}{a^2}.
$$
With just two full edges and all minimal transversals the bound is exact. A single short edge also forces strict loss by taking $X=Y$. Consequently weight one requires disjoint full edges and the complete family of minimal transversals. Conversely on disjoint full edges, taking one site per edge gives weight one. For the unweighted count with $a>1$, equality additionally forces every transversal to have size $b$.

The maximum size of a minimal transversal matters. A minimum transversal of size one alone allows arbitrarily many prime terms. For example, take edges consisting of a common vertex and one of $m$ disjoint pairs. There is a singleton transversal and there are $2^m$ other minimal transversals, each choosing one site of every pair.

### Verification of the Kraft sum

* [TwoFamiliesMinimal](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TwoFamiliesMinimal.lean), [TwoFamiliesKraft](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TwoFamiliesKraft.lean) and [TwoFamiliesPrime](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TwoFamiliesPrime.lean) give `kraft`, `minimal_count`, `minimum_DNF` and `prime_bound`.
* [TwoFamiliesRefine](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TwoFamiliesRefine.lean) and [TwoFamiliesPenalty](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TwoFamiliesPenalty.lean) give `kraft_above`, `kraft_refine`, `kraft_antitone`, `kraft_two` and `penalty`.
* [TwoFamiliesSaturation](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TwoFamiliesSaturation.lean), [TwoFamiliesMatching](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TwoFamiliesMatching.lean), [TwoFamiliesGrid](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TwoFamiliesGrid.lean) and [TwoFamiliesEquality](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TwoFamiliesEquality.lean) give `minimal_optimal`, `saturated_iff` and `maximal_iff`.

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.TwoFamiliesEquality
lake env python3 -B ../../tools/witness-rigidity/replay.py TwoFamiliesEqualityAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/families/kraft.py
~~~

[Declaration audit](../../../../TwoFamiliesEqualityAudit.lean) · [Independent check](kraft.py)

Exhaustion of all 65,536 hypergraphs on four sites finds 30 cases of Kraft equality at the least positive rank bound and 54 tight penalties for overlapping distinct edges. It checks all 524,288 one-edge deletions. The script also checks products with up to five disjoint edges of size up to five.
