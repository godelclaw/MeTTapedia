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
