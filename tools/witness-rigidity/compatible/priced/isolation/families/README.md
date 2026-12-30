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

## Allowing arbitrary new terms

Let $R(a,b)$ be the worst minimum number of terms in a monotone DNF agreeing on all inputs with at most $b$ zeros with a given width-$a$ monotone DNF. Take the worst case over every finite number of variables. Replacement terms can have **any width**. The first three values are
$$
R(a,0)=R(a,1)=1,\qquad
R(a,2)=\left\lfloor\frac{(a+2)^2}{4}\right\rfloor .
$$
For zero budget, there is only one input. For any positive budget and a nonempty family, the only possible one-term answer is the intersection of the terms. It works precisely when every promised zero set whose singletons are positive is itself positive. For budget one this is automatic.

### Why the bound for two zeros holds on arbitrary ground sets

A positive zero pair is an edge of a graph. A new term whose complement is a clique accepts all those pairs in the clique. Include the singleton requirement for each site of the clique. Take any original term $A$, $r=|A|\le a$, and let $K$ be its complement inside the support. All tests contained in $K$ are positive. Use one term for $K$ and, for each positive singleton $i\in A$, one for the clique consisting of $i$ and its positive neighbors in $K$. This takes care of all singletons and all pairs meeting $K$.

Cover the remaining graph on $A$ by at most $\lfloor r^2/4\rfloor$ cliques using the [Erdős–Goodman–Pósa bound](https://old.renyi.hu/~p_erdos/1966-21.pdf). Pick any edge $uv$, use one clique for it, and one for each other vertex and its neighbors among $u,v$ if that vertex is positive. Recurse on $r-2$ vertices. This costs at most $r-1$ plus $\lfloor(r-2)^2/4\rfloor$. With the initial $1+r$ terms the result follows. The proof uses only sites of the original support and allows the ambient type to be infinite.

For equality, take the complements of all edges in a balanced complete bipartite graph on $a+2$ sites. No clique contains two edges. Each edge must still be covered, so all $\lfloor(a+2)^2/4\rfloor$ terms are necessary.

**General lower bound.** Take any $b$-uniform hypergraph on $a+b$ sites containing no complete $b$-graph on $b+1$ sites. Use the complements of its edges as terms. If a replacement term left $b+1$ sites free, all their $b$-subsets would have to be edges. Thus every original edge still needs a separate term. In particular $R(a,b)\ge\operatorname{ex}(a+b,K_{b+1}^{(b)})$.

### Verification of rewriting

* [TwoFamiliesClique](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TwoFamiliesClique.lean), [TwoFamiliesTiles](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TwoFamiliesTiles.lean) and [TwoFamiliesCompile](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TwoFamiliesCompile.lean) give `tiles`, `compile` and `two_upper`.
* [TwoFamiliesFree](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TwoFamiliesFree.lean) and [TwoFamiliesBipartite](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TwoFamiliesBipartite.lean) give `Free.required`, `Free.lower`, `colored` and `two_optimal`.
* [TwoFamiliesCommon](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TwoFamiliesCommon.lean) gives `single_iff` and `one_upper`.

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.TwoFamiliesCommon
lake env python3 -B ../../tools/witness-rigidity/replay.py TwoFamiliesCommonAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/families/rewrite.py
~~~

[Declaration audit](../../../../TwoFamiliesCommonAudit.lean) · [Independent check](rewrite.py)

The control computes exact minima by closure under truth-table unions, with and without a width restriction on rewrites. It checks 4,716 combinations of table, input width bound and positive budget up to two, on at most five sites.

## Small supports and width constraints on new terms

Let the input have width at most $a$, allow replacement width at most $a+c$, and keep $b\ge2$ fixed. Even when $c=o(a)$, the worst minimum number of terms is asymptotic to the deletion bound $\binom{a+b}{b}$. The construction here uses very few sites beyond the allowed width.

**Finite form.** Choose $s\ge b$ parts of $h$ core sites each. Give every $b$-set $J$ of parts a disjoint pad of $s+c+1-b$ new sites. Add $e$ further sites. Require
$$
sh+\binom{s}{b}(s+c+1-b)+e=a+s+c+1.
$$
For each choice of a core site in every part of $J$, take the term whose free sites are the chosen sites and the entire pad of $J$. There are $\binom{s}{b}h^b$ terms of width exactly $a$.

Any term in a valid rewrite leaves at least $s+1$ sites free. All pairs of its free sites must be positive zero tests, including repeated sites. Two distinct sites of one core part cannot be free together. The $e$ additional sites cannot be free at all. Hence a pad must be touched. Only that pad and the core parts named by it can occur. A test setting the $b$ chosen core sites to zero must therefore be covered by a term whose free set lies within the corresponding original free set. Different choices require different terms. When $c=0$ every rewrite must contain all the original terms.

For each positive integer $q$, take $s=b+qb^2$. There is an explicit constant $M$ depending only on $b,q$ such that $a\ge M(c+1)$ suffices for
$$
q\binom{s}{b}h^b\ge(q-1)\binom{a+b}{b}.
$$
Indeed, take the largest $h$ fitting the size equation and let $e$ be the remainder. The stated threshold ensures $a+b\le(s+1)h$. Compare the falling factorials using $(s+1-b)^b$ and $(a+b)^b$, and use $qb^2\le s+1$ to bound the relative loss. Thus a fixed target fraction below one can be forced with just $s+1$ sites beyond the output width.

### A 36-site separation

Take $b=2$, $s=3$, $h=10$ and $c=e=0$. All **300** original terms are compulsory at width 32. Without the width cap the universal bound is 289. For this particular formula the exact minimum falls to **120**, and width 33 suffices.

The last number has an independent finite certificate. Give all 300 core edges weight one. For each of the three pads give its first site's ten edges to one incident part weight two each. A clique using a pad has at most one core edge and one of the marked pad edges. A clique avoiding the pads has at most three core edges. The total weight 360 therefore requires at least 120 cliques. For the upper bound use 100 triples from a Latin square of order ten, one site in each part, covering each core pair once. Split the ten triples of a transversal into their three edges, extending each edge by its pad. This adds 20 terms and covers the pad tests. The script constructs the square, checks the upper certificate directly and tests the weights on every maximal clique.

### Verification with a width allowance

* [TwoFamiliesParts](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TwoFamiliesParts.lean), [TwoFamiliesFrame](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TwoFamiliesFrame.lean) and [TwoFamiliesLarge](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TwoFamiliesLarge.lean) give `padded_width`, `padded_card` and `Clique.pad`.
* [TwoFamiliesForced](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TwoFamiliesForced.lean) and [TwoFamiliesAllowance](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TwoFamiliesAllowance.lean) give `forced`, `padded_lower` and `concrete`. The latter proves 300 compulsory terms versus the general 289 bound.
* [TwoFamiliesRatio](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TwoFamiliesRatio.lean) and [TwoFamiliesSublinear](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TwoFamiliesSublinear.lean) give `choose_ratio`, `capped_lower` and `sublinear`.

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.TwoFamiliesSublinear
lake env python3 -B ../../tools/witness-rigidity/replay.py TwoFamiliesSublinearAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/families/capped.py
~~~

[Declaration audit](../../../../TwoFamiliesSublinearAudit.lean) · [Independent check](capped.py)

The enumeration checks 109 instances, with 17,398 maximal cliques and 10,074 within the output cap. The exact 120 certificate is checked in Python.

## An exact translation into binary covering arrays

This second construction gives a stronger finite count using more sites. It identifies exactly what a replacement can do at every width.

A binary covering array on $n$ columns is a family of row supports $S\subseteq[n]$ realizing every specification of at most $b$ distinct columns by zeros and ones. Equivalently, for disjoint $X,Y$ with $|X|+|Y|\le b$, some row contains $X$ and misses $Y$. This is the usual [covering array](https://math.nist.gov/coveringarrays/coveringarray.html) condition of strength $b$ when $n\ge b$.

Give each column $i$ a core site and a private group of $c+2$ other sites called its pads. Encode a row $S$ by the term requiring

* the core sites of all columns outside $S$,
* every pad of every column in $S$.

The term has width $n+(c+1)|S|$. An input with zero sites $B$ imposes $X$ from its zero core sites and $Y$ from columns with at least one zero pad. The term succeeds precisely when $X\subseteq S$ and $Y\cap S=\varnothing$.

**Normalization.** Start with the DNF encoding any covering array, with $b\ge2$. Each pair consisting of a core and one of its own pads is a negative test. Hence any valid replacement term must require all pads in every column with free core. Delete its other pad requirements. The resulting term has exactly the displayed form, and every newly accepted promised input has a consistent specification. Applying this independently to all terms preserves agreement. Conversely every replacement covering array gives a valid DNF. Thus every pair of budgets on term count and maximum width translates exactly to a budget on row count and a row cost $n+(c+1)|S|$.

**An exact minimum.** Put $n=a-b(c+1)\ge2b$. Use every $b$-set as a row. Any consistent specification extends to a $b$-set, so this is a covering array. The original terms have width $a$. Even with new terms of width up to $a+c$, normalization allows at most $b$ ones per row. Every $b$-set must occur, so the exact minimum is $\binom nb$. In general, a row weight cap $k$ forces at least $\binom nb/\binom kb$ rows for $k\ge b$, by counting the all-ones specifications.

Consequently any universal term count $r$ for width $a+c$ satisfies
$$
(a+b)\left(\binom{a+b}{b}-r\right)\le b^2(c+2)\binom{a+b}{b}.
$$
For $n\ge2b$, losing $b(c+2)$ columns from $a+b$ destroys at most $b(c+2)\binom{a+b-1}{b-1}$ subsets. For smaller $a$ the inequality is automatic. This estimate holds at every $a,c$ and every $b\ge2$.

### Verification of the translation

* [TwoFamiliesBundle](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TwoFamiliesBundle.lean) and [TwoFamiliesArray](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TwoFamiliesArray.lean) give `term_width`, `code_iff`, `uniform_array` and `array_iff`.
* [TwoFamiliesNormalize](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TwoFamiliesNormalize.lean) and [TwoFamiliesRowWeight](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TwoFamiliesRowWeight.lean) give `respects_pads`, `rewrite_iff`, `ArrayCovers.compulsory` and `capped_rows`.
* [TwoFamiliesLower](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TwoFamiliesLower.lean) gives `Universal.lower` and `Universal.deficit`.

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.TwoFamiliesLower
lake env python3 -B ../../tools/witness-rigidity/replay.py TwoFamiliesLowerAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/families/array.py
~~~

[Declaration audit](../../../../TwoFamiliesLowerAudit.lean) · [Independent check](array.py)

The control tests all 626,688 candidate terms across five instances, including every noncanonical term. It computes the minimum at each weight cap for strength two. For six columns at strength three, the cap of three ones requires 20 rows. Without the cap, 12 suffice by a twofold triple system with two constant rows, and splitting on one column forces at least six rows in each half.

## A guaranteed saving at unchanged width

Put $D=b+a$, $N=\binom Db$, $b\ge1$ and $D\ge4(b+1)$. Write $F_b=2+\operatorname{charge}(b)$ for the explicit constant in [PairGroundPenalty](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PairGroundPenalty.lean) plus two, and $P=F_b(a+1)$. **Every input admits a rewrite of the same width with at most**
$$
N-\frac{N}{2P}
$$
terms on the $b$-zero promise. For fixed $b\ge2$ the [covering array construction](#an-exact-translation-into-binary-covering-arrays) shows that the guaranteed worst-case saving has order $N/a$. The constant in this upper bound on the number of terms is conservative.

### From the number of terms to a local replacement

First delete redundant terms. Choose a private zero set $A$ of size exactly $b$ for each remaining term $C_A$. One can add fresh sites for padding and later fix them to one. Write $G$ for these tests. They form symmetric set pairs with the terms. For $x\in A$ write $h_x$ for the number of $y\in C_A$ with $A-x+y\notin G$. Charge the row
$$
f_A=a-|C_A|+\sum_{x\in A}h_x.
$$
The [ground-set analysis](../ground/README.md) implies
$$
\sum_{A\in G} f_A\le (\operatorname{charge}(b)+1)\lfloor D/b\rfloor(N-|G|).
$$
Indeed, the optimizer for the load problem at budget $D+\lfloor D/b\rfloor$ is exactly $D$. The unused load plus the sum of the width shortfalls is $\lfloor D/b\rfloor(N-|G|)$. The missing swaps are bounded by the unused load times the charge.

Suppose $f_A<a$. Some $y\in C_A$ gives all $b$ neighbors $A_x=A-x+y$. Take the union of the terms of $A$ and the $A_x$ and remove the sites of $A\cup\{y\}$ from it. The resulting term $T$ has three properties.

1. It introduces no false positive. If a promised zero set misses $T$, its trace on $A\cup\{y\}$ is contained in $A$ or one of the $A_x$. The corresponding original term succeeds.
2. Its width is at most $a-1+bf_A$. Each neighbor's blocker contains $x$ by crossing $A$. It also contains each $z\in C_A\setminus\{y\}$ with $A-x+z\in G$, by crossing that row. Thus its contribution of new sites is at most $a-|C_A|+h_x$.
3. If $f_A=0$ then $T=C_A\setminus\{y\}$ and $T$ is contained in **each** replaced term. Thus all their successes survive, including tests originally shared between rows.

### Iteration

Remove the center and any one neighbor and pay for one replacement. Recompute the charges on the remaining system. When no row of charge zero remains, the deficit inequality bounds the remainder. More generally, for an integer $1\le v\le a$ and $c\ge b(v-1)$, a row of charge below $v$ gives a replacement of width at most $a+c$. The number $m$ of output terms satisfies
$$
2Pm+vN\le P(|G|+N).
$$
This follows by induction since one replacement consumes two rows, and at termination $v|G|\le(P-v)(N-|G|)$. For $v=1$ all promised answers are preserved. For $v>1$ the proof guarantees soundness and coverage of the indexed tests. Extra work is needed to preserve other positive tests.

### Verification of the saving

* [TwoFamiliesSlack](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TwoFamiliesSlack.lean), [TwoFamiliesNeighbors](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TwoFamiliesNeighbors.lean) and [TwoFamiliesSurcharge](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TwoFamiliesSurcharge.lean) give `errors`, `fan_exists`, `Fan.shared` and `Fan.width`.
* [TwoFamiliesMerge](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TwoFamiliesMerge.lean), [TwoFamiliesDemand](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TwoFamiliesDemand.lean), [TwoFamiliesStep](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TwoFamiliesStep.lean) and [TwoFamiliesIteration](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TwoFamiliesIteration.lean) give `Fan.sound`, `Fan.neighbor_sub`, `step` and `iterate`.
* [TwoFamiliesAmbient](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TwoFamiliesAmbient.lean) and [TwoFamiliesPerfect](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TwoFamiliesPerfect.lean) give `ambient`, `ordered_rows` and `perfect_bound`.

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.TwoFamiliesPerfect
lake env python3 -B ../../tools/witness-rigidity/replay.py TwoFamiliesPerfectAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/families/merge.py
~~~

[Declaration audit](../../../../TwoFamiliesPerfectAudit.lean) · [Independent check](merge.py)

Across 501,760 mergers in systems on five and six sites, all 10,510 zero-charge mergers preserved every answer. Of the full set of mergers, 111,740 lost positive tests when the entire group of neighboring rows was replaced. No merger introduced a false positive.

## How extra width changes the guarantee

Fix $b\ge2$ and let $a+b\ge 4(b+1)$. Write $R(a,b,c)$ for the least universal number of terms in a monotone DNF of width at most $a+c$ agreeing with the width-$a$ input on all zero sets of size at most $b$. Inputs may use arbitrarily many sites. With $N=\binom{a+b}{b}$ and $M_b=2bF_b(1+bF_b)$ the finite result is
$$
\frac{\min(a,c+1)}{M_b(a+1)}
\ \le\ \frac{N-R(a,b,c)}{N}
\ \le\ \min\left(1,\frac{b^2(c+2)}{a+b}\right).
$$
Thus the guaranteed fraction saved relative to the optimal deletion bound has order $\Theta_b(\min(1,(c+1)/a))$, uniformly in $c\ge0$. Every sublinear allowance gives a vanishing fraction. Any fixed positive fraction of extra width guarantees a positive fraction saved. These estimates leave the best constants open. The upper bound on the saving follows from the [width-constrained covering arrays](#an-exact-translation-into-binary-covering-arrays).

### Keeping shared positive tests

For the lower bound on the saving, first take a finite universe $U$ of at least $a+b$ sites containing the input support. Every smaller positive zero set inside $U$ extends to a positive $b$-set by avoiding one satisfied term. Start with **all** positive $b$-sets.

* While a term $E$ covers two or more remaining tests, retain it, mark two such tests $X,Y$, and remove **every** test it covers. For counting, record the ordered pairs $(E\cup\{y\},X),(E,Y)$ where $y\in Y\setminus X$.
* For every remaining test choose one original term covering it. This term covers no other remaining test. Append these term-test pairs in any order.

Every earlier first component meets every later second component. The skew inequality at widths $a+1,b$ therefore gives
$$
2h+e\le \binom{a+b+1}{b}=N',
$$
where $h$ terms were retained and $e$ tests remain. This is the step that pays for keeping whole terms while permitting the loss of shared successes in the residual replacements.

Apply the preceding iteration to the remaining symmetric system with $v=\min(a,\lfloor c/b\rfloor+1)$. Join its output to the retained terms and intersect every term with $U$. Every positive $b$-set in $U$ is covered, so all smaller positive tests are covered too. Soundness on all promised tests follows from soundness of each replacement. Any new padding sites can finally be set to one. The total $m$ satisfies
$$
2Pm+vN\le P(N'+N)=2PN+bF_bN.
$$
Also the unchanged-width construction gives $2Pm_0+N\le2PN$. Use the smaller of $m,m_0$. Adding $bF_b$ times this last estimate absorbs the entire overhead, and $bv\ge\min(a,c+1)$ proves the claim.

### Verification across all widths

* [TwoFamiliesSequence](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TwoFamiliesSequence.lean), [TwoFamiliesFreeze](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TwoFamiliesFreeze.lean) and [TwoFamiliesSplit](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TwoFamiliesSplit.lean) give `Listable.bound`, `two_fresh`, `split_exists` and `Split.cost`.
* [TwoFamiliesCombine](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TwoFamiliesCombine.lean) and [TwoFamiliesBalance](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TwoFamiliesBalance.lean) give `Split.agrees`, `residual_count` and `cheaper`.
* [TwoFamiliesGuarantee](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TwoFamiliesGuarantee.lean) and [TwoFamiliesRate](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TwoFamiliesRate.lean) give `guaranteed`, `optimum_iff`, `sharp_order` and `constant_fraction`.

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.TwoFamiliesRate
lake env python3 -B ../../tools/witness-rigidity/replay.py TwoFamiliesRateAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/families/split.py
~~~

[Declaration audit](../../../../TwoFamiliesRateAudit.lean) · [Independent check](split.py)

The control exhausts 99,328 input families from four pools of terms. It tests every promised input at each distinct value of $v$, checks the skew order, and exercises 52,304 families with both retained terms and residual tests. All 46,298 replacements with positive charge occurred inside rewrites preserving the whole promised truth table. These small examples test the construction even below the numerical hypotheses for the rate bound.

## Exact rewrite size with two zero sites

Take the [array encoding](#an-exact-translation-into-binary-covering-arrays) of any binary covering array of strength two on $n\ge2$ columns. A rewrite using at most $m$ terms exists precisely when
$$
n\le\binom{m-1}{\lfloor m/2\rfloor-1}
$$
for $m\ge 4$. Fewer rows are impossible. Width $n+n(c+1)$ always suffices for the unrestricted optimum. For instance, take $n=35$, $c=0$ and all two-element rows. On 105 sites, width 37 requires all 595 terms. Width 70 allows eight and no width permits seven.

The array bound is classical, due to Rényi, Katona, and Kleitman and Spencer. See [Choi, Kim and Oh](https://arxiv.org/abs/1111.0587). The proof below retains a weighted inequality of Bollobás, equation (3) in [Erdős, Frankl and Katona](https://www.renyi.hu/~elp/ConvexHull/EFrK1-CCA84.pdf#page=2), for use with limits on row weight.

### Counting the shorter sides

Represent a column by the set of rows where its bit is one. Complement any column heavier than $m/2$. This preserves the four patterns on every pair. The resulting supports are an intersecting antichain, with positive sizes $s_i\le m/2$. Then
$$
\sum_i\binom{m-1}{s_i-1}^{-1}\le1.
$$
Indeed, place all $m$ rows in circular order and look at the supports forming circular intervals. Starting at any one of these intervals, of length $\ell$, number the rows from zero. Mark each interval by its start if that start is below $\ell$, and otherwise by its end modulo $m$, using an exclusive end. The second kind must wrap around by intersection and end below $\ell$ by incomparability. Equal marks of the same kind force nesting. An interval ending where another begins cannot meet it, since their lengths sum to at most $m$. Hence there are at most $\ell$ intervals. Taking a shortest one gives a sum of reciprocal lengths at most one. For each of $m$ start positions a given size-$s$ set occurs in $s!(m-s)!$ numberings. Averaging proves the inequality.

The largest denominator gives the claimed upper bound on the number of columns. For attainment take any $n$ distinct sets of size $\lfloor m/2\rfloor$ through one fixed row. Every two meet, their union omits a row and both directed differences are nonempty. Duplicate rows can be discarded. The DNF statement follows by normalization.

### Verification of the column bound

* [TwoFamiliesArc](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TwoFamiliesArc.lean), [TwoFamiliesIntervals](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TwoFamiliesIntervals.lean) and [TwoFamiliesCuts](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TwoFamiliesCuts.lean) prove `cut_nested`, `Short.occurrences_le` and `Short.reciprocal`.
* [TwoFamiliesAverage](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TwoFamiliesAverage.lean) and [TwoFamiliesIntersecting](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TwoFamiliesIntersecting.lean) prove `Short.column_total`, `Short.bollobas` and `Short.size_le`.
* [TwoFamiliesColumns](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TwoFamiliesColumns.lean) and [TwoFamiliesShorter](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TwoFamiliesShorter.lean) give `ArrayCovers.short`, `ArrayCovers.prices` and `side_cap`.
* [TwoFamiliesBinary](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TwoFamiliesBinary.lean), [TwoFamiliesStar](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TwoFamiliesStar.lean) and [TwoFamiliesCapacity](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TwoFamiliesCapacity.lean) give `strength_two`, `rewrite_two_iff`, `wide_two_iff` and `sample35_counts`.

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.TwoFamiliesCapacity
lake env python3 -B ../../tools/witness-rigidity/replay.py TwoFamiliesCapacityAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/families/circle.py
~~~

[Declaration audit](../../../../TwoFamiliesCapacityAudit.lean) · [Independent check](circle.py)

The control exhausts the 71,965 intersecting antichains of nonempty short sets on two through six rows, checks 494,323 pairs of intervals with the same mark on circles up to 40 rows, and compares all 5,566 promised inputs in the 105-site example.

## Row budgets between the two extremes

Consider strength two, $n\ge2$ columns, and at most $w\ge2$ ones in each row. Define

* $M$ as the smallest number of rows realizing all four patterns on every pair,
* $C$ as the smallest number realizing the pattern 11 on every pair, with the same cap,
* $L$ as the least integer $m$ admitting an integer $k$ with $2k\le m$, $nk\le mw$ and $\binom mk\ge n$.

Then
$$
\max(C,L)\le M\le C+L+1.
$$
For any integer $t\ge2$ with $t\lfloor w/2\rfloor\ge n$, also $C\le\binom t2$ by partitioning into $t$ groups and taking all pairwise unions. For the DNF encoding, $M$ is exactly the minimum allowed term count at any width from $n+w(c+1)$ through $n+w(c+1)+c$. The interval between the two bounds on $M$ matters when the costs of separation and pair coverage are comparable.

### Why the lower bound rounds down

Let $m$ be the row count. The shorter sides have total size at most $mw$, since complementing decreases or preserves size. Write $p(s)=1/\binom{m-1}{s-1}$. On $1\le s\le \lfloor m/2\rfloor$ the differences $d_k=p(k)-p(k+1)$ are nonnegative and decreasing by $p(k+1)/p(k)=k/(m-k)$. Summing the supporting line at $k$ and using [the weighted inequality](#counting-the-shorter-sides) gives
$$
n p(k)+(nk-mw)d_k\le1,\qquad 1\le k<\lfloor m/2\rfloor.
$$
If $k=\lfloor mw/n\rfloor$ is below the middle, it is at least one, and $n p(k+1)\le1$. Consequently $n\le\binom{m-1}k\le\binom mk$. At or above the middle use $k=\lfloor m/2\rfloor$ and the unrestricted column bound. This proves $L\le m$ with no extra rows to correct for rounding.

### Construction

Use $m=L$ and a corresponding $k$. Choose $n$ distinct $k$-sets on $m$ sites minimizing the sum of squared degrees. If the degrees at $x,y$ differ by at least two with the larger at $x$, some set through $x$ has its image under the transposition of $x,y$ missing. Otherwise this transposition injects the sets through $x$ into those through $y$. Exchanging that set decreases the sum of squares. Thus every degree is at most $\lceil nk/m\rceil\le w$. This proves the balanced degree assertion for every feasible family size, independently of covering arrays.

Use the $k$-sets as column supports. Their directed differences give both 01 and 10. Append a pair cover and one blank row. This separates the construction into a completely separating system, a classical [dual antichain problem](https://ris.cdu.edu.au/ws/portalfiles/portal/27237104/Thesis_CDU_22697788_Phanalasy_O.pdf#page=18), and the additional two patterns. Ordinary [bounded separating systems](https://www.sciencedirect.com/science/article/pii/S0021980066800248) only require some disagreement on each pair.

### Verification with a row cap

* [TwoFamiliesConvex](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TwoFamiliesConvex.lean), [TwoFamiliesTangent](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TwoFamiliesTangent.lean) and [TwoFamiliesIncidence](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TwoFamiliesIncidence.lean) prove `slope_anti`, `supporting`, `Short.linear` and `Short.threshold`.
* [TwoFamiliesExchange](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TwoFamiliesExchange.lean), [TwoFamiliesMove](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TwoFamiliesMove.lean), [TwoFamiliesPotential](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TwoFamiliesPotential.lean) and [TwoFamiliesUniform](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TwoFamiliesUniform.lean) prove `exchange`, `fresh_improves` and `uniform_exists`.
* [TwoFamiliesPairCover](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TwoFamiliesPairCover.lean), [TwoFamiliesGroups](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TwoFamiliesGroups.lean), [TwoFamiliesMinimum](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TwoFamiliesMinimum.lean) and [TwoFamiliesThreshold](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TwoFamiliesThreshold.lean) give `assemble`, `grouped`, `sandwich`, `weighted_two_iff` and `finite_bounds`.

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.TwoFamiliesThreshold
lake env python3 -B ../../tools/witness-rigidity/replay.py TwoFamiliesThresholdAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/families/balance.py
~~~

[Declaration audit](../../../../TwoFamiliesThresholdAudit.lean) · [Independent check](balance.py)

The control solves all 15 instances with $2\le w\le n\le6$ by direct pattern covering. For $(n,w)=(5,3)$ both $C$ and $L$ are four and $M=6$. It exercises 6,785 degree exchanges in 780 constructions through 40 columns and checks that the numerical lower bounds rule out $L-1$ rows through 100 columns.
