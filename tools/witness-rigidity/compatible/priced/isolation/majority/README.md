# Positive width in signed DNFs

A disjunction of signed terms accepts every word with fewer than $d$ zeros. Under a product distribution with probability $p$ of one on each input bit, how often can it fail? The number of **positive literals** in each term gives a sharp product bound. Negative literals can be arbitrary.

## The local theorem

Start with any partial assignment $s$. Use independent Bernoulli$(p)$ bits on its free sites. Let $T$ be a DNF, and suppose every completion with fewer than $d$ **additional zeros** satisfies $T$. A term is live if some completion of $s$ satisfies it. Write $w_s(y)$ for the number of free positive literals in term $y$.

If the probability of failure is positive, there exist $d$ **distinct initially live terms** $S$ with
$$
\Pr[\neg T]\ \le\ \prod_{y\in S}\left(1-p^{w_s(y)}\right).
$$
This holds for $0\le p\le1$. In particular the $d$ largest initial positive widths suffice if the indicated terms exist. If fewer than $d$ terms are live, the failure probability is zero. When there are $d$ disjoint nonempty positive conjunctions, the product is exact. The number of new zeros necessary to falsify all of them is exactly $d$.

The equivalent upper-completion hypothesis in [PromiseDepthProduct](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PromiseDepthProduct.lean) quantifies over partial assignments extending $s$. Fill every unassigned site by one. This produces a word with precisely the zeros already fixed. Conversely any complete word is the upper completion of its own full restriction.

## Why signs and overlaps are safe

Choose a term true when all remaining bits are one. Every negative literal of this term has already been fixed to zero. Test the free positive literals until the first zero. Either the term succeeds, or exactly one new zero is fixed and this term dies permanently. The bits revealed before that zero are ones. The next term may depend on all these answers.

If every continuation after such a failure has failure probability at most $a$, the current failure probability is at most $(1-p^{w_s(y)})a$. The formal proof in [PromiseDepthTrial](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PromiseDepthTrial.lean) splits one coordinate at a time, retaining the condition on every continuation. It never multiplies marginal probabilities of overlapping terms. A continuation maximizing the residual probability gives the next step of the product proof. Live sets and free widths can only shrink. Hence the selected terms are distinct and each factor can be charged at its initial width.

Only counting terms true at the first upper completion would fail. On $n$ bits use the $n$ terms saying that bit $j$ is the first one. They accept every nonzero word, but the all-ones word activates just one of them. All $n$ terms are live and the bound gives the exact failure probability $(1-p)^n$.

## Counting exceptional terms

Suppose $T$ accepts every completion with fewer than $d+\ell$ new zeros and at most $\ell$ initially live terms have positive width greater than $w$. Then
$$
\Pr[\neg T]\le (1-p^w)^d .
$$
[PromiseDepthTail](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PromiseDepthTail.lean) proves this form by direct induction on $d+\ell$. A failed long term spends one unit of the exceptional allowance. Failure of any other term contributes a factor at most $1-p^w$. This version can count clauses still usable after a partial assignment without paying for the full input representation.

[Cook's analysis of promise majority](https://eccc.weizmann.ac.il/report/2020/122/download/#page=6) uses a restriction lemma attributed to Viola for a bounded-width sub-DNF. The hypothesis here is coverage of a Hamming ball around the upper completion. This permits testing only the remaining positive literals, including when a negative literal enables a term later. The same statement applies to the disjunction of all competing witnesses in a [filter containing a common witness](../banks/README.md).

## Verification

[PromiseDepthPins](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PromiseDepthPins.lean) and [PromiseDepthCounts](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PromiseDepthCounts.lean) define refinement, compatibility, the counts of pinned bits and the free positive widths. [PromiseDepthMean](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PromiseDepthMean.lean) and [PromiseDepthCompletion](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PromiseDepthCompletion.lean) implement finite product expectations and the exact split by a queried bit. [PromiseDepthLong](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PromiseDepthLong.lean) tracks the remaining terms.

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.PromiseDepthProduct
lake env python3 -B ../../tools/witness-rigidity/replay.py PromiseDepthProductAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/majority/tail.py
~~~

The independent truth-table check considers all DNFs on two bits and up to four terms on three bits, under every partial assignment. This gives 567,666 pairs of DNFs and restrictions. Where a falsifying completion exists it checks five biases, for 1,138,320 comparisons. It also checks the first-one example on twelve bits and a disjoint example of widths 1, 2, 3 and 4.
