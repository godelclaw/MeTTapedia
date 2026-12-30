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

[Cook's analysis of promise majority](https://drops.dagstuhl.de/storage/00lipics/lipics-vol182-fsttcs2020/LIPIcs.FSTTCS.2020.19/LIPIcs.FSTTCS.2020.19.pdf#page=6) uses a restriction lemma attributed to Viola for a bounded-width sub-DNF. The hypothesis here is coverage of a Hamming ball around the upper completion. This permits testing only the remaining positive literals, including when a negative literal enables a term later. The same statement applies to the disjunction of all competing witnesses in a [filter containing a common witness](../banks/README.md).

## Verification

[PromiseDepthPins](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PromiseDepthPins.lean) and [PromiseDepthCounts](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PromiseDepthCounts.lean) define refinement, compatibility, the counts of pinned bits and the free positive widths. [PromiseDepthMean](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PromiseDepthMean.lean) and [PromiseDepthCompletion](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PromiseDepthCompletion.lean) implement finite product expectations and the exact split by a queried bit. [PromiseDepthLong](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PromiseDepthLong.lean) tracks the remaining terms.

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.PromiseDepthProduct
lake env python3 -B ../../tools/witness-rigidity/replay.py PromiseDepthProductAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/majority/tail.py
~~~

The independent truth-table check considers all DNFs on two bits and up to four terms on three bits, under every partial assignment. This gives 567,666 pairs of DNFs and restrictions. Where a falsifying completion exists it checks five biases, for 1,138,320 comparisons. It also checks the first-one example on twelve bits and a disjoint example of widths 1, 2, 3 and 4.

## A finite bound for circuits with sharing

Write a depth-three circuit as an AND of $K$ DNFs on $n$ bits. The middle gates choose arbitrary subsets of a shared pool of $M$ signed conjunctions. The same conjunction may feed every DNF. Constants and single literals are allowed. The circuit must reject words with at most $\varepsilon n$ ones and accept words with at most $\eta n$ zeros. Here $0<\varepsilon,\eta$ and $\varepsilon+\eta<1$.

Choose $\delta>0$ with $8\delta<\min(\varepsilon,\eta)$ and $\delta^2 n\ge4$. For any $U\ge\max(1,\log(K/\delta))$, put
$$
x=\varepsilon-8\delta,\qquad y=1-\eta+8\delta,\qquad
g(x,y)=\frac{\log(1/y)}{\log(y/x)}.
$$
All logs are natural. [PromiseDepthRate](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PromiseDepthRate.lean) proves
$$
\log M\ \ge\ 2\log n + g(x,y)\big(\log n-\log(2U/\delta)\big)
                   -\log(8U/\delta^3)-\log(1/y).
$$
The charge for a shared conjunction is paid once, irrespective of how many middle gates use it. If $K$ is polynomial, $U$ can be logarithmic. The unshifted exponent suggested by this bound is $2+g(\varepsilon,1-\eta)$.

### Pricing a partial assignment

Fix each input independently to zero with probability $\alpha=\eta-6\delta$, to one with probability $\beta=\delta$, and leave it free otherwise. Set $u=1-\alpha-\beta$, $a=1/y$, $c=1+\delta$. Price an incompatible term at zero. Price a live term at $a^w c^f$, where $w$ is its remaining positive width and $f$ its total number of free literals. On each positive site the expected factor is $\beta+uac\le1$. On each negative site it is $\alpha+uc\le1$. These inequalities are the entire requirement on the local prices.

The expected sum of prices is at most $M$. Each of the two pin counts has variance at most $n$. There is a restriction $s$ with total price at most $2M$ and both counts within $\delta n$ of their means. Indeed, minimize the total price times $(\delta n)^2$ plus $2M$ times the sum of the two squared deviations. Its expectation is at most $2M(\delta n)^2$. See [PromiseDepthMoments](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PromiseDepthMoments.lean), [PromiseDepthRandom](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PromiseDepthRandom.lean), [PromiseDepthPrice](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PromiseDepthPrice.lean) and [PromiseDepthFreeze](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PromiseDepthFreeze.lean).

### Why some large group of terms must remain

Allow any further restriction $q$ of at most $R=\delta n$ free sites. Put $d=\ell=\lfloor\delta n\rfloor$ and $p=x/y$. A DNF is **viable at $q$** if it can still be false and currently has more than $\ell$ live terms of positive width greater than $w$. Choose $w$ so that
$$
K(1-p^w)^d \le \delta.
$$
The high-input promise guarantees every DNF on all completions with fewer than $d+\ell$ new zeros. If none is viable, each DNF fails with probability at most $(1-p^w)^d$ under the $p$-biased free completion. This uses the local theorem above and includes the case where the restriction has made the DNF identically true.

For every word the number of ones plus $n$ times the number of failed DNFs is at least $\varepsilon n$, by the low-input promise. Under the assumed lack of viable DNFs its expectation is at most
$$
3\delta n+(1-\eta+7\delta)np+n\delta<\varepsilon n.
$$
Thus the viable set is nonempty for **every** allowed extension. It can only shrink under further restriction. It must be recomputed at the new restriction. For example, $(x_1\land x_2)\lor(x_3\land x_4)$ still has falsifying completions after setting $x_1=x_3=1$, but loses both terms of width two. See [PromiseDepthExtensions](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PromiseDepthExtensions.lean) and [PromiseDepthViable](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PromiseDepthViable.lean).

### Charging shared gates

Let $m(q)$ be the number of viable DNFs. Minimize
$$
R\log m(q)+2U\,|\text{additional sites fixed by }q|.
$$
Comparison with $s$ shows that the minimizer fixes at most $R/2$ additional sites. Suppose a term belongs to $h$ viable DNFs as a currently live long term. It had $f$ free literals at $s$. If $f\le R/2$, forcing the term true is affordable and removes at least $h$ viable DNFs. By minimality and $-\log(1-t)\ge t$,
$$
Rh\le 2Uf\,m(q).
$$
If $f>R/2$, this bound follows directly from $h\le m(q)$ and $U\ge1$.

There are at least $\ell m(q)$ incidences. Each contributing term had initial price at least $a^w\delta f$, since $(1+\delta)^f\ge1+\delta f$. Sum the last inequality over the terms, use the initial price budget, then cancel the positive factor $m(q)$. The result is
$$
a^w\delta R\ell\le 4UM,\qquad a^w\delta^3 n^2\le 8UM.
$$
[PromiseDepthPotential](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PromiseDepthPotential.lean), [PromiseDepthSharing](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PromiseDepthSharing.lean) and [PromiseDepthIncidence](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PromiseDepthIncidence.lean) prove these steps. [PromiseDepthFinite](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PromiseDepthFinite.lean) allows general prices, thresholds and budgets. [PromiseDepthShift](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PromiseDepthShift.lean) specializes them. Finally [PromiseDepthCutoff](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PromiseDepthCutoff.lean) takes
$$
w=\max\left(0,\left\lfloor\frac{\log(\delta n/(2U))}{\log(y/x)}\right\rfloor\right)
$$
and accounts for rounding. This choice satisfies the error inequality even when $w=0$.

For comparison, [Cook, Theorems 3 and 4](https://drops.dagstuhl.de/storage/00lipics/lipics-vol182-fsttcs2020/LIPIcs.FSTTCS.2020.19/LIPIcs.FSTTCS.2020.19.pdf#page=3) gives superquadratic lower bounds for monotone and general depth-three promise majority. In the symmetric case the reported exponents above two are $\log(1-\varepsilon)/\log\varepsilon$ and $\log(1-\varepsilon^2)/(2\log\varepsilon)$ respectively. The argument here prices the remaining positive width after restriction, tests terms at the upper completion, and recomputes the viable set before charging shared terms.

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.PromiseDepthRate
lake env python3 -B ../../tools/witness-rigidity/replay.py PromiseDepthRateAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/majority/restrictions.py
~~~

The independent control enumerates 177,147 term and restriction pairs with rational probabilities, checking 729 exact prices. It tests 5,292 term extensions, including 834 with a term shared by multiple viable DNFs. A separate floating-point check illustrates the loss from the finite parameters.

## The exact fixed-gap exponent

Let $S_{\land}(n,\varepsilon,\eta)$ be the minimum number of gates in the preceding model, charging $1+K+M$. For $S_{\lor}$ use an OR of CNFs with shared signed clauses. For either sign policy, arbitrary signs or only positive literals, and **fixed** $\varepsilon,\eta>0$ with $\varepsilon+\eta<1$, the limits are
$$
\lim_{n\to\infty}\frac{\log S_{\land}}{\log n}=2+g(\varepsilon,1-\eta),\qquad
\lim_{n\to\infty}\frac{\log S_{\lor}}{\log n}=2+g(\eta,1-\varepsilon).
$$
See [PromiseDepthSharp](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PromiseDepthSharp.lean), theorems `andTop_limit`, `orTop_limit` and `sharp`. At symmetric thresholds $\varepsilon=\eta=1/3$, the exponent is $\log_2 6$, approximately $2.585$. The lower bound allows arbitrary sharing. The upper construction even gives a monotone formula if repeated input reads are allowed. The gap here is a worst-case promise on every word on the two sides. There is no assumption of random input, no error allowance on those words, and no uniform generation requirement for the circuit family.

### From the finite bound to a minimum

Choose any $z<2+g(\varepsilon,1-\eta)$. By continuity there is a constant $\delta>0$ small enough to preserve this strict inequality with the shifted arguments. Either $\log K\ge z\log n$ or we can use $U=\max(1,z+1)\log n$ for large $n$. After division by $\log n$, both logarithmic losses involving $U$ tend to zero. This proves an eventual lower bound $n^z$ for **every** circuit in the model. [PromiseDepthLimit](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PromiseDepthLimit.lean) and [PromiseDepthLower](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PromiseDepthLower.lean) take these limits explicitly.

The dual circuit keeps the same names, incidence sets and literal signs, and replaces every AND by OR and every OR by AND. On $x$ it computes the complement of the old answer at the bitwise complement of $x$. [PromiseDepthDual](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PromiseDepthDual.lean) proves equality of the entire sets of feasible sizes at swapped thresholds, including the monotone case. [PromiseDepthOptimum](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PromiseDepthOptimum.lean) proves the minima are attained for $n>0$. At unequal thresholds the swap matters even at $n=3$. For example, separating weight zero from weight at least two costs four gates with AND on top and three with OR on top under this convention.

### A counting proof of the matching construction

Write $x=\varepsilon$ and $y=1-\eta$. For $n\ge1$ put
$$
k=2n+2,\qquad
w=\left\lceil\frac{\log(8k)}{\log(y/x)}\right\rceil,\qquad
m=\lceil y^{-w}\rceil.
$$
Use $k$ DNFs, each with $mk$ conjunctions, each conjunction sampling $w$ independent uniform coordinates with replacement. All occurrences are positive. Repetitions within a term disappear when it is encoded as a partial assignment.

* A high input hits a single term with probability at least $y^w\ge1/m$. A group of $m$ terms misses with probability at most $1/2$. Some DNF misses with probability at most $k2^{-k}$.
* On a low input each DNF hits with probability at most $mkx^w\le1/2$. All DNFs hit with probability at most $2^{-k}$.

Since $2^n(1+k)<2^k$, a single table works on all promised inputs. [PromiseDepthTable](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PromiseDepthTable.lean), [PromiseDepthErrors](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PromiseDepthErrors.lean) and [PromiseDepthExistence](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PromiseDepthExistence.lean) count the finite tables directly, using [SelectiveBankCount](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/SelectiveBankCount.lean) and [SelectiveBankCluster](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/SelectiveBankCluster.lean). The estimate in [PromiseDepthWidths](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PromiseDepthWidths.lean) and [PromiseDepthUpper](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PromiseDepthUpper.lean) is
$$
\log(1+k+mk^2)\le(2+g(x,y))\log n+\log 96+g(x,y)\log 32+\log(1/y).
$$
On symmetric promises the upper exponent agrees with the Ajtai bound given in [Cook, §1.1](https://drops.dagstuhl.de/storage/00lipics/lipics-vol182-fsttcs2020/LIPIcs.FSTTCS.2020.19/LIPIcs.FSTTCS.2020.19.pdf#page=2). The key issue is attaining the same exponent from below with signed terms and sharing. Exact majority has different thresholds depending on $n$. For comparison, [Lecomte and Ramakrishnan, Theorem 1](https://arxiv.org/abs/2609.34029) give depth-three size $\exp(O(\sqrt n))$ even for any symmetric function. The fixed-parameter limit here cannot be specialized by simply substituting a varying gap.

The formal gate model counts one gate for a one-literal bottom term and one middle gate for a singleton DNF, and allows empty layers. Direct literal inputs to middle gates can be handled by sharing at most $2n$ singleton terms. Direct input literals at the AND output can pass through one extra conjunction and a singleton DNF. A direct conjunction at the output can use a singleton DNF. These changes have at most linear overhead in $n$ and the original gate count. Counting wires instead of gates also gives the same fixed exponent for these alternating circuits without unused gates, since each gate except the output feeds a wire and the upper construction uses at most $w=O(\log n)$ input wires per term. The Lean size theorems count gates.

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.PromiseDepthSharp
lake env python3 -B ../../tools/witness-rigidity/replay.py PromiseDepthSharpAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/majority/gates.py
~~~

The control enumerates the minima on one to three bits for all integral promise thresholds in range and both sign policies. It evaluates 72,353 ordered tables on all words, checks the exact acceptance counts, then checks the two rounding inequalities with integers on 9,880 threshold pairs.

## Simultaneous shrinking gaps

Let the input weights be at most $(1/2-\Delta)n$ or at least $(1/2+\Delta)n$. The half-gap $\Delta=\Delta(n)$ is eventually positive and tends to zero. Suppose
$$
\frac{\log(1/\Delta)}{\log n}\longrightarrow 0.
$$
This includes $\Delta=1/\log n$. For the minimum gate count $S$ in **each** of the four models above, [PromiseDepthShrinking](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PromiseDepthShrinking.lean) proves
$$
\frac{\Delta\log S}{\log n}\longrightarrow\frac{\log 2}{4},
\qquad \Delta\log S\longrightarrow+\infty .
$$
Thus the coefficient is about $0.173287$ with this half-gap convention. With the full gap $2\Delta$ multiplying $\log S$, it doubles. In particular no finite $n$-independent coefficient in $\exp((c+o(1))/\Delta)$ can cover these worst-case promises.

### Why the two limits can be taken together

Write $L=\log n$, $\delta=\Delta/L$ and $U=2/\delta$. If $\delta\log K\ge1$ then the normalized cost is at least one. Otherwise $\log(K/\delta)\le U$ by $\log(1/\delta)\le1/\delta$. For the lower bound write $r=\Delta+8\delta$, $x=1/2-r$, $y=1/2+r$ and $D=\log(4/\delta^2)$. The two loss terms $\log(2U/\delta)$ and $\log(8U/\delta^3)$ become $D$ and $2D$. The lower estimate on the normalized cost in this second case is exactly
$$
2\Delta+\Delta g(x,y)(1-D/L)-2\Delta D/L-\delta\log(1/y).
$$
For $x,y>0$ the elementary bounds $(y-x)/y\le\log(y/x)\le(y-x)/x$ give $\log(y/x)/\Delta\to4$. This holds both with the shift and with $r=\Delta$. Hence $\Delta g(x,y)\to(\log 2)/4$ in both estimates. The remaining terms of the normalized upper bound vanish, including the additive cost proportional to $g$.

More generally if $\log(1/\Delta)/L\to a$ with $0\le a<1/2$, then $D/L\to 2a$. In particular $D<L$ eventually, which supplies the needed $\delta^2 n\ge4$. For this range the proof gives
$$
(1-2a)\frac{\log 2}{4}\le
\liminf\frac{\Delta\log S}{L}\le
\limsup\frac{\Delta\log S}{L}\le\frac{\log 2}{4}.
$$
Only $a=0$ gives equality by this argument. At $\Delta=n^{-1/2}$ the pin-count condition actually fails. Substituting $\Delta=1/n$ into the sharp simultaneous formula would also violate the depth-three upper bound for exact majority.

[PromiseDepthSlope](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PromiseDepthSlope.lean) and [PromiseDepthLoss](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PromiseDepthLoss.lean) evaluate the slope and the loss. [PromiseDepthScale](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PromiseDepthScale.lean) and [PromiseDepthVary](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PromiseDepthVary.lean) handle the lower bound and the large-fan-in case. [PromiseDepthSqueeze](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PromiseDepthSqueeze.lean) and [PromiseDepthShrinking](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PromiseDepthShrinking.lean) compare with the finite upper bound and take the limit.

### Which comparison applies

The [OpenGoat question](https://opengoat.com/c/pnp/t/eae2e2f2da9ccefd92800d87b4c4d37a1a6251d624746506b2eb86d781af9877) asks about a constant for depth three. Finn-Fengming's earlier discussion correctly distinguishes symmetric duality and the need to specify a size scale. The fixed-gap equality and the joint limit above address the worst-case interpretation. [Viola](https://www.khoury.northeastern.edu/home/viola/papers/BPvsE.pdf) gives a bottom fan-in lower bound and a uniform construction for a constant promise gap. [Amano](https://arxiv.org/abs/0902.0047) considers approximation allowing errors on a fraction of inputs. Those two results have different error criteria and do not give matching exponents for this optimization problem. Distinguishing two biased product distributions with bounded error is yet another criterion, as in [Limaye et al.](https://arxiv.org/abs/1809.04092). We make no claim about its sharp constant.

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.PromiseDepthShrinking
lake env python3 -B ../../tools/witness-rigidity/replay.py PromiseDepthShrinkingAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/majority/limits.py
~~~

The numerical control evaluates the original and simplified bounds separately with high precision, including three positive values of $a$. It checks the failed pin-count condition at the endpoint. The limit proofs are independent of these evaluations.
