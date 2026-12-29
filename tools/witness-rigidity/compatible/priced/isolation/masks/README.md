# Masks that preserve normalized products

An observation specifies a set $U(x)$ of positions in a Boolean word $x$. A deterministic computation that records every address it probes has the following **stability** property. Whenever $y$ agrees with $x$ on $U(x)$, one has $U(y)=U(x)$. The intersection of two stable observations can fail this property, as the [two-bit example](../percent/README.md#when-universality-of-the-product-fails) shows.

Which observations preserve product estimates for **every** admissible input law? Which can be subtracted from any such observation? The answers are two different classes.

## The classification

Fix finitely many sites. Call the mask **separated** if each pair of distinct words $x,y$ differs at some site $i$ where the two masks agree on membership.

$$
x_i\ne y_i,\qquad [i\in U(x)]=[i\in U(y)].
$$

Treat a word $x$ as a proposed splice of two source words. It must take the bit of source one on $U(x)$ and that of source zero elsewhere. The mask is allowed to depend on the proposed word itself.

The following conditions are equivalent.

1. The mask is separated.
2. Every pair of sources admits exactly one splice.
3. For every finite probability law $m$ on words and every row of neutral tests $T_i$, one has
   $$
   \mathbb E_m\prod_{i\in U(x)}T_i(x)=1.
   $$
4. The outmap $d(x)=x\mathbin{\mathrm{xor}}\mathbf1_{U(x)}$ gives a unique sink orientation of the Boolean cube.

The row condition at each $i$ says either $T_i$ is identically one, or every other test ignores bit $i$ and $\mathbb E_m[T_i f]=\mathbb E_m[f]$ for every $f$ ignoring that bit. Tests can be signed. They may use common information at untested sites. Correlated inputs and zero probabilities are allowed.

A second equivalence identifies **stability** exactly. An observation $O$ is stable if and only if $V\setminus O$ is separated for every separated $V$. In the reverse direction it suffices to test readers that always read one specified bit, then either read a fixed set of additional sites or read everything.

For example, on two bits let bit one be observed exactly when bit two is zero, and always leave bit two unobserved. This mask is separated. A difference at the second bit witnesses agreement on exclusion. When only the first bit differs, both words consult the same first-bit source. But the mask changes when an unobserved second bit changes, so it fails stability.

## Why these are the right conditions

### Arbitrary finite sources

Each site $i$ may have its own finite alphabet $X_i$. Use any nonempty finite set $C$ of sources. A routing rule $M(x)_i\in C$ chooses a source for the symbol at $i$. Separation says two distinct words differ at a site choosing the same source.

For a pool $p=(p_{ic})$, a solution satisfies $x_i=p_{i,M(x)_i}$. If separation fails, write both offending words into a common pool. Whenever both use the same cell they prescribe the same value. Conversely separation ensures uniqueness. To prove existence, fix a pivot source. Take its word $x$ and swap the pivot entry at each site with the entry requested by $M(x)$. The output pool admits $x$. Hence it recovers $x$ uniquely and all swaps can be reversed. The pool transformation is an injection of a finite set into itself and so is onto. This proves existence without any search bound.

For local weights $w_{ic}(u)$ in a commutative semiring with $\sum_u w_{ic}(u)=1$, unique splicing gives

$$
\sum_x \prod_i w_{i,M(x)_i}(x_i)=1.
$$

Each term is the total weight of the pools admitting $x$. All unused entries sum out. These sets of pools form a partition. Conversely, testing all point masses with natural-number weights reads off the number of solutions of each pool.

### Signed correction for dependent inputs

Fix an input $x$ and a site $i$. Assign source zero the point mass at $x_i$. Assign source one the signed weights

$$
T_i(x)\,\delta_{x_i}+(1-T_i(x))\,\delta_0.
$$

Their sum is one. Apply the semiring identity, then average over $x$. Fix a proposed word $y$ in this sum. Erase the correction terms $(1-T_i(x))\delta_0$ one site at a time. At each step the other factors ignore bit $i$ whenever the correction can be nonzero. Neutrality cancels the correction in expectation. After erasure only $x=y$ contributes, with the desired product on $U(y)$. This proves the full row identity.

Conversely, suppose two words fit the same pool. On $n$ bits give each entry of the pool its prescribed value with probability $1-1/(4(n+1))$, independently. Use source zero as input distribution and take the sitewise ratios of source one to source zero as tests. **All probabilities and tests are strictly positive.** Each of the two words contributes more than $3/4$ to the product mean by Bernoulli's inequality. Thus the mean exceeds $3/2$. This gives a finite counterexample without dividing by the probability of an impossible observation.

### Stable subtraction

Call two words compatible if they agree at every position both observe. With a stable mask one can complete both partial assignments simultaneously. Stability forces both masks to equal the mask of the common completion. In particular compatible words agree on every observed position of either word.

Conversely, this last agreement property implies stability. Suppose $y$ agrees on $O(x)$ but observes an extra position $i$. Flip $i$ at $x$. The flipped word and $x$ are compatible, so the flipped word cannot observe $i$. It remains compatible with $y$ since $x,y$ agreed on all of $O(y)$. But it now disagrees at the extra position observed by $y$. This contradiction gives inclusion in one direction, and reversing the words gives equality.

Subtract a stable $O$ from a separated $V$. An incompatible pair differs somewhere that both exclude after subtraction. On a compatible pair the subtracted sets agree, preserving a separating site of $V$.

If the agreement property fails at $i\in O(x)$ for a compatible pair $x,y$, take a reader that on seeing $x_i$ reads $O(y)$ as well, and otherwise reads all sites. Subtract $O$. At every differing site observed by $y$ in $O$, only $x$ now observes the site. At every other differing site, only $y$ does. The pair violates separation.

## Application to repeated addresses

Suppose $U$ is separated and $V,O$ are stable. To study $(U\cap V)\setminus O$, use the difference of the nested sets

$$
D=U\setminus O,\qquad E=U\setminus (V\cup O).
$$

Both are separated by stable subtraction. For a score $a_i$ bounded in absolute value by $b$, assume the factors $1+s a_i$ form a neutral row for every $s$. On any event $P$ of probability $\delta>0$, write $\mathbb E_P$ for conditional expectation. For $|\theta|b\le1/2$,

$$
\theta\,\mathbb E_P\sum_{i\in D\setminus E}a_i
\le 4\theta^2\,\mathbb E_P\sum_{i\in D}a_i^2 - 2\log\delta.
$$

Apply the product estimate with opposite signs on $D$ and $E$, use the logarithmic remainder $2\theta^2 a_i^2$ at each observed site, and use $E\subseteq D$. This retains the actual squared scores. Replacing the sum of squares by $b^2 n$ also halves both coefficients of the [four-set estimate](../percent/README.md#bias-on-a-shared-set). For the bipartite graph scores, with fixed shared active and live counts $r,e$ on one color,

$$
\theta(179r-e)\le128164\theta^2 n-2\log\delta.
$$

### Relation to prior work

The Boolean pair criterion after the xor change is the outmap characterization of [Szabó and Welzl](https://page.mi.fu-berlin.de/szabo/PDF/uso.pdf). The box interpretation is related to the correspondence between unique sink orientations and periodic cube tilings in [Borzechowski, Doolittle and Weber](https://arxiv.org/abs/2211.06072), particularly Theorem 6 and Section 2.4. The Lean proof also derives the characterization from unique sinks. To prescribe a new outgoing bit on a face, look at its two facets perpendicular to that bit. Each has exactly one candidate for the other prescribed bits. Exactly one satisfies the old prescription on the new bit, so the other satisfies the changed prescription.

The results here connect this combinatorial condition to arbitrary local alphabets, neutral tests on dependent inputs, and the precise threshold for subtracting another observation. The [independent-set application](../percent/README.md) uses the distinction between stability and separation. Neither unique existence nor the expectation identity bounds the computational cost of finding a splice or the size of an unrestricted circuit.

## Theorem map and checks

| Sources | Result |
|---|---|
| [SpliceMask](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/SpliceMask.lean), [SpliceWeight](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/SpliceWeight.lean), [SplicePoint](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/SplicePoint.lean) | Pool permutation, weight identity, point-mass converse |
| [SpliceStable](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/SpliceStable.lean) | Stability exactly characterizes universally valid subtraction |
| [SpliceTilt](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/SpliceTilt.lean), [SpliceRow](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/SpliceRow.lean) | Signed correction and the general neutral row theorem |
| [SpliceLikelihood](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/SpliceLikelihood.lean), [SpliceUniversal](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/SpliceUniversal.lean) | Positive product countertests and both universal characterizations |
| [SpliceCube](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/SpliceCube.lean), [SpliceSink](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/SpliceSink.lean) | Consistency, unique patterns on every face, equivalence with the product identity |
| [SpliceDeviation](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/SpliceDeviation.lean), [SpliceBias](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/SpliceBias.lean), [SpliceBalance](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/SpliceBalance.lean) | Squared scores, two-term conditional bound, graph specialization |

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.SpliceBalance Mettapedia.Combinatorics.WitnessRigidity.SpliceSink
lake env python3 -B ../../tools/witness-rigidity/replay.py SpliceBalanceAudit SpliceSinkAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/masks/masks.py
~~~

Any separated mask must pass the single-bit test. On three bits this leaves 4,096 candidates. Direct enumeration gives 744 separated masks, including 154 stable ones. All 3,352 remaining candidates have a positive countertest above $3/2$. The control independently checks splicing, sinks on every face, two signed rows on a correlated distribution, and all 19 distinct branching readers needed for the subtraction test. With two binary sites and three sources it checks 81 candidates and finds 45 separated rules.

## Adaptive choice and majorization

Suppose several options at each position allocate the same total mass to the local symbols. Some options can concentrate mass on a few symbols. Others can spread it evenly. Which comparisons between their distributions remain valid when the choice can depend on the whole word?

Write $u\succeq v$ if a doubly stochastic matrix sends $u$ to $v$. Thus $u$ is the more concentrated vector. See [Tropp, Matrix Analysis, Lecture 3](https://www.tropp.caltech.edu/notes/Tro22-Matrix-Analysis-LN.pdf#page=40) for the ordinary real-vector characterization. For source vectors $u_{ic}$ and mask $M$, define
$$
U_M(y)=\prod_i u_{i,M(y)_i}(y_i).
$$
All index sets are finite. The sets of sources are nonempty. Different sites may have different alphabets.

**Two-mask theorem.** Let $M,N$ be separated, possibly using different sets of sources. If $u_{ic}\succeq v_{ib}$ for every site $i$ and every pair of options $c,b$, then $U_M\succeq V_N$. The masks may depend on their respective words simultaneously, with no prescribed evaluation order. The matrices in the formal version can have entries in a partially ordered commutative ring satisfying the ordered ring laws.

[SpliceTransport](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/SpliceTransport.lean) gives a witness. If $D_{ibc}$ sends $u_{ic}$ to $v_{ib}$, use
$$
D(x,y)=\prod_i D_{i,N(x)_i,M(y)_i}(x_i,y_i).
$$
For each fixed $x$, the row sum is one by splicing with $M$. For fixed $y$ use $N$ for the column sum. For the image of $U_M$, multiply the local kernel entries by $u_{ic}(y_i)$. The local sum over $y_i$ becomes $v_{i,N(x)_i}(x_i)$ independently of $c$. The common-total identity below gives $V_N(x)$.

The fixed-mask case recovers the usual tensor argument. Related work on [conditional majorization](https://arxiv.org/abs/1506.07124) studies mixing with classical side information. Here the control indices come from the input and output words of the transport matrix itself. Separation is the precise condition for a uniform guarantee with arbitrary local options.

### Exact converse

[SpliceBounds](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/SpliceBounds.lean) and [SpliceMajorization](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/SpliceMajorization.lean) prove that each of the following properties separately characterizes separation, already over rational vectors.

* Whenever a fixed vector at every site majorizes all options there, its ordinary product majorizes the adaptive product.
* Whenever all options at every site majorize a fixed vector there, the adaptive product majorizes the ordinary product of those fixed vectors.

For either converse take options that are point masses. They are permutations of one another, and a doubly stochastic matrix preserves total mass. A missing splice would give total zero instead of one. By [SpliceCover](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/SpliceCover.lean) existence for every pool already implies uniqueness. Every fitting word gives a preimage under the pivot swap map. Surjectivity of that finite self-map gives injectivity, and the original pivot entries recover the word.

### Common totals, including zero

If $\sum_a w_{ic}(a)=t_i$ independently of $c$, then over a commutative ring
$$
\sum_x\prod_i w_{i,M(x)_i}(x_i)=\prod_i t_i .
$$
[SpliceSignedPool](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/SpliceSignedPool.lean) constructs a signed joint distribution at each site. Place total $t_i$ at a fixed constant tuple. For each source and symbol move its prescribed mass from this tuple to the point obtained by changing just that source to the given symbol. Each move preserves the other marginals. This uses no division, positivity or nonzero-total assumption. [SpliceCommon](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/SpliceCommon.lean) sums the products of these joint masses over the disjoint sets of pools fitting each word and handles empty alphabets separately.

### Equality at a capacity

For rational vectors and $D u=v$, the [excess load](../service/README.md#the-complete-curve) satisfies $\sum_x(v_x-k)_+\le\sum_y(u_y-k)_+$ for every rational $k$. [SpliceThreshold](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/SpliceThreshold.lean) gives an exact equality test. Whenever $D(x,y)>0$, an input strictly above $k$ must go to an output strictly above $k$, and likewise below. A tied input can go to either side. An output exactly at $k$ can receive positive weight only from tied inputs if equality holds.

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.SpliceThreshold
lake env python3 -B ../../tools/witness-rigidity/replay.py SpliceThresholdAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/masks/transport.py
~~~

The control checks 744 pairs of separated three-bit masks by explicit integer-scaled matrix multiplication. It checks row sums, column sums, the transported vectors and all price breakpoints, finding 6,964 strict capacity comparisons. It also checks signed common totals including zero. Each of the 3,352 other masks in the single-site search fails on a point-mass pool.

## Which signed tables have invariant totals?

Suppose a score $D(c,x)$ is specified jointly on the full vector of source choices $c$ and the word $x$. Neither positivity nor factorization is assumed. The alphabet and choice set are finite and nonempty. Values can lie in **any abelian group**, including groups with torsion. For a rule $M$ set
$$
T_M(D)=\sum_x D(M(x),x).
$$
The following three properties are equivalent.

1. $T_M(D)$ is independent of the separated rule $M$.
2. Summing out any one symbol $x_i$ makes the result independent of $c_i$, for every fixed setting of all remaining entries. These are the no-signalling equations.
3. $D$ is a finite sum of signed deterministic local responses. Such a response puts a fixed group element on $x_i=p_i(c_i)$ for all $i$ and zero elsewhere.

**Why local tests suffice.** Compare a constant mask to one which changes its choice at a single site on one prescribed tuple of the remaining symbols. Both are separated. Their difference in total is exactly the difference of the corresponding one-site sums. Thus even these tests force all the equations. Conversely, every deterministic response contributes its fixed value exactly once by unique splicing.

**Why the equations suffice.** Choose a reference choice $a_0$ and reference symbol $b$. At one site the local table can be reconstructed from its entries $D(a,t)$ by giving each entry the following coefficient at $(c,z)$.
$$
[\,z=(\text{if }c=a\text{ then }t\text{ else }b)\,]-[a\ne a_0][z=b].
$$
The first term includes the desired entry and extra mass at $b$. After subtraction the extra is the difference of the sums for $a_0$ and $c$, hence zero. Each term is a deterministic response or its negative. Pinning the site's entries preserves the remaining equations. Induct on the remaining sites. This argument uses addition and subtraction alone.

[The sheaf-theoretic structure of non-locality and contextuality](https://arxiv.org/abs/1102.0264) proves the real linear span correspondence for general measurement covers. Here the setting is a product of local choice sets, with an explicit abelian-group expansion. The connection to [classical processes](https://arxiv.org/abs/1507.01714) and [multisystem measurements](https://eprints.whiterose.ac.uk/id/document/2998883) identifies the distinction between sequential and simultaneous tests. In the [isolation application](../choices/README.md#three-sites) a table dominated by the deficiency at every entry certifies a lower bound for all valid choices. Whether the best such certificate is sharp requires a separate argument.

| Sources | Result |
|---|---|
| [SplicePivot](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/SplicePivot.lean) and [SpliceLine](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/SpliceLine.lean) | Reconstruct a site by signed local responses |
| [SpliceSpan](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/SpliceSpan.lean) | Equality of the generated subgroup and the group of no-signalling tables |
| [SpliceContraction](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/SpliceContraction.lean) | Test equality of arbitrary additive maps on the generators |
| [SpliceSignal](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/SpliceSignal.lean) | Characterize all tables with invariant total by comparing one changed line at a time |

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.SpliceSignal
lake env python3 -B ../../tools/witness-rigidity/replay.py SpliceSignalAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/masks/signals.py
~~~

The control checks all 65,536 two-site binary tables modulo two, including a table with equal totals under all fixed choices and different totals under adaptive choices. On three sites it independently computes dimensions over the two-element field. The response span has dimension 27. The marginal constraints and the 744 separated-mask comparisons each span the same 37-dimensional space of constraints on the 64 entries.
