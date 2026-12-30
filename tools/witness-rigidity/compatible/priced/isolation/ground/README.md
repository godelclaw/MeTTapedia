# Ground sets of intersecting set pairs

Write the smaller side of a pair first. Let $G$ be a family of distinct $t$-sets, with a set $C_A$ for each $A\in G$. Assume
$$
A\cap C_A=\varnothing,\qquad A\cap C_B\ne\varnothing \quad(A\ne B),\qquad t+|C_A|\le D.
$$
The ground set is $\bigcup_A(A\cup C_A)$. Indexing by $A$ loses nothing, since duplicate first entries would violate the intersection conditions.

The starting point is the [Bollobás inequality and its load bound](../persistent/README.md#a-bound-on-the-total-load-of-a-set-pair-system). The ground-set problem and the construction using all $t$-subsets of a common set appear in [Iarovikova, Kupavskii, Liu, Lobatskii and Shubin, Construction 2 and Theorem 2](https://arxiv.org/pdf/2611.36499#page=2). Their asymptotic result covers all ratios of the side sizes, including equal sizes. They also explain why the original proposed exact formula fails in the balanced case. We study the regime of fixed $t$.

## Controlling the first part of a random order

Let $S$ contain every member of $G$. Choose $T\subseteq S$ of size $t+1$, a disjoint set $X\subseteq S$ of size at most $D$, and any prescribed ordering of $T$. Insert
$$
M=2(1+2^{t+1})(2t+2)!\,D
$$
stop symbols into a uniform random ordering of $S$. Call the sites before the first stop early. With probability at least
$$
\frac{1}{2(t+1)!\binom{M+t+1}{t+1}},
$$
all of the following hold.

* All sites of $T$ are early in the prescribed order.
* No site in $X$ is early.
* Every entirely early member of $G$ is contained in $T$.

The proof is finite. At each step choose uniformly among the remaining sites and the stop symbols. If a stop wins, order the remaining sites uniformly after the threshold. In Lean this constructs an averaging operator with the required order probabilities. The chance a given $a$-set is early is $1/\binom{M+a}{a}$, and requiring a specific order divides it by $a!$. The formal lower bound also allows ties among the prescribed priorities.

For any $s$-set $Y$ with $s\le t$, at most $\binom{D-s}{t-s}$ members of $G$ contain $Y$. Delete $Y$ from each such member and apply Bollobás to the resulting pairs. For each possible intersection $Y=B\cap T$ with $B\not\subseteq T$, put $r=t-|Y|\ge1$. There are at most $D^r$ candidates of this type. Requiring $T\cup B$ to be early costs a factor at most $(2t+2)!/M^r$ relative to requiring $T$ early in a given order. Sum over the at most $2^{t+1}$ intersections and one further term for the forbidden sites in $X$. The choice of $M$ leaves at least half the ordered probability. If $D=0$, the family and $X$ are empty and the order condition alone suffices.

### Verification

* [PairGroundDraw](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PairGroundDraw.lean), [PairGroundEarly](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PairGroundEarly.lean), [PairGroundMark](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PairGroundMark.lean) and [PairGroundSample](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PairGroundSample.lean) give `draw_uniform`, `draw_marked`, `draw_sorted`, `sample` and `weight_hi`.
* [PairGroundRows](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PairGroundRows.lean), [PairGroundRisk](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PairGroundRisk.lean), [PairGroundExclude](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PairGroundExclude.lean) and [PairGroundControl](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PairGroundControl.lean) give `Rows.codegree`, `slice_bound`, `clear_charge` and `controlled`.

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.PairGroundControl
lake env python3 -B ../../tools/witness-rigidity/replay.py PairGroundControlAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/ground/sampling.py
~~~

[Declaration audit](../../../../PairGroundControlAudit.lean) · [Independent check](sampling.py)

The independent check uses rational probabilities of the stop position and enumerates all permutations on six sites for each of 510 ordered targets at $t=1,2,3$. It also verifies the formulas for the inclusion probabilities through 19 sites.

## Missing replacements measure a deficit

For each $A\in G$, count pairs $(x,y)\in A\times C_A$ for which $A-\{x\}+\{y\}$ is absent from $G$. Write $M_0$ for the sum of these counts. Put $s_t=2(1+2^{t+1})(2t+2)!$ and $N=s_tD$. Then
$$
\frac{M_0}{(t+1)!\binom{N+t+1}{t+1}}
\le 2(t+1)\left(1-\sum_{A\in G}\binom{t+|C_A|}t^{-1}\right).
$$
This strengthens the ordinary inequality by charging each missing replacement to orders on which **no** row has all its first sites before all its second sites. The proof was developed jointly with GödelClaw.

Apply the preceding initial-segment estimate to $T=A\cup\{y\}$ and $X=C_A\setminus\{y\}$. Require $A\setminus\{x\}$ first, then $y$, then $x$. This rules out the event for $A$. If some other $B$ succeeds, then $C_B$ meets $A$, so all sites of $B$ are early. They must lie in $T$. Since $x$ is the last site of $T$, $x\notin B$. Thus $B$ is precisely the missing replacement. For a fixed ordering, all charged first entries are $t$-subsets of the same $T$ from any one charge, giving at most $t+1$ choices. For each such entry, $x$ must be its last site and $y$ the only early site of its second entry.

For the integer version put $m_A=t+|C_A|$ and
$$
L=H_t(D)-\sum_A (D-m_A),\qquad H_t(D)=\max_m\binom mt(D-m).
$$
The loss $L$ is nonnegative. It dominates $H_t(D)$ times the ordinary Bollobás deficit. For $D\ge4(t+1)$ the estimate above implies
$$
M_0\le 2(t+1)(s_t+1)^{t+1}4^{t+1}t!\, L.
$$
The constant was chosen for simple integer estimates. Independently, each row for which $2\cdot4^{t+1}t!\,m_A\le D$ consumes at least $D$ units of loss for $t\ge1$. Both bounds apply to the same $L$ and need no randomness in the input.

### Verification of the deficit bounds

* [PairGroundSwap](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PairGroundSwap.lean), [PairGroundCharges](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PairGroundCharges.lean) and [PairGroundDeficit](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PairGroundDeficit.lean) give `Mark.none`, `amount_one`, `active_bound` and `deficit`.
* [PairGroundLoss](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PairGroundLoss.lean) and [PairGroundPenalty](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PairGroundPenalty.lean) give `peak_lower`, `Rows.unspent`, `Rows.misses_le`, `Rows.penalty` and `tiny_cost`.

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.PairGroundPenalty
lake env python3 -B ../../tools/witness-rigidity/replay.py PairGroundPenaltyAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/ground/swaps.py
~~~

[Declaration audit](../../../../PairGroundPenaltyAudit.lean) · [Independent check](swaps.py)

The control exhausts the set-pair systems on four sites for each common first size $t=1,2,3$, all orders and all initial segments. Every missing replacement received a charge. For $t=2$, dropping the exclusion of other early rows would have made 144 false charges.

## A linear remainder for the ground set

For each fixed $t\ge1$ and all sufficiently large $D$, the union of **both** entries of all pairs has size at most
$$
H_t(D)+2\bigl(16\cdot 4^{t+1}t!\bigr)^t t!\,D.
$$
This gives a linear error for fixed smaller-side size. The leading term agrees with [Theorem 2 of Iarovikova et al.](https://arxiv.org/pdf/2611.36499#page=2) after setting their $(a,b)=(D-t,t)$ and $s=D-m$. The constant in our error term is large. The proof uses the quantitative deficit above and a growth estimate for the families of subsets of the rows.

Let $U=\bigcup G$. First intersect all second entries with $U$, which preserves every required intersection. In the rest of the argument $C_A$ denotes this restricted entry. At most $\sum_A(D-t-|C_A|)=H_t(D)-L$ different sites were removed. Consequently it suffices to treat the case $L\le |U|$.

Put $p=4^{t+1}t!$ and $b=\lfloor D/(8p)\rfloor$. Call a row exceptional if $|C_A|<2b$ or it has at least $b$ missing replacements. If there are $r$ exceptional rows, the integer bounds give $rb\le c_t L$ for a constant $c_t$ independent of $D$. Let $S$ be the union of their first entries. For $1\le k\le t$ let $L_k$ consist of all $k$-subsets of first entries meeting $U\setminus S$.

Whenever $k<t$, take $X\in L_k$ and a first entry $A$ containing it. This row is nonexceptional. Replacing one specified element of $A\setminus X$ gives at least $b$ ways to extend $X$ by a new site. Double counting gives
$$
b|L_k|\le(k+1)|L_{k+1}|,\qquad
b^{t-1}|U\setminus S|\le t!\,|G|.
$$
Now $|G|\le\binom Dt$, $D\le16pb$ for large $D$ and $|S|\le tr$. Therefore $|U|\le (16p)^t t!\,b+tc_t|U|/b$. For $b\ge 2tc_t$ the last term is at most $|U|/2$. This gives the stated result. It also bounds the number of exceptional rows by a constant depending only on $t$.

### Verification of the linear bound

* [PairGroundExceptional](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PairGroundExceptional.lean), [PairGroundLayers](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PairGroundLayers.lean) and [PairGroundSupport](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PairGroundSupport.lean) give `Rows.bad_le`, `Rows.grow`, `Rows.iterate`, `Rows.support` and `absorb`.
* [PairGroundLinear](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PairGroundLinear.lean) and [PairGroundAmbient](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PairGroundAmbient.lean) give `scale_exists`, `Rows.linear`, `Rows.remainder` and `linear_remainder`.

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.PairGroundAmbient
lake env python3 -B ../../tools/witness-rigidity/replay.py PairGroundAmbientAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/ground/layers.py
~~~

[Declaration audit](../../../../PairGroundAmbientAudit.lean) · [Independent check](layers.py)

The test ranges over 4,446 systems, using relative complements and greedily reduced second entries for all nonempty uniform families of positive row size on up to five sites. It varies $b$ independently to test the growth step. Treating every site as nonexceptional would violate the iterated estimate in 13,594 cases.

## A dominant region

Continue to assume $L\le |U|$ and take $t\ge2$ fixed. For sufficiently large $D$, there exists a set $R$ of size between $t+2b$ and $D$ such that

* All but $O_t(D)$ of its $t$-subsets $A$ belong to $G$, have no missing replacements and satisfy $A\cup C_A=R$.
* Every row extending outside $R$ is exceptional. In particular $|U|\le |R|+O_t(1)$.

Call $A$ perfect when it has no missing replacements and write $R_A=A\cup C_A$. If $B$ arises by one replacement from a perfect $A$, then $R_A\subseteq R_B$. Indeed, varying the inserted site gives a row meeting $C_B$ at that site whenever the site is outside $B$. Two adjacent perfect rows thus have the same region.

Write $P_R$ for the perfect rows with region $R$. Given $A\in P_R$ and a $t$-subset $T$ of $R$ outside $P_R$, there is an imperfect row $B$ with
$$
B\subseteq A\cup T\subseteq R_B.
$$
Choose a member of $P_R$ inside $A\cup T$ maximizing its intersection with $T$. Replace a site outside $T$ by a missing site of $T$. The new row must be imperfect by maximality, and the inclusion follows by propagation.

For fixed $B$, pad $(A\cup T)\setminus B$ to a $t$-subset of $R_B$. This leaves at most $\binom{2t}t^2$ possibilities for $(A,T)$ per padding. Thus the sum of the numbers of missing targets over all perfect starting rows is at most $D^t\binom{2t}t^2$ times the number of imperfect rows. The linear remainder and the deficit bounds give $O_t(D)$ imperfect rows. Since the total load is $H_t(D)-O_t(D)$ and each row pays at most $D$, there are $\Omega_t(D^t)$ perfect starts with $|C_A|\ge 2b$. Averaging proves the first assertion.

If $x\in A\setminus R$, then every $t$-subset of $R$ extending $A\cap R$ is absent from $P_R$ by cross-intersection. For a nonexceptional row replace some $z\in A\setminus\{x\}$ in at least $b$ ways. If any inserted site lies outside $R$, at least two coordinates are free to extend the new intersection. Otherwise pad $(A\setminus\{x,z\})\cap R$ to size $t-2$ avoiding a fixed set of $b$ inserted sites and take any two of them. Either way at least $\binom b2$ targets are absent, contradicting the first assertion for large $D$.

### Verification of the region argument

* [PairGroundNeighbors](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PairGroundNeighbors.lean), [PairGroundBoundary](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PairGroundBoundary.lean), [PairGroundEncode](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PairGroundEncode.lean) and [PairGroundAverage](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PairGroundAverage.lean) give `Rows.same`, `Rows.boundary`, `Rows.encode` and `Rows.select`.
* [PairGroundDensity](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PairGroundDensity.lean), [PairGroundDominant](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PairGroundDominant.lean) and [PairGroundOutside](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PairGroundOutside.lean) give `Near.density`, `Near.dominant`, `Rows.outside_gap` and `Near.core_bound`.

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.PairGroundOutside
lake env python3 -B ../../tools/witness-rigidity/replay.py PairGroundOutsideAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/ground/clusters.py
~~~

[Declaration audit](../../../../PairGroundOutsideAudit.lean) · [Independent check](clusters.py)

Of 5,328 boundary pairs in 4,446 systems through five sites, 852 would fail if the imperfect row had to lie inside the target alone. Seven larger examples test the outside estimate with 84 eligible outside rows.

## Exact upper bound and stability

Set $p=\lfloor t(D+1)/(t+1)\rfloor$ and $H=H_t(D)=\binom pt(D-p)$. For every $t\ge2$ the explicit constant $K_t=$ `cutoff t` has the following properties.

* For $D\ge K_t$ the ground set has at most **$H+p$** sites.
* If $D\ge(e+1)K_t$ and the ground set has at least $H+p-e$ sites, then $G$ is **all** $t$-subsets of $U=\bigcup G$. Every $C_A$ contains $U\setminus A$. The core size is $p$, or possibly $p-1$ if $(t+1)p=t(D+1)$. In the second case the ground set has at most $H+p-1$ sites.

In the notation of [Iarovikova et al., Theorem 2](https://arxiv.org/pdf/2611.36499#page=2), this gives the upper bound in Tuza's construction for $a=D-t$ sufficiently large in terms of $b=t$. Their result gives a relative error tending to zero uniformly in the full range $a\ge b$. Here the constants depend strongly on $t$. The construction predates these bounds. Its $p$ core sites and $D-p$ new sites per row attain the stated value. The proof of the upper bound and stability window was developed jointly with GödelClaw.

### From the linear remainder to the exact bound

Restrict the second entries to $U$ again. We have $L+p\le |U|+e$ and $e\le p$, so the dominant region exists. Write $m=|R|$ and $h(m)=\binom mt(D-m)$. The binomial identity
$$
t\big(h(m+1)-h(m)\big)=\binom m{t-1}\big(t(D+1)-(t+1)(m+1)\big)
$$
holds for $m<D$. For $t\le m$ and $t\ge2$, the binomial factor is at least $m$. In particular $p$ is the largest maximizer in this range.

At least half the $t$-subsets of $R$ are perfect with this region, since only $O_t(D)$ are absent. Each of these rows consumes $(H-h(m))/\binom mt$ of the loss by the weighted set-pair inequality. Thus $H-h(m)\le 2L$. If $m>p$ then $t(H-h(m))\ge p(m-p)$ by summing the identity. But $L\le m-p+O_t(1)+e$ by the outside bound. The choice of $K_t$ makes this impossible. Hence $m\le p$.

Now $L\le O_t(1)+e$. The exceptional-row estimate gives strictly fewer than one exceptional row, so $U\subseteq R$ and $L\le e$. Repeat the region averaging with this sharper estimate. The number of targets absent from the perfect class of the selected region is now at most $2\cdot 4^{t+1}t!\binom{2t}t^2$ times the number of imperfect rows, hence less than $b=\lfloor D/(8\cdot4^{t+1}t!)\rfloor$. For a globally missing $t$-set $T\subseteq U$, fix $x\in T$. Every replacement of $x$ by a site in $R\setminus T$ is absent from that perfect class, as the reverse replacement would produce $T$. This would give at least $2b$ absences. Thus $G$ is complete. Cross-intersection with each one-site replacement forces every site of $U\setminus A$ into $C_A$.

Consequently $L=H-h(|U|)$. We have $b\le |U|\le p$ and $te<b$. The identity shows that a strict increment to the right of $|U|$ would already cost too much. This gives the two asserted possibilities for $|U|$, and equality of the total ground-set size with $H+p$ forces the larger one.

### Verification of stability

* [PairGroundSlope](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PairGroundSlope.lean), [PairGroundToll](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PairGroundToll.lean) and [PairGroundMargin](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PairGroundMargin.lean) give `Large.slope`, `Dense.below`, `cutoff` and `stable_exists`.
* [PairGroundWindow](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PairGroundWindow.lean), [PairGroundComplete](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PairGroundComplete.lean), [PairGroundTies](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PairGroundTies.lean) and [PairGroundStability](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PairGroundStability.lean) give `Window.ceiling`, `Window.clean`, `missing_star`, `Window.complete`, `close_to_peak`, `Rows.stability` and `Rows.sharp`.

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.PairGroundStability
lake env python3 -B ../../tools/witness-rigidity/replay.py PairGroundStabilityAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/ground/stability.py
~~~

[Declaration audit](../../../../PairGroundStabilityAudit.lean) · [Independent check](stability.py)

The control tests 1,632 numerical envelopes with 246 ties. It minimizes each row's internal blocker independently and fills the remaining slots with private sites for 61,915 labelled families on up to six core sites, omitting rank three on six sites. Of 473,476 family and budget combinations tested, noncomplete families reach the candidate bound only at $t=2,D=5$. One example is the five-cycle. For each of its edges, take the two neighbors just outside it on the cycle and one fresh site. The resulting ground set has ten sites, matching $H+p$ with $p=4$. Thus the classification would fail without a size restriction.

## Construction, equality and exact losses

For $t\ge2$ and $D\ge K_t$, the greatest possible size of the ground set is
$$
\boxed{p+\binom pt(D-p)} .
$$
Here $p=\lfloor t(D+1)/(t+1)\rfloor$. Equality holds precisely for the following construction, up to relabelling. Take the family of all $t$-sets of a $p$-set $U$. For each $A$ take
$$
C_A=(U\setminus A)\cup F_A,
$$
where the $F_A$ are pairwise disjoint sets outside $U$ of size $D-p$. This is [Construction 2 in Iarovikova et al.](https://arxiv.org/pdf/2611.36499#page=2) with the sides exchanged to put the smaller one first. The maximum is the same whether the second entries have size exactly $D-t$ or at most $D-t$.

The proof also accounts for every unit of loss throughout the stability window. Write $V$ for the ground set, $U=\bigcup G$ and $F_A=C_A\setminus U$. Then
$$
H+p-|V|
=(p-|U|)+\sum_{A\in G}(D-t-|C_A|)
+\left(\sum_{A\in G}|F_A|-\left|\bigcup_{A\in G}F_A\right|\right).
$$
The three terms measure the shift to a tied smaller core, unused sites in second entries, and repetitions among external sites. Each vanishes at equality. Conversely the formal construction allocates the private sites using the row itself as part of their label.

For $t=1$ the same numerical maximum holds for every $D\ge1$. Every first family is complete on its union, and a core of size $m$ gives at most $m(D+1-m)$ sites. When $D$ is even, $p$ and $p+1$ both attain the maximum. This explains the different hypothesis in the equality theorem.

### Verification of the maximum

* [PairGroundDisjoint](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PairGroundDisjoint.lean) and [PairGroundEquality](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PairGroundEquality.lean) give `Rows.decompose`, `Rows.account` and `Rows.equality`.
* [PairGroundBlocks](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PairGroundBlocks.lean), [PairGroundConstruct](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PairGroundConstruct.lean) and [PairGroundMaximum](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PairGroundMaximum.lean) give `blocks`, `construct`, `maximum_one` and `maximum`. The maximum statements use `IsGreatest` over all finite families in an arbitrary type.

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.PairGroundMaximum
lake env python3 -B ../../tools/witness-rigidity/replay.py PairGroundMaximumAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/ground/equality.py
~~~

[Declaration audit](../../../../PairGroundMaximumAudit.lean) · [Independent check](equality.py)

The control constructs 580 complete families and compares them with variants that remove sites and identify sites in distinct tails. It checks the loss identity and the two possible core sizes in the singleton case.

## Pricing the number of pairs

For $t\ge2$ and $D\ge K_t$, give each pair a nonnegative integer reward $k$. The **same** threshold $K_t$ works for every reward. Put
$$
m=\min\left(D,\left\lfloor\frac{t(D+k+1)}{t+1}\right\rfloor\right).
$$
Then
$$
\max (|V|+k|G|)=m+\binom mt(D-m+k).
$$
The case $k=1$ gives an exact version in this range of the asymptotic sum bound in [Corollary 3 of Iarovikova et al.](https://arxiv.org/pdf/2611.36499#page=2).

Giving each row $k$ new private sites raises the budget to $D+k$. In Lean this is an identity for the sum of available tail sizes. It gives the upper bound when the new optimizer is at most $D$. Once it reaches $D$, take the first reward for which this happens. The optimizer increases by at most one per step, so it equals $D$ there. Each additional unit of reward can increase the optimum by at most $\binom Dt$ by Bollobás. Taking all $t$-sets of the displayed $m$-site core with $D-m$ private sites per row meets both bounds.

### Verification of the reward formula

[PairGroundReward](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PairGroundReward.lean) and [PairGroundTrade](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PairGroundTrade.lean) give `Rows.reward_bound`, `crossing_reward`, `Rows.reward` and `trade`.

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.PairGroundTrade
lake env python3 -B ../../tools/witness-rigidity/replay.py PairGroundTradeAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/ground/rewards.py
~~~

[Declaration audit](../../../../PairGroundTradeAudit.lean) · [Independent check](rewards.py)

Directly maximizing over core sizes gives 14,165 interior and 22,070 saturated cases. Allowing the core to exceed $D$ would overestimate the construction in 20,694 cases.

## Critical hypergraphs

Let $\mathcal H$ be a finite family of nonempty sets of size at most $d$. Its vertices are the union of the edges. A transversal meets every edge. The family is critical for transversal number $t+1$ if the smallest transversal has size $t+1$ and deleting any edge reduces that size. For $t\ge2$ fixed and $D=t+d\ge K_t$,
$$
\boxed{v_{\max}(d,t+1)=p+\binom pt(D-p)} .
$$
Here $p=\lfloor t(D+1)/(t+1)\rfloor$ as before. Equality holds precisely for the second entries of the canonical pair systems. The same maximum holds for the union of just the second entries in the set-pair problem. In fact the full integer reward formula above applies to the number of vertices plus $k$ times the number of edges of a critical hypergraph, with the same threshold for all $k\ge0$. Every maximum can be realized by a $d$-uniform hypergraph.

These are fixed-transversal-number versions of the asymptotic statements in [Iarovikova et al., Corollaries 4 and 5](https://arxiv.org/pdf/2611.36499#page=3). The parameters matter here. Holding the rank $d$ fixed and increasing the transversal number is a different regime.

For the upper bound, choose for each edge a transversal of size at most $t$ after deleting that edge. It misses the deleted edge and has size exactly $t$, since adding a site of that edge restores a transversal. These witnesses are distinct and indexing by them yields intersecting set pairs.

The converse has a quantitative form. Take all $t$-subsets $A$ of a core $U$ of size $m>t$. Let $C_A=(U\setminus A)\cup F_A$ with arbitrary external sets $F_A$, and write
$$
q=\sum_A|F_A|-\left|\bigcup_A F_A\right|.
$$
If $q<m-t$, then the second entries form a critical family and their union is the entire ground set. Indeed each $A$ is a transversal after deletion of $C_A$. A transversal $X$ of size at most $t$ would have $s=|X\cap U|<t$, since a $t$-subset of $U$ misses its own edge. All $\binom{m-s}{t-s}\ge m-s$ rows extending $X\cap U$ must then meet $X$ in their tails. But the external part of $X$ can meet at most $t-s+q$ tails. The exact loss identity gives $q<m-t$ throughout the stability window, so criticality holds there even when external sites repeat.

The strict inequality is sharp. Fix a $(t-1)$-set $S$ in the core. Give the $m-t+1$ rows containing $S$ the same single tail site and all remaining rows empty tails. Then $q=m-t$ and adding the shared site to $S$ gives a transversal.

### Verification for critical families

* [PairGroundCritical](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PairGroundCritical.lean) and [PairGroundIndex](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PairGroundIndex.lean) give `Critical.minimum`, `Critical.pairs`, `Critical.as_rows` and `Critical.bound`.
* [PairGroundOverlap](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PairGroundOverlap.lean), [PairGroundThreshold](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PairGroundThreshold.lean) and [PairGroundTransfer](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PairGroundTransfer.lean) give `touched_bound`, `Rows.collision`, `Rows.critical`, `Rows.transfer` and `Critical.equality`.
* [PairGroundGallai](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PairGroundGallai.lean) gives `critical_construct`, `second_maximum`, `critical_trade` and `gallai`.

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.PairGroundGallai
lake env python3 -B ../../tools/witness-rigidity/replay.py PairGroundGallaiAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/ground/critical.py
~~~

[Declaration audit](../../../../PairGroundGallaiAudit.lean) · [Independent check](critical.py)

The direct transversal search finds 942 critical families among 1,440 tail assignments. It also checks 45 uniform constructions and 30 cases where separating just one shared occurrence restores criticality.
