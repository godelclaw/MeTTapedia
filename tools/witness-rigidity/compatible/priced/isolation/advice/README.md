# Information needed to choose a successful observation

Let $X$ be an input and $A$ a choice, with arbitrary finite joint law $J$. Each choice $a$ defines an event $E_a$ on the input. Its **prior** probability is measured against the same input marginal $\mu$ for every choice, even when $A$ depends on $X$. Set $p=\Pr[X\in E_A]$. If $\mu(E_a)\le e^{-R_a}$, then
$$
\sum_a \Pr[A=a,\ X\in E_a]\,R_a
\ \le\ I(A;X)+h(p).
$$

All logarithms are natural. Here $h$ is binary entropy, with $0\ln0=0$. In particular, if every event has probability at most $e^{-t}$ then $pt\le I(A;X)+h(p)$. In the case of certain success this gives $t\le I(A;X)\le\ln|\mathcal A|$. With an independent choice the direct bound $p\le e^{-t}$ follows by averaging.

The inequality uses standard relative entropy methods. Compare the [joint versus product event bounds](https://arxiv.org/abs/1903.03787) and [generalizations to other divergences](https://arxiv.org/abs/1912.01439). The useful feature here is that choices can have different prices. This retains the dependence on the observed choice when taking expectations.

## Proof

For each $a$ let $f_a$ have nonnegative values with $\sum_x\mu(x)f_a(x)\le1$. Assume $f_a(x)>0$ on the support of $J(a,x)$. Then
$$
\mathbb E_J\ln f_A(X)\le I(A;X).
$$
Indeed, for each positive joint mass $u$ let $v$ be the corresponding product of marginal masses. Apply $\ln z\le z-1$ to $z=v f_a(x)/u$ and multiply by $u$. The resulting inequality
$$
u\ln f_a(x)\le u\ln(u/v)+v f_a(x)-u
$$
continues to hold at zero mass with both weighted logarithms taken as zero. Summing proves the claim.

On $E_a$ take $f_a(x)=p\exp(R_a)$, and elsewhere take $f_a(x)=1-p$. These tests have mean at most one under $\mu$ and are positive on the required support, including when $p$ is zero or one. Expanding their expected log proves the bound.

For equality at certain success it suffices that each input law conditional on a positive-probability choice is $\mu$ conditioned on $E_a$, with $R_a=-\ln\mu(E_a)$ on those choices. The events may overlap. For example, choose a uniform cyclic interval of length $k$ on $n$ positions and sample a position uniformly from it. The marginal position is uniform, and the interval reveals exactly $\ln(n/k)$ nats.

## Verification

[AdviceChannel](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AdviceChannel.lean) defines the joint law. [AdviceVariational](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AdviceVariational.lean) proves the log inequality with zero atoms, [AdviceEvent](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AdviceEvent.lean) constructs the tests, [AdviceInformation](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AdviceInformation.lean) proves the event bound, [AdviceAlphabet](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AdviceAlphabet.lean) handles finite advice and independence, and [AdviceSharp](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AdviceSharp.lean) relates the entropy term to Mathlib and proves the equality case.

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.AdviceSharp
lake env python3 -B ../../tools/witness-rigidity/replay.py AdviceSharpAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/advice/information.py
~~~

The numerical control evaluates 46,592 combinations of joint laws and events, including 4,032 with certain success. On 23,490 combinations the inequality would fail without the entropy allowance. The control also checks 210 cyclic examples, including singleton and whole-space events.

## A distribution for all small sound programs

For some fixed integer $D>0$ and all sufficiently large even $n$ there is a simple bipartite graph $G$ on $n$ vertices of maximum degree 100 and a single distribution $\mu$ on its independent sets with this property. Every deterministic branching program with at most $2^{\lfloor n/D\rfloor}$ states that only accepts independent sets has
$$
\Pr_{x\sim\mu}[\text{accept }x\text{ while retesting at most }\lfloor n/95\rfloor
\text{ distinct variables}] \le \exp(-n/D).
$$
A retested variable may be queried arbitrarily often. Skipping and cycles are allowed. A program may abstain or loop, but every eventual acceptance must be sound, including over-budget runs.

The distribution gives an independent word with $a$ ones weight $179^{n-a}$ and conditions on having at least $43n+10a$ directed arcs between vertices whose own bit and all neighbors' bits are zero. The [live-arc estimate](../percent/README.md) ensures that conditioning costs at most a factor of 200. The [replication bound](../replication/README.md) controls the mass of **any** cheap accepting event inside this region. For $s$ states it gives the upper bound
$$
200s^{b+1}(n+1)^F\exp(1-n/M)
$$
with fixed positive constants $b,F,M$ from the block argument. [AdviceDecay](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AdviceDecay.lean) takes $D=2M(200+b+1+2F)$ and $n\ge D^2$ to absorb these factors. [AdviceSource](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AdviceSource.lean) proves the conditional estimate and [AdviceHosts](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AdviceHosts.lean) proves existence for every sufficiently large half-size.

### Randomization, ambiguity and advice

Let each choice $a$ specify its own small sound program. Write $E_a$ for its cheap accepting event or any subset on the legal inputs.

* For any input-independent finite lottery on these programs, the average under $\mu$ and hence the minimum success probability on legal inputs are at most $\exp(-n/D)$. This allows each component to use a different order and merge states. Each deterministic component must be sound. A fresh random tape would need a simulation within the stated component size bound.
* If the choice can depend on the input, success probability $p$ under the same input marginal requires $I(A;X)\ge pn/D-h(p)$. Certain success costs at least $n/D$ nats. The soundness obligation for each program still holds off its chosen inputs.
* Even if any one successful choice suffices, the covered probability is at most $|\mathcal A|\exp(-n/D)$. Covering every independent set takes at least $\exp(n/D)$ choices, regardless of ambiguity.

[AdviceChoice](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AdviceChoice.lean) and [AdviceRandom](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AdviceRandom.lean) give these corollaries. Their hypotheses exclude a two-sided error guarantee alone. A component that accepts everything has cheap success on every legal word and violates soundness.

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.AdviceRandom
lake env python3 -B ../../tools/witness-rigidity/replay.py AdviceRandomAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/advice/programs.py
~~~

The control checks 33,824 program runs on up to three disjoint four-cycles. A program checks that one specified shore of each cycle is empty. Choosing a program uniformly and choosing uniformly among the successful programs give the same distribution of program names. Only the latter succeeds with certainty. The control checks the mass formulas exactly for three vertex weights and evaluates mutual information numerically on 1,752 positive joint atoms. These small graphs test the probability and soundness arguments only.

## Isolation on a visible distribution of formulas

Use the [ordinary prefix encoding](../README.md) with $v$ varying bits, $N$ assignment bits, $t=\lceil\log_2(100v)\rceil$, $q=2^t$ and physical size $B\le6000vt^6$. Fix any exponent $d$. For every sufficiently large even $v$, every $(8d+3)t\le N\le t^2$, and any legal header assignment, the following holds for an absolute $D>0$.

A component consists of a list of $K$ filters, a deterministic program with at most $2^{\lfloor v/D\rfloor}$ states and a terminal map into the indices with an option to abstain. A component is **reliable** if every issued index on every well-formed satisfiable input isolates exactly one solution. This includes outputs produced over budget or on inputs where the component would never be chosen. The measured event is issuing an index while retesting at most $\lfloor v/95\rfloor$ distinct physical bit positions.

Write $\alpha=\exp(-v/D)$ and $\beta=Kq(q-1)/2^N$.

1. For a fixed list with $K\le B^d$, there is a distribution on uniquely satisfiable formulas for which every reliable component using that list has event probability at most $\alpha$.
2. There is also **one distribution before any lists are chosen** on which every reliable component with any list has event probability at most $\alpha+(1-\alpha)\beta$. The trivial bound one may be used if $\beta>1$. An arbitrary finite lottery on list and program pairs independent of the input inherits the bound for a common list size. The number of distinct lists carries no penalty.
3. For $K\le B^d$ and $(8d+2)t+r\le N$, the second bound is at most $\alpha+2^{-r}$. In particular $r=t$ is always available, and at $N=t^2$ the error decays faster than any inverse polynomial in $v$ for fixed $d$.

The correctness domain includes satisfiable formulas with several solutions. A promise of uniqueness *for correctness* would change the problem, since the whole cube would then work as a filter. The distribution tests the cost of reliable output on unique instances.

For correlated selection, if the bound is $u>0$ and issue probability is $p$, the choice must reveal at least $p\ln(1/u)-h(p)$ nats about the **visible formula** under the corresponding input law. The choice includes the program and output map. This assertion follows by taking the joint law directly on choices and physical bitstrings.

### Proof and limits

A template encodes each graph word $x$ with the same dummy assignment and affine labeling. For a good template every successful answer contains the dummy precisely on independent words. Accept on issued indices containing the dummy and reject abstentions. Reliability makes this graph program sound also on non-independent words, which have zero probability under the hard distribution. Its state set is unchanged, and the exact replication inequality transfers the budget. This proves the first assertion by choosing a good template after seeing the list. One template also works for a family of lists when the sum of their sizes times $q(q-1)$ is strictly below $2^N$.

For the second assertion, sample the dummy and affine coefficients uniformly, independently of the graph word. Freeze an arbitrary list and program. The fraction of bad templates is at most $\beta$ by the simultaneous deletion count. On each good template the issue event has mass at most $\alpha$, and on each bad template at most one. Average, then forget the template and graph word. All probability bounds survive coincident encodings. The last estimate uses $B\le2^{8t}$.

There are two distinct hazards. A fixed list of $K$ distinct singleton filters already gives at least $K/2^N$ exceptional probability. If instead a chooser is allowed to see the dummy for free, its singleton succeeds on every encoded input. Separately, enforcing reliability only where a component is used would allow a choice between issuing the whole cube on independent words and abstaining on the other words of a good template. That advice is constant under the hard law.

### Replay

[AdviceProjection](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AdviceProjection.lean) and [AdviceEnsemble](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AdviceEnsemble.lean) give the partial-output model and transfer. [AdviceTemplate](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AdviceTemplate.lean) gives the common template. [AdviceObservation](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AdviceObservation.lean), [AdviceExceptional](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AdviceExceptional.lean) and [AdviceUniform](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AdviceUniform.lean) prove the pushforward and counting bounds. [AdviceMenus](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AdviceMenus.lean) constructs the two laws, [AdvicePrefix](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AdvicePrefix.lean) checks the dimensions and [AdviceRate](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AdviceRate.lean) proves the explicit randomized guarantee.

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.AdviceRate
lake env python3 -B ../../tools/witness-rigidity/replay.py AdviceRateAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/advice/menus.py
~~~

On three assignment bits and two labels, the control checks 32,768 template and column pairs, including 68,096 individual rows requiring abstention for that column. Of 65,536 ordered two-column lists, 420 attain the exceptional fraction $1/2$. This checks the combinatorial loss term separately from program hardness.

## A shorter witness dimension

For polynomial list size $K\le B^d$, set $t=\lceil\log_2(100v)\rceil$ and
$$
a(t,d)=(d+1)t+(7d+1)\lceil\log_2 t\rceil+8d+5.
$$
For each fixed $d$, all sufficiently large even $v$ and every $a(t,d)\le N\le t^2$, there is an ordinary formula capacity with $B\le24000vt^7$ physical bits. The deterministic selector bound remains more than $2^{\lfloor v/D\rfloor}$ states with at most $\lfloor v/95\rfloor$ distinct retested bit positions. The leading term of the sufficient witness arity drops from $(8d+3)t$ to $(d+1)t$, at the cost of one additional power of $t$ in the physical length estimate.

Use the [two-stage label distribution](../coverage/README.md#a-two-stage-distribution-with-logarithmic-overhead) with $q=2^t$. Each vertex test is now a disjunction over the cells. Test both membership of the witness in the cell and membership of its label under that cell's map in the vertex row. This duplicates witness tests while keeping each varying vertex bit at a single address. For $N\le t^2$, each test fits in $5665t^6$ symbols. The length bound follows from the same outer guard formula.

More generally a cost $c$ bounding the expected number of bad deletions per column suffices for the distributional proof whenever the family admits these tests. The fixed-list guarantee uses $Kc<2^N$. The universal distribution gives the bound $\alpha+(1-\alpha)Kc/2^N$ for reliable partial output, with $\alpha=\exp(-v/D)$. For the two-stage family $c=24t2^t$ suffices. Since $100v\le2^t$, we have $B\le2^{8+t+7\lceil\log_2 t\rceil}$. The strict inequality $24<2^5$ then leaves enough room even at $N=a(t,d)$.

[AdviceReserve](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AdviceReserve.lean) transfers a general deletion bound. [AdviceLookup](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AdviceLookup.lean) realizes the tests. [AdviceDeterministic](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AdviceDeterministic.lean) recovers deterministic lower bounds from the distributions, and [AdviceFormula](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AdviceFormula.lean) proves both forms at explicit capacities. [AdviceLength](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AdviceLength.lean), [AdviceArity](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AdviceArity.lean) and [AdviceCompact](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AdviceCompact.lean) check the polynomial regime.

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.AdviceCompact
lake env python3 -B ../../tools/witness-rigidity/replay.py AdviceCompactAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/advice/compact.py
~~~

The control evaluates 16,384 concrete prefix inputs and witness assignments, with 79 of 128 sampled tables giving non-affine label functions. It also checks 780 choices of dimensions by integer arithmetic.

## Verifying advice during a free computation

Suppose an input chooses which program to use. The program selected for a cell $g$ of the input space may answer arbitrarily outside $g$. To use a lower bound that requires soundness on *every* input, we can compute the conjunction with $g$. The resulting cost depends on the number of ways the cell can constrain future inputs.

Write $w_g(U)$ for the number of distinct residual functions of $g$ obtained by assigning all sites **outside** $U$. Count both constant functions when present. Put $W_g=\max_U w_g(U)$. Let $f$ have a globally read-once program of $q$ states on $n$ Boolean sites. For **any** two-argument Boolean operation $\circ$, $f\circ g$ has a globally read-once program of size at most
$$
\big(n+1+(2n+1)q\big) W_g.
$$
This is also true if $q$ counts residuals of an unrestricted program for $f$ at all actual histories. The sharper bound uses a sum of widths at the cuts actually reached in a complete diagram. Sharing states is allowed.

### Proof

Start with any [closed family](../residuals/README.md#three-equal-minima) for $f$ of size $q$. For each residual $p$ record its essential support $V_p$. A diagram node $(p,U)$ means that $U$ is still unqueried and contains $V_p$.

* On the way from $(f,[n])$ to $(f,V_f)$ delete one extra site at a time. This uses at most $n+1$ nodes.
* At $(p,V_p)$ split on the essential bit supplied by closure whenever $p$ is nonconstant. For each of the two answers, fill the gap from the remaining sites to the support of the child by deleting skipped sites. Including both endpoints, each path has at most $n$ nodes. Together with the split this charges at most $2n+1$ nodes to $p$.
* A terminal has $U=\varnothing$ and constant $p$.

At each node keep every product $p\circ h$ with $h$ a residual of $g$ on $U$. The size is at most $\sum_{(p,U)} w_g(U)$. Both branches of a query stay in this family by restriction. If the proposed probe is inessential **for the product**, either answer preserves the product. Follow one branch and repeat. The remaining set shrinks strictly, so every nonconstant product eventually gets an essential split. The resulting family is closed. This proof allows complete cancellation of the first predicate's information by the second and requires no fixed global order.

Complete FBDDs are standard, see [Tractable QBF by Knowledge Compilation, p. 4](https://drops.dagstuhl.de/storage/00lipics/lipics-vol126-stacs2019/LIPIcs.STACS.2019.18/LIPIcs.STACS.2019.18.pdf#page=4). For completion on accepting paths in a nondeterministic model see [An FPRAS for Model Counting for Non-Deterministic Read-Once Branching Programs, Lemma 2](https://drops.dagstuhl.de/storage/00lipics/lipics-vol328-icdt2025/html/LIPIcs.ICDT.2025.30/LIPIcs.ICDT.2025.30.html). The estimate here uses the elementary product construction with semantic residuals as states. It is an existence bound. No efficient test for equality of arbitrary residuals is assumed.

### Proof map and controls

* [FiberMonitorSection](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/FiberMonitorSection.lean) defines `sections`, `menu` and `Width`.
* [FiberMonitorPadding](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/FiberMonitorPadding.lean), [FiberMonitorBlock](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/FiberMonitorBlock.lean) and [FiberMonitorCompletion](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/FiberMonitorCompletion.lean) construct the complete diagram.
* [FiberMonitorProduct](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/FiberMonitorProduct.lean) proves closure. [FiberMonitorBound](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/FiberMonitorBound.lean) gives `Diagram.cost`, `monitor`, `product` and `free_product`.

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.FiberMonitorBound
lake env python3 -B ../../tools/witness-rigidity/replay.py FiberMonitorBoundAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/advice/monitor.py
~~~

[Declaration audit](../../../../FiberMonitorBoundAudit.lean) · [Independent check](monitor.py)

The truth-table control checks 131,624 products using AND and XOR on every pair of functions through three sites. It finds 34,396 instances of an essential probe for the first predicate becoming inessential for a nonconstant product.

## Programs that may lie on other cells

Take the [hard graph and distribution](../residuals/README.md#a-state-with-exponentially-many-continuations) with $n$ vertices and $l=\lfloor n/D\rfloor$. For each label $a$ let $f_a$ be the positive answer of a program and $g_a$ the region where we trust this answer. Assume only

* every independent set satisfies $f_a\land g_a$ for **some** $a$,
* every input satisfying $f_a\land g_a$ has at most $3n/8$ marked undirected edges.

Cells can overlap. A given label can change the bank of filters, program, output interpretation and access order. Outside $g_a$ the program may answer either way. If the number of labels is less than $2^l$, some label satisfies
$$
\big(n+1+(2n+1)q_a\big)W_{g_a}>2^{3l+1},
$$
where $q_a$ counts residuals at all histories. It can count physical states for globally read-once programs. The read restriction in this last statement applies even to inputs outside $g_a$.

Indeed, compile each conjunction separately. Any one with cost at most $2^{3l+1}$ covers at most $2^{-l}$ of the independent-set distribution by `ResidualMemory.Hard.rare`. A union bound suffices. No joint implementation of the OR is required. A free input-dependent bit with unrestricted semantics can already supply the desired graph answer. The inequality charges what it costs to verify that bit on a fresh input.

### Exact width of an additive cell

Assign a weight $v_i$ in a finite commutative monoid to each site. A test of any predicate of the sum of the weights at sites set to one has width at most the size of the monoid. For an equality test against $a$ with cancellation, write $P$ and $F$ for attainable sums outside and inside the remaining set $U$. The number of residual predicates is exactly
$$
|P'|+\mathbf{1}[P'\ne P],\qquad P'=\{b\in P:\ \exists c\in F,\ b+c=a\}.
$$
Each completable partial sum has a distinguishing suffix. All the others give the same false predicate.

If $v_i+v_i=0$ for every site and the cell is nonempty, $P'$ is a translate of $P\cap F$. This specializes to the familiar state count in the [binary trellis state space theorem](https://pages.jh.edu/bcooper8/sigma_files/6-451-spring-2005/contents/lecture-notes/chap10.pdf#page=5), plus the false predicate when needed. Modulo three with one unit weight on each side and target zero, the intersection has size two and only one partial sum is completable. The exact count via $P'$ still applies.

In particular, $h$ parity observations give at most $2^h$ labels and at most $2^h$ residuals per cut of a label. For $h<l$, some globally read-once program requires more than $(2^{3l+1-h}-n-1)/(2n+1)$ states.

### Proof map and controls

* [FiberMonitorUnion](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/FiberMonitorUnion.lean) gives the distributional inequality. [FiberMonitorLabels](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/FiberMonitorLabels.lean) proves `Covers.cost`, `Covers.bank` and `Covers.free`.
* [FiberMonitorSummary](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/FiberMonitorSummary.lean), [FiberMonitorCompatible](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/FiberMonitorCompatible.lean) and [FiberMonitorDead](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/FiberMonitorDead.lean) count all residuals including the false predicate.
* [FiberMonitorBinary](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/FiberMonitorBinary.lean) and [FiberMonitorIntersection](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/FiberMonitorIntersection.lean) prove `Binary.translate` and `Binary.exact`.

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.FiberMonitorIntersection
lake env python3 -B ../../tools/witness-rigidity/replay.py FiberMonitorIntersectionAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/advice/sections.py
~~~

[Declaration audit](../../../../FiberMonitorIntersectionAudit.lean) · [Independent check](sections.py)

The control tests 69,424 choices of weights, target and cut over binary vector spaces and cyclic groups. This includes 14,632 empty cells. It compares truth tables for the remaining sites directly and tests the modulo-three counterexample.

## Read-once only on the promised inputs

Fix Boolean input sites $I$, an additive observation $v_i$ at each site and a cell
$$
A=\left\{x:\sum_{i:x_i=1} v_i=a\right\}.
$$
Suppose a deterministic $q$-state program $M$ never reads a site twice on inputs in $A$, including rejections. Outside $A$ it may repeat probes arbitrarily, loop, and give wrong answers. In particular, the preceding direct product estimate need not apply to $M$ itself.

For $h$ parity observations there is a family of globally read-once programs indexed by sets $S\subseteq I$ of size at most $h$. Each has at most $1+q3^{|S|}$ states. Every accepting run of $M$ on $A$ is preserved by some member with exactly the same probe sequence. Every member accepts only words accepted by $M$, even outside $A$. For a cancellative commutative monoid with $m$ elements the same statement holds with $m-1$ in place of $h$.

The choice of family member is existential. The theorem supplies an OR of deterministic branches. An individual branch can miss a genuine accepting input, and it can accept inputs outside the promise. Checking $A$ by the [product theorem](#verifying-advice-during-a-free-computation) after the transformation eliminates those outside acceptances.

### Why the compilation works

For a fixed initial reserve $S$, track the still unused part $T$ of $S$ and the sum $b$ already observed. At the start and after each probe, keep going only if
$$
\exists D\subseteq T,\qquad b+\sum_{i\in D}v_i=a.
$$
After querying $i$ remove it from $T$ and add $v_i$ if the answer was one. An invalid pair goes to a rejecting terminal. A viable pair can be stored in three symbols per reserve site. Record the sites outside $T$, and on $T$ store one correcting subset $D$ by its indicator. Cancellation determines $b$ from this data.

**Safety.** Just before a putative first repeated probe the summary is exact. Keep the prefix bits, use a correcting subset on $T$, and set every other unread site to zero. This input belongs to $A$ and replays the prefix. The next query would repeat on $A$, contradicting the hypothesis. This argument also gives a general guard theorem. The mark on a set of assigned sites must update on each fresh probe, and a valid mark must imply that some completion satisfies the promise.

**Coverage.** For a set $U$ write $F(U)$ for all sums obtainable on $U$. Along any fixed accepting run, unread sets form a descending chain. Scan the chain backwards, starting with the terminal unread set, and retain an inserted site exactly when it changes the attainable set. The update
$$
F(U\cup\{i\})=F(U)\cup(v_i+F(U))\qquad (i\notin U)
$$
depends only on the previous observation. Thus the retained set $S$ represents every unread set $U$ on the chain simultaneously, in the sense that $F(S\cap U)=F(U)$. The actual suffix supplies an attainable correction at every prefix. Each informative insertion increases the cardinality by at least one, or doubles it in the parity case. Hence the claimed bounds.

The abstract chain lemma uses only a one-site update and a natural rank that grows on informative insertions. It applies to arbitrary nested cuts, even with multiple sites changing between cuts. Here the number of parity observations can be replaced by any $h$ bounding all attainable cardinalities by $2^h$.

### Scope and comparison

[Gryaznov, Pudlák and Talebanfard](https://arxiv.org/abs/2201.10997) study programs querying linear forms with independence restrictions. Here the branch receives a fixed set of constraints on the input, then probes individual coordinates. Those coordinate observations can be linearly dependent on the constraints. The distinction between always reading once and requiring one efficient accepting walk is important. [Xiao and Huang](https://arxiv.org/abs/2612.38952) study a different function and allow unrestricted alternative walks. Our guard argument needs a restriction on rejecting runs **inside** the promise as well, because the correcting assignment need only replay the prefix.

### Proof map and controls

* [FiberReserveGuard](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/FiberReserveGuard.lean), [FiberReserveStep](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/FiberReserveStep.lean) and [FiberReserveSimulation](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/FiberReserveSimulation.lean) give the extension criterion, exact simulation through a valid prefix, global read-once and the characterization of accepting branches.
* [FiberReserveRepair](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/FiberReserveRepair.lean), [FiberReserveTernary](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/FiberReserveTernary.lean) and [FiberReserveBranch](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/FiberReserveBranch.lean) construct the guard and prove the ternary bound.
* [FiberReserveRank](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/FiberReserveRank.lean) and [FiberReserveChain](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/FiberReserveChain.lean) give the simultaneous representation theorem. [FiberReserveGrowth](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/FiberReserveGrowth.lean) and [FiberReserveDoubling](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/FiberReserveDoubling.lean) instantiate it. [FiberReserveCompiler](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/FiberReserveCompiler.lean) proves `compile_sums`, `compile_bits` and `compile_correct`.

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.FiberReserveCompiler
lake env python3 -B ../../tools/witness-rigidity/replay.py FiberReserveCompilerAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/advice/guards.py
~~~

[Declaration audit](../../../../FiberReserveCompilerAudit.lean) · [Independent check](guards.py)

The control tests all 125,000 two-site machines with three ordered query states, a designated query start and two terminals, against all nonconstant one-bit linear observations and both targets. Of 227,200 cases meeting the promise, 82,816 reread outside it. In 29,200 cases a particular basis misses a true acceptance. The control checks the union using bases alone. A three-site example uses a free bit to select which parity site comes last and forces two different reserves for this construction.

## Many independent choices of the promise

There is a constant $D>0$ with the following property. Let $n$ be sufficiently large and even, $\ell=\lfloor n/D\rfloor$ and $h=\lfloor n/(128D^2)\rfloor$. On a simple bipartite graph of maximum degree 100 on $n$ sites, offer as many as $2^h$ choices. Each choice sets its **own** system of $h$ parity equations in the input bits, and its own deterministic program. Include dependent equations if fewer are needed. Allow the following behavior.

* Every independent set must satisfy the equations and be accepted for at least one choice.
* Whenever a word satisfies the equations and is accepted, it has at most $3n/8$ undirected edges between occupied sites.
* On every word satisfying its equations the program reads each site at most once. Outside that cell the program may behave arbitrarily.

Then some program has **more than $2^\ell$ states**. In particular a free linear sketch with $h$ output bits can choose both the reader and the interpretation of its output. The theorem even allows overlaps of different cells. One can choose among several acceptable observations for the same input.

More generally, each test is equality to a fixed target for a sum in a common cancellative commutative monoid. It suffices that either its image has at most $h+1$ elements or each weight doubles to zero and the image has at most $2^h$ elements. These bounds concern the attainable sums, even if the ambient monoid is infinite.

### Finite inequality

Write $L$ for the number of labels, $q_j$ for their state counts, and $W_j$ for the maximum number of residual predicates of cell $j$ at a cut. Suppose label $j$ has a covering family of the guarded programs above, with reserves of size at most $h$. On any of the [residual-memory hosts](../residuals/README.md) at parameter $\ell$, if
$$
L\sum_{i=0}^h\binom ni<2^\ell,
$$
then some $j$ satisfies
$$
\big[n+1+(q_j3^h+1)(2n+1)\big]W_j>2^{3\ell+1}.
$$
Indeed, intersect each guarded branch with its own cell, using the residual monitor. The resulting union is sound and covers the independent sets. The host bound limits the mass captured by each small diagram. Counting the label and the choice of reserve gives the implication. For the constants above put $m=\lfloor n/(4D)\rfloor$. The sum of binomial coefficients is at most $2^{2m}$, $h\le m$ and $4m\le\ell$. The monitor width is at most $2^h$, and for large $n$ the polynomial factor $6(n+1)$ is at most $2^\ell$. These estimates give the stated lower bound.

### Why the advice restriction matters

One arbitrary bit of advice can itself give the answer. It can even change the interpretation of an unseen index. Consider three witnesses $d,y,z$ and possible rows $\{d\}$, $\{d,y\}$ and $\{d,y,z\}$ for the independent, intermediate and far cases. Use columns $\{d,z\},\{y\},\{z\}$. This list isolates on every nonempty subset. Swap the first two columns precisely on far inputs. Always returning the first index now succeeds. Alternatively keep the list fixed and expose the bit to the selector. In each list the dummy membership of every successful column still gives the correct sign at both extremes. This small example concerns arbitrary incidence. It does not impose an encoding by a prescribed formula template.

### Verification

[FiberReserveCells](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/FiberReserveCells.lean) proves `tradeoff`. [FiberReserveCount](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/FiberReserveCount.lean) and [FiberReserveEconomy](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/FiberReserveEconomy.lean) give the volume and state estimates. [FiberReserveOptions](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/FiberReserveOptions.lean) allows heterogeneous observation types within a common monoid. [FiberReserveHosts](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/FiberReserveHosts.lean) proves `all_large` and `Resistant.bits`.

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.FiberReserveHosts
lake env python3 -B ../../tools/witness-rigidity/replay.py FiberReserveHostsAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/advice/labels.py
~~~

[Declaration audit](../../../../FiberReserveHostsAudit.lean) · [Independent check](labels.py)

The control verifies the two lists and searches over small reserves on 29,232 ordered four-site tables, using two parity bits or a sum modulo 3, 4 or 5. The minimum size of a reserve representing **every cut** of the chosen order changes with order on 104 tables modulo 4 and 128 modulo 5.
